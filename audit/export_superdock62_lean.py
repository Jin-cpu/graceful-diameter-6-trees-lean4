"""Produce a Lean proof for a specified diameter-six tree and its constructed labeling."""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
from functools import cache
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from audit.audit_lean import run_safe_lean
from audit.check_superdock62_return import check
from proofs.superdock62_return import mixed_edges, small_core_edges, two_deep_edges
from proofs.superdock62_seam import (bridge_edges, four_leaf_edges, mixed_fold_edges,
                                   mixed_pair_edges, seam_edges, terminal_edges,
                                   turn_edges, zero_partner_edges, even_zero_edges, double_gap_edges,
                                   even_pivot_edges, rotation_edges, donation_edges,
                                   seam_parity_edges, split_tail_edges, five_bridge_edges,
                                   one_return_edges, normal_shell_edges, open_shell_edges)
from proofs.superdock62_uniform import uniform_edges
from proofs.superdock62_three import three_edges
from proofs.superdock62_center import construct as center_edges


def construct(rows, method):
    if method == "center":
        return center_edges(rows)
    if method == "small":
        return small_core_edges(rows)
    if method == "two":
        return two_deep_edges(rows)
    if method == "uniform":
        return uniform_edges(rows)
    active = [r for r in rows if r]
    leaves = len(rows) - len(active)
    four_methods = {"four": four_leaf_edges, "cross": mixed_pair_edges, "fold": mixed_fold_edges,
                    "turn": turn_edges, "terminal": terminal_edges, "bridge": bridge_edges,
                    "shell": even_zero_edges, "gap": double_gap_edges,
                    "pivots": even_pivot_edges, "rotation": rotation_edges,
                    "parity": seam_parity_edges, "split": split_tail_edges,
                    "five": five_bridge_edges, "one": one_return_edges,
                    "normal": normal_shell_edges, "open": open_shell_edges, "three": three_edges,
                    "donation": donation_edges, "partner": zero_partner_edges}
    if method in four_methods:
        if leaves != 4:
            raise ValueError(f"{method} requires four empty rows")
        return four_methods[method](active)
    if method in ("seam", "mixed", "short") and len(active) >= 6:
        args = (*active[:6], leaves)
        if method == "seam":
            return seam_edges(*args, tail=active[6:])
        return mixed_edges(*args, tail=active[6:], short=method == "short")
    raise ValueError("expected a known method and its required rows")


def match_labels(rows, edges):
    """Match equal rows and equal-sized stars in label order. No search."""
    if any(len(e) != 2 or any(type(v) is not int for v in e) for e in edges):
        raise ValueError("expected integer label pairs")
    check(rows, edges)
    adj = [set() for _ in range(len(edges) + 1)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    roots = defaultdict(deque)
    for root in sorted(adj[0]):
        signature = tuple(sorted(len(adj[v]) - 1 for v in adj[root] - {0}))
        roots[signature].append(root)
    free, shallow, deep = [], [], []
    for row in rows:
        root = roots[tuple(sorted(row))].popleft()
        if not row:
            free.append(root)
        elif not any(row):
            shallow.append((root, sorted(adj[root] - {0})))
        else:
            stars = defaultdict(deque)
            for v in sorted(adj[root] - {0}):
                stars[len(adj[v]) - 1].append(v)
            positive = []
            for size in row:
                if size:
                    v = stars[size].popleft()
                    positive.append((v, sorted(adj[v] - {root})))
            deep.append((root, list(stars[0]), positive))
    return free, shallow, deep


def source(rows, method="small", edges=None, *, negative_test=False):
    if not isinstance(rows, (tuple, list)) or any(
            not isinstance(row, (tuple, list)) or
            any(type(n) is not int or n < 0 for n in row) for row in rows):
        raise ValueError("expected lists of nonnegative integers")
    if sum(bool(any(r)) for r in rows) < 2:
        raise ValueError("diameter six requires at least two deep branches")
    if len(rows) % 2 != 1 or sum(len(r) % 2 == 0 for r in rows) != 4:
        raise ValueError("expected odd degree and precisely four even rows, including empty rows")
    if edges is None:
        edges = construct(rows, method)
    if edges is None:
        raise ValueError(f"no certificate from {method} for those rows")
    free, shallow, deep = match_labels(rows, edges)
    branches = [f"⟨{r.count(0)}, {[n for n in r if n]}, by decide, by decide⟩"
                for r in rows if any(r)]
    counts = [len(r) for r in rows if r and not any(r)]
    lines = [
        "import GracefulDiam6.Superdock62Unified",
        "namespace GracefulDiam6.SD62.Exported",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2000000",
        "def tree : Diam6Tree where",
        "  branchesA := [" + ",\n    ".join(branches) + "]",
        f"  starsB := {counts}",
        "  starsB_pos := by decide",
        f"  centerLeaves := {sum(not r for r in rows)}",
        "  m_ge_two := by decide",
        f"def labels : Labels := ⟨{free}, {shallow}, {deep}⟩",
        "theorem verified : Hyp tree ∧ Result tree :=",
        "  superdock62 (.checked labels (by decide +kernel))",
    ]
    if negative_test:
        lines.append("example : check62 tree {labels with deep := []} = false := by decide +kernel")
        # Cross-check the universal theorems without invoking the certificate checker.
        parity = {v % 2 for row in rows for v in row if v}
        if all(0 not in row for row in rows):
            lines += ["example : Hyp tree ∧ Result tree := superdock62",
                      "  (.positive (by unfold Hyp; decide) rfl (by decide))"]
            if len(free) in (1, 2, 3):
                tag = ("", "onePositive", "twoPositive", "threePositive")[len(free)]
                lines += ["example : Hyp tree ∧ Result tree := superdock62",
                          f"  (.{tag} (by unfold Hyp; decide) rfl rfl (by decide))"]
        if not free and not counts and all(0 not in row for row in rows):
            lines += ["example : Hyp tree ∧ Result tree := superdock62",
                      "  (.complete (by unfold Hyp; decide) rfl rfl (by decide))"]
        if len(parity) == 1:
            bit = next(iter(parity))
            if len(free) == 4:
                lines += ["example : Hyp tree ∧ Result tree := superdock62",
                          f"  (.uniform (bit := {bit}) (by unfold Hyp; decide) rfl",
                          "    (by unfold UniformStars; decide))"]
            elif not free:
                core = [row for row in rows if len(row) % 2 == 0]
                if (all(r.count(0) % 2 == 1 for r in core)
                        and any(len(r) >= 4 for r in core)):
                    lines += ["example : Hyp tree ∧ Result tree := superdock62",
                              f"  (.oddOdd (bit := {bit}) (by unfold Hyp; decide) rfl",
                              "    (by decide) (by decide) (by decide) (by unfold UniformStars; decide))"]
                if (all(r.count(0) % 2 == 0 for r in core)
                        and (all(any(r) for r in core) or all(0 in r for r in core))):
                    lines += ["example : Hyp tree ∧ Result tree := superdock62",
                              f"  (.nonempty (bit := {bit}) (by unfold Hyp; decide) rfl",
                              "    (by decide) (by decide) (by unfold UniformStars; decide))"]
    return "\n".join(lines + ["#print axioms verified", "end GracefulDiam6.SD62.Exported", ""])


@cache
def _build_import():
    proc = run_safe_lean(['lake', 'build', 'GracefulDiam6.Superdock62Unified'])
    if proc.returncode:
        print(proc.stdout, proc.stderr, file=sys.stderr)
        proc.check_returncode()


def verify(code):
    """Keep generated proofs outside the module tree, even during concurrent audits."""
    _build_import()
    proc = run_safe_lean(['lake', 'env', 'lean', '-M', '2048', '-j', '1', '--stdin'], source=code)
    print(proc.stdout, end='')
    if proc.returncode:
        print(proc.stderr, file=sys.stderr)
        proc.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--rows", help="JSON list of rows, including empty rows")
    group.add_argument("--json", type=Path, help="grid Euler JSON with profiles and edges")
    parser.add_argument("--method", default="small", choices=(
        "center", "small", "two", "four", "cross", "fold", "turn", "terminal", "bridge", "shell", "gap",
        "pivots", "rotation", "donation", "parity", "split", "five", "one", "normal", "open", "partner",
        "uniform", "seam", "mixed", "short", "three"))
    parser.add_argument("--out", type=Path, help="write a new Lean file")
    parser.add_argument("--check", action="store_true", help="run the protected kernel build")
    opt = parser.parse_args()
    if opt.json:
        data = json.loads(opt.json.read_text(encoding="utf-8-sig"))
        code = source(data["profiles"], edges=data["edges"])
    else:
        code = source(json.loads(opt.rows), opt.method)
    if opt.out:
        with opt.out.open("x", encoding="utf-8") as f:
            f.write(code)
    if opt.check:
        verify(code)
    elif not opt.out:
        sys.stdout.buffer.write(code.encode("utf-8"))


if __name__ == "__main__":
    main()
