"""Stress tests & purity gates for Theorem Q3 (`E_A = 4t`) and Theorem B (`B1`/`B2`).

Verifies:
1. AST anti-cheat gate (`audit_script_integrity`) + strict AST checks (0 `while`, 0 recursion,
   0 `itertools`, 0 large literals >= 50, 0 benchmark case-ID strings) on `proofs/superdock62_ext.py`.
2. Lean banned-token scan (`audit_lean.scan_banned_tokens`) on `lean/GracefulDiam6/Superdock62Ext.lean`.
3. Single-use generator iterable handling in `select` / `_canon_branches`.
4. Exhaustive `E_A = 8` (`('F_20',)*4` prefix + all 330 pumped `prof_last` x 4 `rem_r` = 1,320 trees),
   exhaustive `E_A = 12` (`556` `SPECIAL_330_EVEN_E` & `LAST` tails), direct simultaneous `(2, 2)`
   pumped execution of all 191 strictly nice `FIRST` certs, and 20 diverse `SPECIAL_330_EVEN_E`
   odd-branch combinations (incl. `pre_b` of length 2 and 4).
5. B1 & B2 exhaustive corner sweeps (`384 + 384 = 768` trees) plus concrete `comp_008` and `c12_042`.
6. Random unseen `n = 150..350` scaling (100 Q3 + 60 B1/B2, fixed seed `2026121805`).
7. Permutation invariance (strict induced labeled-edge-set invariance across shuffled ints,
   shifted ints, and string IDs + edge shuffling/flipping) and branch/star order-independence.
8. Negative-scope checks (`E_A = 4t + 2`, incomplete trees, even `D` outside B1/B2).
"""
from __future__ import annotations

import ast
import itertools
import os
from pathlib import Path
import random
import re
import sys
import time

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import build_diameter6_edges  # noqa: E402
from audit_lean import scan_banned_tokens  # noqa: E402
from proofs import construct_labeling as base  # noqa: E402
from proofs import superdock62 as s62  # noqa: E402
from proofs import superdock62_ext as s62e  # noqa: E402
from verify_graceful import audit_script_integrity, verify_graceful_labeling  # noqa: E402

CASE_ID_RE = re.compile(
    r"\b(?:comp|d4ev|bal|c12|mix|ps1|u11|rich|sge2|n23|n24)_\d{2,4}\b"
    r"|\b(?:W|V|T|U2)_m\d+\b"
)


def _find_call_cycles(tree: ast.AST) -> list[list[str]]:
    funcs: dict[str, ast.AST] = {}
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            funcs[node.name] = node
    graph: dict[str, set[str]] = {name: set() for name in funcs}
    for name, fnode in funcs.items():
        for sub in ast.walk(fnode):
            if sub is fnode or not isinstance(sub, ast.Call):
                continue
            callee = None
            if isinstance(sub.func, ast.Name):
                callee = sub.func.id
            elif isinstance(sub.func, ast.Attribute):
                callee = sub.func.attr
            if callee in funcs:
                graph[name].add(callee)
    cycles: list[list[str]] = []
    for name in sorted(funcs):
        if name in graph[name]:
            cycles.append([name, name])
    idx_c = [0]
    stack: list[str] = []
    low: dict[str, int] = {}
    idx: dict[str, int] = {}
    on: set[str] = set()

    def sc(v: str) -> None:
        idx[v] = low[v] = idx_c[0]
        idx_c[0] += 1
        stack.append(v)
        on.add(v)
        for w in graph[v]:
            if w not in idx:
                sc(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            scc: list[str] = []
            while True:
                w = stack.pop()
                on.remove(w)
                scc.append(w)
                if w == v:
                    break
            if len(scc) >= 2:
                cycles.append(sorted(scc))

    for name in sorted(funcs):
        if name not in idx:
            sc(name)
    return cycles


def _strict_ast_audit(path: Path) -> None:
    rep = audit_script_integrity(path)
    if not rep.clean or rep.findings:
        raise ValueError(f"audit_script_integrity failed on {path}: {rep.findings}")
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.While):
            raise ValueError(f"while loop at line {node.lineno}")
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in ("itertools", "random", "json", "time", "zlib", "z3", "pulp", "ortools", "scipy"):
                    raise ValueError(f"banned import {a.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in ("itertools", "random", "json", "time", "zlib", "z3", "pulp", "ortools", "scipy"):
                raise ValueError(f"banned from-import {node.module} at line {node.lineno}")
        if isinstance(node, (ast.Dict, ast.List, ast.Tuple, ast.Set)):
            sz = len(node.keys) if isinstance(node, ast.Dict) else len(node.elts)
            if sz >= 50:
                raise ValueError(f"large literal ({sz}) at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            hits = CASE_ID_RE.findall(node.value)
            if hits:
                raise ValueError(f"case-ID string {hits} at line {node.lineno}")
    raw_hits = CASE_ID_RE.findall(src)
    if raw_hits:
        raise ValueError(f"raw case-ID hits: {raw_hits}")
    cycles = _find_call_cycles(tree)
    if cycles:
        raise ValueError(f"recursion cycles: {cycles}")


def _induced_edges(edges, lbl) -> tuple[tuple[int, int], ...]:
    return tuple(sorted((min(lbl[u], lbl[v]), max(lbl[u], lbl[v])) for u, v in edges))


def _verify_zc(edges, lbl, tag: str) -> None:
    if lbl is None:
        raise ValueError(f"{tag}: returned None")
    rep = verify_graceful_labeling(edges, lbl, expected_diameter=6)
    if not rep.valid:
        raise ValueError(f"{tag}: invalid labeling: {rep.errors[:3]}")
    mapped = [(lbl[u], lbl[v]) for u, v in edges]
    rep2 = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not rep2.valid:
        raise ValueError(f"{tag}: invalid labeled-edges: {rep2.errors[:3]}")
    c, _, _, _ = base._parse_diameter6_tree(list(edges))
    if lbl[c] != 0:
        raise ValueError(f"{tag}: expected center label 0, got {lbl[c]}")


def _check_perm_invariant(fn, edges, seed: int, trials: int = 5, tag: str = "") -> None:
    base_edges = list(edges)
    out1 = fn(list(base_edges))
    out2 = fn(list(base_edges))
    _verify_zc(base_edges, out1, f"{tag}_base")
    if dict(out1) != dict(out2):
        raise ValueError(f"{tag}: non-deterministic on identical input")
    sig = _induced_edges(base_edges, out1)
    verts = sorted({v for e in base_edges for v in e}, key=str)
    rng = random.Random(seed)
    modes = ("shuffled_int", "shifted_int", "string_id")
    for t in range(trials):
        mode = modes[t % 3]
        if mode == "shuffled_int":
            pv = list(range(len(verts)))
        elif mode == "shifted_int":
            pv = list(range(1000 * (t + 1), 1000 * (t + 1) + len(verts)))
        else:
            pv = [f"v{t}_{i:04d}" for i in range(len(verts))]
        rng.shuffle(pv)
        vmap = dict(zip(verts, pv))
        pe = []
        for u, v in base_edges:
            a, b = vmap[u], vmap[v]
            if rng.random() < 0.5:
                a, b = b, a
            pe.append((a, b))
        rng.shuffle(pe)
        po = fn(pe)
        _verify_zc(pe, po, f"{tag}_perm_{t}")
        if _induced_edges(pe, po) != sig:
            raise ValueError(f"{tag}: induced labeled edge set changed on trial {t} ({mode})")


def _mk_edges(r: int, branches) -> list[tuple[int, int]]:
    return build_diameter6_edges(r, [], [(0, tuple(b)) for b in branches])


def main() -> int:
    t0 = time.perf_counter()

    py_path = ROOT / "proofs" / "superdock62_ext.py"
    lean_path = ROOT / "lean" / "GracefulDiam6" / "Superdock62Ext.lean"

    # 1. AST & Lean banned-token scan
    _strict_ast_audit(py_path)
    print("1. AST audit on proofs/superdock62_ext.py: CLEAN (strict, 0 findings)")

    banned = scan_banned_tokens(lean_path)
    if banned:
        raise ValueError(f"Lean banned tokens in {lean_path}: {banned}")
    print("2. Lean banned-token scan on Superdock62Ext.lean: CLEAN (0 hits)")

    # 3. Single-use generator iterable test
    gen_bs = ((x for x in b) for b in ([2, 1], [2, 2, 2], [2, 1], [1, 1]))
    p_gen = s62e.select(gen_bs, 0)
    if p_gen is None or p_gen[0] != "b1":
        raise ValueError(f"generator iterable failed: {p_gen!r}")
    adj_g, c_g = s62e.build(p_gen)
    if c_g != 0 or len(adj_g) != 28:
        raise ValueError(f"generator build mismatch: c={c_g}, V={len(adj_g)}")
    print("3. Single-use generator iterable select/build: PASS")

    # 4. Theorem Q3 exhaustive E_A=8 (1,320), E_A=12 (556), 191 pumped nice4, diverse 330
    _, _, _, _, c62_map = s62._load_certificates()
    nice4 = s62e._nice_c62_map()
    assert len(c62_map) == 330 and len(nice4) == 191
    rep_pumped = {
        "F_20": [1, 3],
        "P_40": [1, 3, 1, 3, 1, 3],
        "P_11": [1, 3, 1, 2],
        "P_02": [2, 4, 2, 4, 2, 4],
        "P_22": [1, 3, 1, 3, 2, 4],
        "P_13": [1, 3, 1, 2, 4, 2],
        "P_04": [2, 4, 2, 4, 2, 4, 2, 4],
        "P_24": [1, 3, 1, 3, 2, 4, 2, 4],
    }
    pre4 = [rep_pumped["F_20"]] * 4
    odd_by_r = {0: [[1]], 1: [[2]], 2: [[1, 2, 2]], 3: [[2, 2, 2]]}

    cnt_ea8 = 0
    for prof, rdict in c62_map.items():
        tail = [rep_pumped[nm] for nm in prof]
        for rr in range(4):
            edges = _mk_edges(2, pre4 + tail + odd_by_r[rr])
            lbl = s62e.solve_q3_edges(edges)
            _verify_zc(edges, lbl, f"Q3_EA8_{prof}_{rr}")
            cnt_ea8 += 1
    assert cnt_ea8 == 1320

    cnt_ea12 = 0
    for prof, rdict in c62_map.items():
        tail = [rep_pumped[nm] for nm in prof]
        for rr, rec in rdict.items():
            if rec[0] in ("SPECIAL_330_EVEN_E", "LAST"):
                edges = _mk_edges(3, pre4 * 2 + tail + odd_by_r[rr])
                lbl = s62e.solve_q3_edges(edges)
                _verify_zc(edges, lbl, f"Q3_EA12_{prof}_{rr}")
                cnt_ea12 += 1
    assert cnt_ea12 == 556

    # All 191 nice4 certs executed with simultaneous (a_oo=2, b_ee=2) pumping
    spec_base = {
        "F_20": (2, 0, False, False),
        "P_40": (4, 0, True, False),
        "P_11": (1, 1, True, True),
        "P_02": (0, 2, False, True),
        "P_22": (2, 2, True, True),
        "P_13": (1, 3, True, True),
        "P_04": (0, 4, False, True),
        "P_24": (2, 4, True, True),
    }
    cnt_191 = 0
    for prof, cert in sorted(nice4.items()):
        ev_four = []
        for i, nm in enumerate(cert[1]):
            bo, be, ho, he = spec_base[nm]
            st = [1] * (bo + (4 if ho else 0)) + [2] * (be + (8 if he else 0))
            tn, a, b = s62.classify_even_parent(st)
            assert tn == nm
            ev_four.append((tn, a, b, i, st))
        ev_arr, loc_steps, reg_atoms = s62e._expand_c62_four_block(ev_four, cert, 0)
        adj, c0 = s62._execute_adj_labeling(
            list(ev_arr) + [[1]],
            [(u - 1, dep) for u, dep in loc_steps] + [(4, 1)],
            list(reg_atoms) + ["o"],
            1,
        )
        assert c0 == 0
        edges = _mk_edges(1, list(ev_arr) + [[1]])
        orig, _ = s62e._parse(edges)
        _verify_zc(edges, base._map_labeled_adj_to_original(*orig, adj, c0), f"Q3_nice4_{prof}")
        cnt_191 += 1
    assert cnt_191 == 191

    # Diverse SPECIAL_330_EVEN_E odd-branch combinations (including pre_b of len 2 and 4)
    tail330 = [rep_pumped[nm] for nm in ("P_40", "P_40", "P_02", "P_04")]
    rng = random.Random(2026121805)
    cnt_330 = 0
    for u in (1, 2, 3):
        for _ in range(7):
            odds = []
            for _ in range(2 * u):
                no = rng.choice([1, 3, 5])
                ne = rng.choice([0, 2, 4]) if no >= 3 else 0
                odds.append([1] * no + [2] * ne)
            odds.append([1] if (cnt_330 % 2 == 0) else [1, 2, 2])
            edges = _mk_edges(cnt_330 % 4, pre4 + tail330 + odds)
            _verify_zc(edges, s62e.solve_q3_edges(edges), f"Q3_330_{cnt_330}")
            cnt_330 += 1
            if cnt_330 == 20:
                break
        if cnt_330 == 20:
            break
    print(f"4. Theorem Q3 exhaustive: EA8={cnt_ea8}/1320, EA12={cnt_ea12}/556, nice4_pumped={cnt_191}/191, 330_div={cnt_330}/20 PASS")

    # 5. B1 & B2 exhaustive corner sweeps (384 + 384) + comp_008 & c12_042
    cnt_b1 = 0
    for vb1, ua2, vb2, vb3, vb4, ua4, ua5 in itertools.product((0, 1), repeat=7):
        for ws9 in (0, 1, 2):
            br = [
                [1, 2 * vb1 + 2],
                [2 * ua2 + 1, 2 * vb2 + 2],
                [2 * vb3 + 2, 2 * vb4 + 2, ws9 + 2],
                [2 * ua4 + 1, 2 * ua5 + 1],
            ]
            edges = _mk_edges(cnt_b1 % 3, br)
            _verify_zc(edges, s62e.solve_d4_2223_edges(edges), f"B1_c_{cnt_b1}")
            cnt_b1 += 1
    assert cnt_b1 == 384

    cnt_b2 = 0
    for vb1, ua2, ua3, ua4, vb2, vb3, vb4 in itertools.product((0, 1), repeat=7):
        for ws9 in (0, 1, 2):
            br = [
                [2 * vb1 + 2, ws9 + 1],
                [1, 2 * ua2 + 1, 2 * ua3 + 1],
                [2 * ua4 + 1, 2 * vb2 + 2],
                [2 * vb3 + 2, 2 * vb4 + 2],
            ]
            edges = _mk_edges(cnt_b2 % 3, br)
            _verify_zc(edges, s62e.solve_d4_2223_edges(edges), f"B2_c_{cnt_b2}")
            cnt_b2 += 1
    assert cnt_b2 == 384

    c008_edges = _mk_edges(0, [[2, 1], [2, 2, 2], [2, 1], [1, 1]])
    c042_edges = _mk_edges(0, [[1, 1, 1], [2, 2], [2, 1], [2, 1]])
    _check_perm_invariant(s62e.construct_graceful_labeling, c008_edges, seed=1008, trials=8, tag="comp_008")
    _check_perm_invariant(s62e.construct_graceful_labeling, c042_edges, seed=1042, trials=8, tag="c12_042")
    print(f"5. Theorem B corners: B1={cnt_b1}/384, B2={cnt_b2}/384, comp_008 & c12_042 perm-invariant PASS")

    # 6. Random unseen n = 150..350 (100 Q3 + 60 B1/B2) + perm invariance
    q3_unseen = 0
    for idx in range(100):
        while True:
            t_blk = [1, 2, 3, 4][idx % 4]
            u_val = idx % 3
            r_c = idx % 6
            s_hi = 10 if t_blk == 1 else (6 if t_blk == 2 else 4)
            ev_lens = [2, 4, 6, 8] if t_blk <= 2 else [2, 4, 6]
            od_lens = [1, 3, 5, 7] if t_blk <= 2 else [1, 3, 5]
            br = [[rng.randint(1, s_hi) for _ in range(rng.choice(ev_lens))] for _ in range(4 * t_blk)]
            br += [[rng.randint(1, s_hi) for _ in range(rng.choice(od_lens))] for _ in range(2 * u_val + 1)]
            n = r_c + sum(1 + len(b) + sum(b) for b in br)
            if 150 <= n <= 350:
                break
        edges = _mk_edges(r_c, br)
        if idx < 15:
            _check_perm_invariant(s62e.solve_q3_edges, edges, seed=2000 + idx, trials=5, tag=f"Q3_u_{idx}")
        else:
            _verify_zc(edges, s62e.solve_q3_edges(edges), f"Q3_u_{idx}")
        # Order-independence check on first 10
        if idx < 10:
            adj1, _ = s62e.build(s62e.select(br, r_c))
            sig1 = tuple(sorted((min(u, v), max(u, v)) for u, ys in adj1.items() for v in ys if u < v))
            br2 = [list(reversed(b)) for b in reversed(br)]
            rng.shuffle(br2)
            for b in br2:
                rng.shuffle(b)
            adj2, _ = s62e.build(s62e.select(br2, r_c))
            sig2 = tuple(sorted((min(u, v), max(u, v)) for u, ys in adj2.items() for v in ys if u < v))
            if sig1 != sig2:
                raise ValueError(f"Q3_u_{idx}: order-dependent")
        q3_unseen += 1

    b_unseen = 0
    for idx in range(60):
        while True:
            r_c = idx % 6
            if idx < 30:
                br = [
                    [1, 2 * rng.randint(2, 22) + 2],
                    [2 * rng.randint(2, 22) + 1, 2 * rng.randint(2, 22) + 2],
                    [2 * rng.randint(2, 22) + 2, 2 * rng.randint(2, 22) + 2, rng.randint(2, 40)],
                    [2 * rng.randint(2, 22) + 1, 2 * rng.randint(2, 22) + 1],
                ]
            else:
                br = [
                    [2 * rng.randint(2, 22) + 2, rng.randint(1, 40)],
                    [1, 2 * rng.randint(2, 22) + 1, 2 * rng.randint(2, 22) + 1],
                    [2 * rng.randint(2, 22) + 1, 2 * rng.randint(2, 22) + 2],
                    [2 * rng.randint(2, 22) + 2, 2 * rng.randint(2, 22) + 2],
                ]
            n = r_c + sum(1 + len(b) + sum(b) for b in br)
            if 150 <= n <= 350:
                break
        edges = _mk_edges(r_c, br)
        if idx < 15:
            _check_perm_invariant(s62e.solve_d4_2223_edges, edges, seed=3000 + idx, trials=5, tag=f"B_u_{idx}")
        else:
            _verify_zc(edges, s62e.solve_d4_2223_edges(edges), f"B_u_{idx}")
        if idx < 10:
            adj1, _ = s62e.build(s62e.select(br, r_c))
            sig1 = tuple(sorted((min(u, v), max(u, v)) for u, ys in adj1.items() for v in ys if u < v))
            br2 = [list(b) for b in br]
            rng.shuffle(br2)
            for b in br2:
                rng.shuffle(b)
            adj2, _ = s62e.build(s62e.select(br2, r_c))
            sig2 = tuple(sorted((min(u, v), max(u, v)) for u, ys in adj2.items() for v in ys if u < v))
            if sig1 != sig2:
                raise ValueError(f"B_u_{idx}: order-dependent")
        b_unseen += 1
    print(f"6. Unseen n=150..350: Q3={q3_unseen}/100, B={b_unseen}/60 (perm + order-indep) PASS")

    # 7. Negative-scope checks
    neg_cases = [
        ("EA_6", _mk_edges(0, [[1, 1]] * 6 + [[1]])),
        ("EA_2", _mk_edges(0, [[1, 1], [1, 1], [1]])),
        ("incomplete_L2", build_diameter6_edges(0, [], [(1, (1, 1)), (0, (1, 1)), (0, (1, 1)), (0, (1, 1)), (0, (1,))])),
        ("shallow_B", build_diameter6_edges(0, [2], [(0, (1, 1)), (0, (1, 1)), (0, (1, 1)), (0, (1, 1)), (0, (1,))])),
        ("evenD_outside_B", _mk_edges(0, [[1, 1], [1, 1], [1, 1], [1, 1]])),
    ]
    for nm, edges in neg_cases:
        assert s62e.solve_q3_edges(edges) is None, nm
        assert s62e.solve_d4_2223_edges(edges) is None, nm
        try:
            s62e.construct_graceful_labeling(edges)
            raise AssertionError(f"{nm} should raise ValueError")
        except ValueError:
            pass
    print(f"7. Negative-scope checks: {len(neg_cases)}/{len(neg_cases)} PASS")

    dt = time.perf_counter() - t0
    print(f"ALL stress_superdock62_ext CHECKS PASSED in {dt:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
