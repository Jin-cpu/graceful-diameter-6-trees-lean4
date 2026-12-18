"""Deterministic stress and regression suite for AlphaGlue (`proofs/alpha_glue.py`).

Verifies:
  1. AST anti-cheat gate (`audit_script_integrity`) on `proofs/alpha_glue.py`
     (0 findings), plus `scan_banned_tokens` on `lean/GracefulDiam6/AlphaGlue.lean`.
  2. Strict non-recursion & no-DF/TC guard: `doubled_forest.select`,
     `two_cursor.select`, and `extended_labeling._select_with_skiptape` are never
     invoked while solving via `proofs/alpha_glue.py`.
  3. Witness families `V_m` and `U_{2,m}` for all `m = 4..20` (even and odd,
     `r = 0`), inflated `U_{2,10}(q, r)` (`q in {0, 3, 10}`, `r in {0, 2}`),
     `V_{10}` (`r in {0, 2}`), `U2_3cap(q)` and `V_cap_eq4(q)` + `ShiftReflect`,
     and generalized `ShiftReflect` cores (including `E >= 1` and all-odd `D_0 = 4`).
  4. Verified 0-centered Split-4 alpha-labeling witness for `comp_008` (`n = 27`,
     `fc = 0`, `is_alpha_labeling = True`, `alpha_threshold = 9`, confirming
     `contains_s222 = True` does not forbid alpha-labelings on supergraphs).
  5. Key torture witnesses `bal_058`, `c12_042`, `mix_005`, `mix_034` (plus
     direct `D = 2` with `r = 3`), verifying both `construct_graceful_labeling`
     and `solve_tree` (exact `build_diameter6_edges` vertex numbering).
  6. Unseen pure `Alpha U Alpha` `D = 4` `NearTwin + NearTwin` trees (`n = 150..260`,
     `allow_fixed_caps=False, allow_v6_core=False`), plus direct `Cap22`,
     `NearTwin`, `CapLK`, and `Split1v2` soundness spot checks.
  7. Permutation invariance (shifted integers, string IDs, uncomparable custom
     hashable IDs, strict label-set invariance), `ValueError` outside scope
     (`comp_008`, `T_4`), and cache-cleared reversed call-order determinism.
"""
from __future__ import annotations

from pathlib import Path
import random
import sys
import time

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "audit") not in sys.path:
    sys.path.insert(0, str(ROOT / "audit"))

from adversarial_generator import build_diameter6_edges, permute_vertex_ids  # noqa: E402
from audit_lean import scan_banned_tokens  # noqa: E402
from proofs import (  # noqa: E402
    alpha_glue as ag,
    doubled_forest as df,
    extended_labeling as ext,
    kcut_closure as kc,
    two_cursor as tc,
)
from verify_graceful import (  # noqa: E402
    analyze_diameter6_tree,
    audit_script_integrity,
    verify_graceful_labeling,
)


class _OpaqueNode:
    """Hashable vertex ID supporting equality only (no `<` ordering)."""

    __slots__ = ("val",)

    def __init__(self, val: int) -> None:
        self.val = val

    def __hash__(self) -> int:
        return hash(("opaque", self.val * 1000003 + 17))

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _OpaqueNode) and self.val == other.val

    def __repr__(self) -> str:
        return f"Opaque({self.val})"


def _to_adv_edges(r: int, bs: tuple[tuple[int, ...], ...]) -> list[tuple[int, int]]:
    shallows = sorted(len(b) for b in bs if not any(s > 0 for s in b))
    arms = [
        (b.count(0), tuple(sorted(s for s in b if s > 0)))
        for b in bs
        if any(s > 0 for s in b)
    ]
    return list(build_diameter6_edges(r, shallows, arms))


def _edge_label_set(
    edges: list[tuple[object, object]], lab: dict[object, int]
) -> set[tuple[int, int]]:
    return {(min(lab[u], lab[v]), max(lab[u], lab[v])) for u, v in edges}


def _check_tree(
    tag: str,
    r: int,
    bs: tuple[tuple[int, ...], ...],
    seed: int,
    *,
    check_perms: bool = True,
    check_opaque: bool = False,
) -> str:
    edges = _to_adv_edges(r, bs)
    plan = ag.select(tuple(bs), r)
    if plan is None:
        raise ValueError(f"{tag}: alpha_glue.select returned None for r={r}, bs={bs}")
    route = plan[0]

    # Verify build(plan) consistency
    adj, c_lbl = ag.build(plan)
    if len(adj) != plan[1] + 1 or c_lbl != plan[2]:
        raise ValueError(f"{tag}: build(plan) size/center mismatch")

    f = ag.construct_graceful_labeling(edges)
    chk = verify_graceful_labeling(edges, f, expected_diameter=6)
    if not chk.valid:
        raise ValueError(f"{tag}: construct_graceful_labeling invalid: {chk.errors}")

    # Verify labeled-edge mode
    mapped = [(f[u], f[v]) for u, v in edges]
    chk_m = verify_graceful_labeling(edges, expected_diameter=6, labeled_edges_output=mapped)
    if not chk_m.valid:
        raise ValueError(f"{tag}: labeled_edges_output invalid: {chk_m.errors}")

    # Verify solve_tree matches build_diameter6_edges vertex IDs
    fs = ag.solve_tree(r, bs)
    if fs is None or not verify_graceful_labeling(edges, fs, expected_diameter=6).valid:
        raise ValueError(f"{tag}: solve_tree invalid")

    base_sig = _edge_label_set(edges, f)  # type: ignore[arg-type]
    if check_perms:
        perm = permute_vertex_ids(edges, seed, shift=701)
        fp = ag.construct_graceful_labeling(perm)
        if not verify_graceful_labeling(perm, fp, expected_diameter=6).valid:
            raise ValueError(f"{tag}: permuted labeling invalid")
        if _edge_label_set(perm, fp) != base_sig:  # type: ignore[arg-type]
            raise ValueError(f"{tag}: permutation broke strict label-set invariance")

        str_edges = [(f"n_{u}", f"n_{v}") for u, v in edges]
        fstr = ag.construct_graceful_labeling(str_edges)
        if not verify_graceful_labeling(str_edges, fstr, expected_diameter=6).valid:
            raise ValueError(f"{tag}: string-ID labeling invalid")
        if _edge_label_set(str_edges, fstr) != base_sig:  # type: ignore[arg-type]
            raise ValueError(f"{tag}: string-ID broke strict label-set invariance")

    if check_opaque:
        nodes = {v: _OpaqueNode(v) for e in edges for v in e}
        op_edges = [(nodes[u], nodes[v]) for u, v in edges]
        fop = ag.construct_graceful_labeling(op_edges)
        if not verify_graceful_labeling(op_edges, fop, expected_diameter=6).valid:
            raise ValueError(f"{tag}: opaque-ID labeling invalid")
        if _edge_label_set(op_edges, fop) != base_sig:  # type: ignore[arg-type]
            raise ValueError(f"{tag}: opaque-ID broke strict label-set invariance")

    return route


def _verify_cap(cap: ag.AlphaCap, arms: tuple[tuple[int, ...], ...]) -> None:
    n_cap, fc, carms = cap
    t2 = sum(len(a) for a in arms)
    if fc != t2:
        raise ValueError(f"cap fc={fc} != t2={t2} for {arms}")
    edges: list[tuple[int, int]] = []
    labels: dict[int, int] = {0: fc}
    nxt = 1
    for (al, wls), prof in zip(carms, arms):
        ai = nxt
        nxt += 1
        edges.append((0, ai))
        labels[ai] = al
        if sorted((len(zs) for _, zs in wls), reverse=True) != sorted(prof, reverse=True):
            raise ValueError(f"cap profile mismatch for {arms}")
        for wl, zs in wls:
            wi = nxt
            nxt += 1
            edges.append((ai, wi))
            labels[wi] = wl
            for zl in zs:
                zi = nxt
                nxt += 1
                edges.append((wi, zi))
                labels[zi] = zl
    chk = verify_graceful_labeling(edges, labels, expected_diameter=None)
    if not (chk.valid and chk.is_alpha_labeling and chk.alpha_threshold == t2):
        raise ValueError(f"cap invalid alpha-labeling for {arms}: {chk}")


def main() -> int:
    t0 = time.perf_counter()

    # 1. AST & Lean banned-token purity gates
    py_path = ROOT / "proofs" / "alpha_glue.py"
    rep = audit_script_integrity(py_path)
    if rep.findings:
        raise ValueError(f"alpha_glue.py AST findings: {rep.findings}")
    print("[PASS] proofs/alpha_glue.py AST clean (0 findings)")

    lean_path = ROOT / "lean" / "GracefulDiam6" / "AlphaGlue.lean"
    findings = scan_banned_tokens(lean_path)
    if findings:
        raise ValueError(f"AlphaGlue.lean banned tokens: {findings}")
    print("[PASS] lean/GracefulDiam6/AlphaGlue.lean banned-token scan clean")

    # 2. Instrument DF / TC / _select_with_skiptape to confirm zero calls
    forbidden_calls = {"df": 0, "tc": 0, "sws": 0}
    orig_df, orig_tc, orig_sws = df.select, tc.select, ext._select_with_skiptape

    def _guard(name: str, fn):
        def _wrapped(*args, **kwargs):
            forbidden_calls[name] += 1
            return fn(*args, **kwargs)

        return _wrapped

    df.select = _guard("df", orig_df)  # type: ignore[assignment]
    tc.select = _guard("tc", orig_tc)  # type: ignore[assignment]
    ext._select_with_skiptape = _guard("sws", orig_sws)  # type: ignore[assignment]

    try:
        # 3. Verified comp_008 0-centered Split-4 alpha-labeling witness (contains_s222=True)
        c8_edges: list[tuple[str, str]] = []
        c8_labels: dict[str, int] = {"c": 0}
        c8_spec = [
            (10, [(3, [15, 21]), (8, [14, 16]), (9, [12, 13])]),
            (11, [(2, [19, 24]), (6, [20])]),
            (26, [(1, [17, 25]), (5, [18])]),
            (27, [(4, [23]), (7, [22])]),
        ]
        for ai, (al, ws) in enumerate(c8_spec):
            av = f"a{ai}"
            c8_edges.append(("c", av))
            c8_labels[av] = al
            for wi, (wl, zs) in enumerate(ws):
                wv = f"w{ai}_{wi}"
                c8_edges.append((av, wv))
                c8_labels[wv] = wl
                for zi, zl in enumerate(zs):
                    zv = f"z{ai}_{wi}_{zi}"
                    c8_edges.append((wv, zv))
                    c8_labels[zv] = zl
        c8_prof = analyze_diameter6_tree(c8_edges)
        c8_chk = verify_graceful_labeling(c8_edges, c8_labels, expected_diameter=6)
        if not (
            c8_prof is not None
            and c8_prof.contains_s222
            and c8_prof.n_edges == 27
            and c8_chk.valid
            and c8_chk.center_label == 0
            and c8_chk.is_alpha_labeling
            and c8_chk.alpha_threshold == 9
        ):
            raise ValueError(f"comp_008 witness check failed: prof={c8_prof}, chk={c8_chk}")
        print("[PASS] comp_008 alpha witness verified (n=27, fc=0, thr=9, contains_s222=True)")

        # 4. Out-of-scope ValueError checks (comp_008, T_4)
        for oos_name, oos_r, oos_bs in (
            ("comp_008", 0, ((2, 2, 2), (2, 1), (2, 1), (1, 1))),
            ("T_4", 0, ((1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1, 1))),
        ):
            oos_edges = _to_adv_edges(oos_r, oos_bs)
            if ag.construct_alpha_glue_labeling(oos_edges) is not None:
                raise ValueError(f"Expected None on out-of-scope {oos_name}")
            raised = False
            try:
                ag.construct_graceful_labeling(oos_edges)
            except ValueError:
                raised = True
            if not raised:
                raise ValueError(f"Expected ValueError on out-of-scope {oos_name}")
        print("[PASS] Out-of-scope rejection verified (comp_008, T_4)")

        # 5. V_m and U_{2,m} for all m = 4..20 (even and odd, r = 0) + inflation
        sweep: list[tuple[str, int, tuple[tuple[int, ...], ...]]] = []
        for m in range(4, 21):
            pure = tuple((1,) * (2 * j) for j in range(2, m))
            sweep.append((f"V_{m}", 0, pure + ((1, 1, 0, 0), (1, 1, 1, 1, 0, 0))))
            sweep.append(
                (f"U2_{m}", 0, pure + ((1, 1, 0, 0), (1, 1, 1, 1, 0, 0), (0, 0), (0, 0)))
            )
        pure10 = tuple((1,) * (2 * j) for j in range(2, 10))
        for q in (0, 3, 10):
            for r in (0, 2):
                sweep.append(
                    (
                        f"U2_10_q{q}_r{r}",
                        r,
                        pure10
                        + ((1, 1) + (0,) * (2 + q), (1, 1, 1, 1, 0, 0), (0, 0), (0, 0)),
                    )
                )
        for r in (0, 2):
            sweep.append((f"V_10_r{r}", r, pure10 + ((1, 1, 0, 0), (1, 1, 1, 1, 0, 0))))

        # Generalized ShiftReflect cores (E >= 1 odd/even mix, all-odd D_0 = 4) + all 4 fixed caps
        gen_cores = [
            ("sr_mix", ((1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1))),
            ("sr_odd4", ((1,), (1, 1, 1), (1, 1, 1), (1, 1, 1, 1, 1))),
        ]
        for cname, core in gen_cores:
            sweep.append((f"{cname}_V", 1, core + ((1, 1, 0, 0), (1, 1, 1, 1, 0, 0))))
            sweep.append(
                (f"{cname}_U2_q4", 2, core + ((1, 1, 0, 0, 0, 0, 0, 0), (1, 1, 1, 1, 0, 0), (0, 0), (0, 0)))
            )
            sweep.append((f"{cname}_U2_3_q3", 1, core + ((1, 1, 0, 0, 0, 0, 0), (0, 0), (0, 0))))
            sweep.append((f"{cname}_Veq4_q3", 1, core + ((1, 1, 0, 0, 0, 0, 0), (1, 1, 1, 1))))

        # 6. Key torture witnesses (bal_058, c12_042, mix_005, mix_034) + W_4 + direct D=2
        torture_cases: list[tuple[str, int, tuple[tuple[int, ...], ...]]] = [
            ("bal_058", 0, ((3, 2), (3, 2), (2, 2, 1), (1, 1))),
            ("c12_042", 0, ((1, 1, 1), (2, 2), (2, 1), (2, 1))),
            (
                "mix_005",
                1,
                (
                    (2, 1, 1, 1),
                    (2, 2, 1),
                    (2, 2, 1, 1, 0),
                    (2, 2, 1),
                    (2, 2, 2, 1, 1, 0, 0),
                    (2, 2, 1, 1),
                ),
            ),
            (
                "mix_034",
                1,
                (
                    (2, 2),
                    (2, 2, 1, 1, 0),
                    (2, 2, 2, 1, 1),
                    (2, 2, 0),
                    (2, 1, 0, 0),
                    (2, 2, 2, 2, 2, 0),
                    (2, 2, 1, 1, 1),
                ),
            ),
            ("direct_D2_r3", 3, ((3, 2, 1), (4, 2, 1))),
        ]

        for idx, (tag, r, bs) in enumerate(sweep):
            _check_tree(tag, r, bs, 3000 + idx, check_perms=(idx % 4 == 0 or tag in ("V_5", "U2_5", "U2_10_q3_r2")))
        print(f"[PASS] V_m/U2_m (m=4..20 even & odd), inflation & generalized SR cores: {len(sweep)}/{len(sweep)}")

        for idx, (tag, r, bs) in enumerate(torture_cases):
            route = _check_tree(tag, r, bs, 4000 + idx, check_perms=True, check_opaque=(idx < 2))
            print(f"[PASS] {tag}: {route}")

        # 7. Unseen pure Alpha U Alpha NearTwin + NearTwin (n = 150..260, no fixed, no v6)
        rng = random.Random(20261218)
        nt_count = 0
        for _ in range(20):
            while True:
                k1 = rng.randint(5, 14)
                k2 = rng.randint(5, 14)
                c1 = [rng.randint(1, 5) for _ in range(k1 - 1)]
                c2 = [rng.randint(1, 5) for _ in range(k2 - 1)]
                br = (
                    tuple(sorted(c1 + [rng.randint(1, 5)], reverse=True)),
                    tuple(sorted(c1 + [rng.randint(1, 5)], reverse=True)),
                    tuple(sorted(c2 + [rng.randint(1, 5)], reverse=True)),
                    tuple(sorted(c2 + [rng.randint(1, 5)], reverse=True)),
                )
                r = rng.randint(0, 4)
                n_tot = r + sum(1 + len(b) + sum(b) for b in br)
                if 150 <= n_tot <= 260:
                    break
            edges = _to_adv_edges(r, br)
            lab = ag.construct_alpha_glue_labeling(
                edges, allow_fixed_caps=False, allow_v6_core=False
            )
            if lab is None or not verify_graceful_labeling(edges, lab, expected_diameter=6).valid:
                raise ValueError(f"Pure NearTwin+NearTwin failed on r={r}, br={br}")
            nt_count += 1
        print(f"[PASS] Unseen pure NearTwin+NearTwin (no fixed, no v6, n=150..260): {nt_count}/20")

        # 8. Direct cap soundness spot checks
        c22 = ag.cap_22((3, 1), (2, 1))
        if c22 is None:
            raise ValueError("cap_22((3,1),(2,1)) returned None")
        _verify_cap(c22, ((3, 1), (2, 1)))
        for k in (2, 5, 12, 25):
            common = [rng.randint(1, 5) for _ in range(k - 1)]
            a1 = tuple(sorted(common + [rng.randint(1, 5)], reverse=True))
            a2 = tuple(sorted(common + [rng.randint(1, 5)], reverse=True))
            cnt = ag.cap_near_twin(a1, a2)
            if cnt is None:
                raise ValueError(f"cap_near_twin failed on k={k}")
            _verify_cap(cnt, (a1, a2))
        clk = ag.cap_lk((3, 2, 1, 1), (2, 2, 1))
        if clk is not None:
            _verify_cap(clk, ((3, 2, 1, 1), (2, 2, 1)))
        cs12 = ag.cap_split_1_vs_2_gen((2, 2, 1, 1), (2, 1), (2, 1))
        if cs12 is not None:
            _verify_cap(cs12, ((2, 2, 1, 1), (2, 1), (2, 1)))
        print("[PASS] Direct cap builder alpha-labeling checks passed")

        # 9. Cache-cleared reversed call-order determinism
        det_subset = torture_cases + sweep[:8]
        ag.select.cache_clear()
        fwd = {tag: ag.construct_graceful_labeling(kc.build_canonical_edges(r, bs)) for tag, r, bs in det_subset}
        ag.select.cache_clear()
        for tag, r, bs in reversed(det_subset):
            got = ag.construct_graceful_labeling(kc.build_canonical_edges(r, bs))
            if got != fwd[tag]:
                raise ValueError(f"Order-dependent AlphaGlue output on {tag}")
        print(f"[PASS] Cache-cleared reversed call-order determinism ({len(det_subset)}/{len(det_subset)})")

        if any(v != 0 for v in forbidden_calls.values()):
            raise ValueError(f"Forbidden fallback invoked: {forbidden_calls}")
        print("[PASS] Zero calls to doubled_forest / two_cursor / _select_with_skiptape")
    finally:
        df.select = orig_df  # type: ignore[assignment]
        tc.select = orig_tc  # type: ignore[assignment]
        ext._select_with_skiptape = orig_sws  # type: ignore[assignment]

    dt = time.perf_counter() - t0
    print(f"[PASS] AlphaGlue stress suite passed cleanly ({dt:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
