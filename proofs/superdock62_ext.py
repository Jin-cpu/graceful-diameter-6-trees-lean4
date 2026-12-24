"""Closed-form extensions of complete-tree Superdock 6.2 (`Q3`) and `D = 4, m = (2, 2, 2, 3)` bridges (`B1`, `B2`).

Pure deterministic, zero-search, zero-backtracking, zero-recursion, zero-`while` constructors
for 0-centered graceful labelings of complete diameter-6 trees (with arbitrary `r >= 0`
center leaves), machine-checked in `lean/GracefulDiam6/Superdock62Ext.lean`:

1. **Theorem Q3** (`theorem_Q3_superdock_4t_zeroCentered`, zero DP, zero new certificates):
   Every complete diameter-6 tree with odd height-3 center degree `D = 4t + (2u + 1)`
   (`t >= 1, u >= 0`), `E_A = 4t` even-length branches of arbitrary positive even lengths
   `2k_i >= 2`, `O_A = 2u + 1` odd-length branches, arbitrary `L3` star sizes `s(w) >= 1`,
   and arbitrary `r >= 0` center leaves. Reuses the 191 strictly nice `FIRST` 4-parent
   certificates in `certificates/superdock62.txt.z` via `k >= 6` pigeonhole peeling.
2. **Theorem B** (`theorem_B1_d4_2223_zeroCentered`, `theorem_B2_d4_2223_zeroCentered`,
   zero DP, zero tables): Two 8-parameter complete `D = 4, m = (2, 2, 2, 3)` 1-step
   `L2`-bridge subfamilies with arbitrary `r >= 0` center leaves (`f(c) = 0`).
"""
from __future__ import annotations

from functools import lru_cache
from typing import Hashable, Iterable

if __package__:
    from . import construct_labeling as base
    from . import superdock62 as s62
else:
    import construct_labeling as base
    import superdock62 as s62

Branch = tuple[int, ...]
Edge = tuple[Hashable, Hashable]
Graph = dict[int, set[int]]


def _perms3(seq: list[int]) -> list[tuple[int, int, int]]:
    a, b, c = seq[0], seq[1], seq[2]
    return [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]


def _canon_branches(bs: Iterable[Iterable[int]]) -> list[Branch]:
    """Canonical permutation-invariant branch list (materializes single-use iterables)."""
    norm: list[Branch] = []
    for b in bs:
        bl = list(b)
        if not bl:
            continue
        pos = sorted(int(x) for x in bl if x > 0)
        zeros = sum(1 for x in bl if x == 0)
        norm.append(tuple(pos + [0] * zeros))
    norm.sort(key=lambda b: (0 if any(x > 0 for x in b) else 1, len(b), b))
    return norm


def _parse(edge_list: list[Edge]):
    c, aa, bb, rr = base._parse_diameter6_tree(edge_list)
    bs = [
        tuple(sorted(len(leaves) for _, leaves in stars)) + (0,) * len(p)
        for _, p, stars in aa
    ] + [(0,) * len(xs) for _, xs in bb]
    return (c, aa, bb, rr), _canon_branches(bs)


# =============================================================================
# 1. Theorem Q3: Complete-Tree E_A = 4t Generalization of Theorem Q
# =============================================================================
@lru_cache(maxsize=1)
def _nice_c62_map():
    _, _, _, _, c62_map = s62._load_certificates()
    nice4 = {}
    for prof, rdict in c62_map.items():
        for rec in rdict.values():
            if rec[0] == "FIRST" and rec[6]:
                nice4[prof] = rec
                break
    return nice4


def _expand_c62_four_block(ev_four: list[tuple], cert, shift_r: int):
    """Expand one pumped Superdock62 4-parent certificate into arranged branches,
    local 1-based Stage-1 `(slot, dep)` steps, and Stage-2 atom list."""
    _, _, g_walk, g_deps, _, base_facs, is_all_nice, o_choices, e_choices = cert
    deps_pumped = list(g_deps)
    pumped_ops = []
    for p_i in range(4):
        _, a_oo, b_ee, _, _ = ev_four[p_i]
        if a_oo > 0:
            st_o, pos_o = o_choices[p_i]
            deps_pumped[st_o] += 2 * a_oo
            pumped_ops.append((st_o, "oo", a_oo, pos_o + shift_r))
        if b_ee > 0:
            st_e, pos_e = e_choices[p_i]
            deps_pumped[st_e] += 4 * b_ee
            pumped_ops.append((st_e, "eeee", b_ee, pos_e + shift_r))
    pumped_ops.sort(key=lambda x: (x[0], 0 if x[1] == "eeee" else 1))

    fac_starts = []
    acc_len = 0
    for at in base_facs:
        fac_starts.append((acc_len, acc_len + len(at), at))
        acc_len += len(at)

    per_fac_ins: list[list[tuple[int, str]]] = [[] for _ in base_facs]
    for _, blk_kind, cnt_blk, w_pos in pumped_ops:
        chosen_f = None
        for f_idx, (fa, fb, at) in enumerate(fac_starts):
            if fa <= w_pos <= fb:
                rel = w_pos - fa
                is_term_f = (not is_all_nice) and (f_idx == len(base_facs) - 1)
                spec_e, spec_o = s62._atom_allowed_sets(at, is_term_f)
                allowed = spec_e if blk_kind == "eeee" else spec_o
                if rel in allowed:
                    chosen_f = (f_idx, rel)
                    break
        if chosen_f is None:
            raise ValueError("Invalid Q3 pumping insertion position")
        f_idx, rel = chosen_f
        for _ in range(cnt_blk):
            per_fac_ins[f_idx].append((rel, blk_kind))

    region_atoms: list[str] = []
    for f_idx, at in enumerate(base_facs):
        is_term_f = (not is_all_nice) and (f_idx == len(base_facs) - 1)
        region_atoms.extend(s62._decompose_pumped_atom(at, per_fac_ins[f_idx], is_term_f))

    cw_pumped = "".join(region_atoms)[shift_r:]
    f_c = {0: 0, 1: 0, 2: -1, 3: 1, 4: -2, 5: 2}
    ext_g = (0,) + g_walk + (5,)
    pbs = []
    co = 0
    for idx_s, u_s in enumerate(g_walk):
        no = f_c[u_s] + f_c[ext_g[idx_s + 2]]
        pbs.append((u_s, no - co))
        co = no

    mn = sum(deps_pumped)
    lp, rp = 0, mn - 1
    own: dict[int, int] = {}
    for (uu, dlt), dv in zip(pbs, deps_pumped):
        pl = (dv + dlt) // 2
        qr = (dv - dlt) // 2
        for x in range(lp, lp + pl):
            own[x] = uu
        for x in range(rp - qr + 1, rp + 1):
            own[x] = uu
        lp += pl
        rp -= qr
    ctx = [v for k_off in range(mn // 2) for v in (mn - 1 - k_off, k_off)]
    gw_pumped = "".join(str(own[x]) for x in ctx)

    par_demands: dict[int, list[str]] = {1: [], 2: [], 3: [], 4: []}
    for ch_p, ch_par in zip(gw_pumped, cw_pumped):
        par_demands[int(ch_p)].append(ch_par)
    ev_arranged = [
        s62._arrange_branch(ev_four[p_i][4], "".join(par_demands[p_i + 1]))
        for p_i in range(4)
    ]
    return ev_arranged, list(zip(g_walk, deps_pumped)), region_atoms


def _select_q3(br: list[Branch], r: int):
    if r < 0 or len(br) < 5 or len(br) % 2 == 0:
        return None
    if not all(len(b) >= 1 and all(sv >= 1 for sv in b) for b in br):
        return None
    even_bs = [list(b) for b in br if len(b) % 2 == 0]
    odd_bs = [list(b) for b in br if len(b) % 2 == 1]
    if len(even_bs) < 4 or len(even_bs) % 4 != 0 or not odd_bs:
        return None
    return ("q3", even_bs, odd_bs, r)


def _build_q3(even_bs: list[list[int]], odd_bs: list[list[int]], center_leaves: int) -> tuple[Graph, int]:
    if len(even_bs) == 4:
        return s62._build_conj62([list(b) for b in even_bs], [list(b) for b in odd_bs], center_leaves)

    _, _, _, _, c62_map = s62._load_certificates()
    nice4 = _nice_c62_map()

    by_type: dict[str, list[tuple]] = {nm: [] for nm in s62.TYPE_ORDER}
    for idx_e, st in enumerate(even_bs):
        tname, a_oo, b_ee = s62.classify_even_parent(st)
        by_type[tname].append((tname, a_oo, b_ee, idx_e, list(st)))

    l1_branches_stars: list[list[int]] = []
    stage1_steps: list[tuple[int, int]] = []
    stage2_atoms: list[str] = []

    t_blocks = len(even_bs) // 4
    type_list = sorted(s62.TYPE_ORDER.keys(), key=lambda nm: s62.TYPE_ORDER[nm])

    # Peel (t - 1) strictly nice FIRST 4-blocks (pigeonhole guarantees >= 1 whenever rem >= 6)
    for _ in range(t_blocks - 1):
        chosen_prof = None
        for i0 in range(8):
            t0 = type_list[i0]
            if not by_type[t0]:
                continue
            for i1 in range(i0, 8):
                t1 = type_list[i1]
                if len(by_type[t1]) < 1 + (1 if i1 == i0 else 0):
                    continue
                for i2 in range(i1, 8):
                    t2 = type_list[i2]
                    if len(by_type[t2]) < 1 + (1 if i2 == i0 else 0) + (1 if i2 == i1 else 0):
                        continue
                    for i3 in range(i2, 8):
                        t3 = type_list[i3]
                        need3 = 1 + (1 if i3 == i0 else 0) + (1 if i3 == i1 else 0) + (1 if i3 == i2 else 0)
                        if len(by_type[t3]) < need3:
                            continue
                        prof = (t0, t1, t2, t3)
                        if prof in nice4:
                            chosen_prof = prof
                            break
                    if chosen_prof is not None:
                        break
                if chosen_prof is not None:
                    break
            if chosen_prof is not None:
                break
        if chosen_prof is None:
            raise ValueError("Q3 invariant violated: no strictly nice 4-block found")
        cert = nice4[chosen_prof]
        ev_four = [by_type[nm].pop(0) for nm in cert[1]]
        ev_arr, loc_steps, reg_atoms = _expand_c62_four_block(ev_four, cert, 0)
        base_slot = len(l1_branches_stars)
        l1_branches_stars.extend(ev_arr)
        for u_loc, dep in loc_steps:
            stage1_steps.append((base_slot + u_loc - 1, dep))
        stage2_atoms.extend(reg_atoms)

    # Close final 4 even branches + all 2u + 1 odd branches via complete-tree Superdock 6.2
    rem_four = [item for nm in type_list for item in by_type[nm]]
    prof_last = tuple(sorted((x[0] for x in rem_four), key=lambda nm: s62.TYPE_ORDER[nm]))
    odd_indexed = [(i, list(st)) for i, st in enumerate(odd_bs)]
    ord_odd, odd_nice_facs, rem_r = s62.reduce_odd_branches_lemma21(odd_indexed)
    cert_last = c62_map[prof_last][rem_r]

    pool_last: dict[str, list[tuple]] = {}
    for item in rem_four:
        pool_last.setdefault(item[0], []).append(item)

    if cert_last[0] == "SPECIAL_330_EVEN_E":
        p1 = pool_last["P_40"].pop(0)
        p2 = pool_last["P_04"].pop(0)
        p3 = pool_last["P_02"].pop(0)
        p4 = pool_last["P_40"].pop(0)
        a1, b2, b3, a4 = p1[1], p2[2], p3[2], p4[1]
        pre_b, pre_f, post_b, post_nice, post_tail = s62._reduce_odd_branches_330_even_E(odd_indexed)
        for _, st_arr in pre_b:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_arr)
            stage1_steps.append((slot_id, len(st_arr)))
        base_ev = len(l1_branches_stars)
        for item in (p1, p2, p3, p4):
            l1_branches_stars.append(list(item[4]))
        g_walk_330 = (1, 2, 1, 2, 1, 4, 3, 4)
        g_deps_330 = (1 + 2 * a1, 2 + 4 * b2, 2, 2, 1, 1 + 2 * a4, 2 + 4 * b3, 3)
        for u_loc, dep in zip(g_walk_330, g_deps_330):
            stage1_steps.append((base_ev + u_loc - 1, dep))
        for _, st_arr in post_b:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_arr)
            stage1_steps.append((slot_id, len(st_arr)))
        even_prefix_atoms = (
            ["o"] * (1 + 2 * a1)
            + ["eeee"] * b2
            + ["eeooee"]
            + ["o"] * (2 + 2 * a4)
            + ["eeee"] * b3
        )
        stage2_atoms.extend(pre_f + even_prefix_atoms + post_nice + ([post_tail] if post_tail else []))
        return s62._execute_adj_labeling(l1_branches_stars, stage1_steps, stage2_atoms, center_leaves)

    mode = cert_last[0]
    ev_last = [pool_last[nm].pop(0) for nm in cert_last[1]]
    shift_r = 0 if mode == "FIRST" else rem_r
    ev_arr, loc_steps, reg_atoms = _expand_c62_four_block(ev_last, cert_last, shift_r)
    if mode == "FIRST":
        base_ev = len(l1_branches_stars)
        l1_branches_stars.extend(ev_arr)
        for u_loc, dep in loc_steps:
            stage1_steps.append((base_ev + u_loc - 1, dep))
        for _, st_odd in ord_odd:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_odd)
            stage1_steps.append((slot_id, len(st_odd)))
        stage2_atoms.extend(reg_atoms + odd_nice_facs + (["e" * rem_r] if rem_r else []))
    else:
        for _, st_odd in ord_odd:
            slot_id = len(l1_branches_stars)
            l1_branches_stars.append(st_odd)
            stage1_steps.append((slot_id, len(st_odd)))
        base_ev = len(l1_branches_stars)
        l1_branches_stars.extend(ev_arr)
        for u_loc, dep in loc_steps:
            stage1_steps.append((base_ev + u_loc - 1, dep))
        stage2_atoms.extend(odd_nice_facs + reg_atoms)
    return s62._execute_adj_labeling(l1_branches_stars, stage1_steps, stage2_atoms, center_leaves)


# =============================================================================
# 2. Theorem B: Closed-Form D = 4, m = (2, 2, 2, 3) 1-Step L2-Bridge Families
# =============================================================================
def _select_b(br: list[Branch], r: int):
    if r < 0 or len(br) != 4 or any(sv < 1 for b in br for sv in b):
        return None
    if sorted(len(b) for b in br) != [2, 2, 2, 3]:
        return None
    o_idx = [i for i, b in enumerate(br) if len(b) == 3][0]
    e_idxs = [i for i, b in enumerate(br) if len(b) == 2]
    ob = sorted(br[o_idx])
    o_ev = [x for x in ob if x % 2 == 0]
    o_od = [x for x in ob if x % 2 == 1]

    # Subfamily B1: e1=(1, b1), e2=(a2, b2), o3=(b3, b4, s9>=2), e4=(a4, a5)
    if len(o_ev) >= 2:
        b3, b4 = o_ev[0], o_ev[1]
        s9 = o_ev[2] if len(o_ev) == 3 else o_od[0]
        if s9 >= 2:
            for i1, i2, i4 in _perms3(e_idxs):
                e1 = sorted(br[i1])
                e2 = sorted(br[i2])
                e4 = sorted(br[i4])
                if 1 not in e1:
                    continue
                b1 = e1[1] if e1[0] == 1 else e1[0]
                if b1 % 2 != 0 or e2[0] % 2 == e2[1] % 2:
                    continue
                a2, b2 = (e2[0], e2[1]) if e2[0] % 2 == 1 else (e2[1], e2[0])
                if e4[0] % 2 != 1 or e4[1] % 2 != 1:
                    continue
                a4, a5 = e4[0], e4[1]
                return ("b1", (b1, a2, b2, b3, b4, s9, a4, a5), r)

    # Subfamily B2: e1=(b1, s9>=1), o2=(1, a2, a3), e3=(a4, b2), e4=(b3, b4)
    if len(o_od) == 3 and 1 in o_od:
        rem_o = list(o_od)
        rem_o.remove(1)
        a2, a3 = rem_o[0], rem_o[1]
        for i1, i3, i4 in _perms3(e_idxs):
            e1 = sorted(br[i1])
            e3 = sorted(br[i3])
            e4 = sorted(br[i4])
            e1_ev = [x for x in e1 if x % 2 == 0]
            if not e1_ev or e3[0] % 2 == e3[1] % 2:
                continue
            b1 = e1_ev[0]
            e1_rem = list(e1)
            e1_rem.remove(b1)
            s9 = e1_rem[0]
            a4, b2 = (e3[0], e3[1]) if e3[0] % 2 == 1 else (e3[1], e3[0])
            if e4[0] % 2 != 0 or e4[1] % 2 != 0:
                continue
            b3, b4 = e4[0], e4[1]
            return ("b2", (b1, s9, a2, a3, a4, b2, b3, b4), r)
    return None


def _build_b1(params: tuple[int, ...], r: int) -> tuple[Graph, int]:
    b1, a2, b2, b3, b4, s9, a4, a5 = params
    n = 14 + b1 + a2 + b2 + b3 + b4 + s9 + a4 + a5
    tb = base.TransferBag(n)
    tb.step(n - 1, 4)
    tb.step(1, 1)
    tb.step(n, 1)
    tb.step(1, 2)
    tb.step(n - 1, 1)
    tb.step(2, 1)
    tb.step(n - 2, 1)
    tb.step(3, 3)
    tb.step(n - 3, a2)
    tb.step(4, a5)
    tb.step(n - 4, a4)
    tb.step(5, 1)
    tb.step(n - 4, b1)
    tb.step(6, b2 - 1)
    tb.step(n - 6, b3)
    tb.step(7, 1)
    tb.step(n - 6, b4)
    return base._apply_free_leaf_peeling(tb.adj, r)


def _build_b2(params: tuple[int, ...], r: int) -> tuple[Graph, int]:
    b1, s9, a2, a3, a4, b2, b3, b4 = params
    n = 14 + b1 + s9 + a2 + a3 + a4 + b2 + b3 + b4
    tb = base.TransferBag(n)
    tb.step(n - 1, 4)
    tb.step(1, 1)
    tb.step(n, 1)
    tb.step(1, 2)
    tb.step(n - 2, 2)
    tb.step(3, 2)
    tb.step(n - 1, 1)
    tb.step(2, 1)
    tb.step(n - 3, b1)
    tb.step(4, b4)
    tb.step(n - 5, b3)
    tb.step(5, a3)
    tb.step(n - 4, a4)
    tb.step(6, a2)
    tb.step(n - 6, b2)
    return base._apply_free_leaf_peeling(tb.adj, r)


# =============================================================================
# 3. Public Entry Points
# =============================================================================
def select(bs: Iterable[Iterable[int]], r: int):
    """Return a canonical plan tuple for Theorem Q3 or B1/B2, or `None` outside scope."""
    canon = _canon_branches(bs)
    r_int = int(r)
    plan = _select_q3(canon, r_int)
    if plan is not None:
        return plan
    return _select_b(canon, r_int)


def build(plan) -> tuple[Graph, int]:
    """Execute a plan returned by `select` into `(labeled_adj, center_label)` (`center_label == 0`)."""
    tag = plan[0]
    if tag == "q3":
        _, even_bs, odd_bs, r = plan
        return _build_q3(even_bs, odd_bs, r)
    if tag == "b1":
        _, params, r = plan
        return _build_b1(params, r)
    if tag == "b2":
        _, params, r = plan
        return _build_b2(params, r)
    raise ValueError(f"Unknown superdock62_ext plan tag: {tag!r}")


def solve_q3_edges(edges: Iterable[Edge]) -> dict[Hashable, int] | None:
    """Pure closed-form Theorem Q3 constructor returning a 0-centered labeling dict, or `None`."""
    orig, canon = _parse(list(edges))
    plan = _select_q3(canon, len(orig[-1]))
    if plan is None:
        return None
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def solve_d4_2223_edges(edges: Iterable[Edge]) -> dict[Hashable, int] | None:
    """Pure closed-form Theorem B1/B2 constructor returning a 0-centered labeling dict, or `None`."""
    orig, canon = _parse(list(edges))
    plan = _select_b(canon, len(orig[-1]))
    if plan is None:
        return None
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def construct_graceful_labeling(edges: Iterable[Edge]) -> dict[Hashable, int]:
    """Construct a 0-centered graceful labeling for Theorem Q3 or B1/B2, raising `ValueError` outside scope."""
    orig, canon = _parse(list(edges))
    r = len(orig[-1])
    plan = select(canon, r)
    if plan is None:
        raise ValueError(f"Outside Superdock62Ext (Q3 / B1 / B2) scope: {canon!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))
