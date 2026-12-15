"""Theorem P. Zero-skip Stage-2 automaton, closed Layer-1 excursion, and Center-As-Tape-Owner labeling.

Consolidates:
1. Pre-certified irreducible zero-skip Stage-2 tiles (`certificates/skip_tiles.txt.z`, independently
   verified from first principles by `audit/check_skip_tiles.py`) and the infinite pure-odd zero-skip
   bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)`.
2. Four-quadrant Stage-1 transfer closure (`odd_K`, `odd_K_mid`, `odd_K_last`, `even_K`, `even_K_1odd`,
   `even_K_n_odd`, `even_K_rskip1`, `even_K_rskip1_odd_ev2`, `even_M_K4`, `even_M_odd_K`, `even_M_even_K`)
   and MX-sandwiched three-tier hub scheduling.
3. Closed bipartite Layer-1 excursion (`c = 0` plus Stage-1 hubs and outer shallow hubs).
4. Center-As-Tape-Owner prefix construction where `c = 0` retains `k_tape` outer Stage-2 slots directly.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import zlib

if __package__:
    from . import construct_labeling as base
    from . import alpha_rows
else:
    import construct_labeling as base
    import alpha_rows

TABLE = Path(__file__).resolve().parents[1] / "certificates" / "skip_tiles.txt.z"


def _ext():
    if __package__:
        from . import extended_labeling
    else:
        import extended_labeling
    return extended_labeling


@lru_cache(maxsize=1)
def _tiles():
    by_kc_full = {}
    by_kc_fast = {}
    by_kc_v5 = {}
    by_kt = {}
    text = zlib.decompress(TABLE.read_bytes()).decode("ascii")
    for line in text.splitlines():
        parts = line.split()
        if parts[0] == "C":
            k = int(parts[1])
            sp = tuple((False, 0) if tok == "-" else (True, int(tok)) for tok in parts[2].split(","))
            wk = tuple(int(u) for u in parts[3].split(","))
            by_kc_full.setdefault(k, []).append((sp, wk))
            if k <= 7:
                by_kc_v5.setdefault(k, []).append((sp, wk))
            if k <= 7 or all(c % 2 == 1 for vis, c in sp if vis):
                by_kc_fast.setdefault(k, []).append((sp, wk))
        else:
            k, lu = int(parts[1]), int(parts[2])
            sp = tuple((False, 0) if tok == "-" else (True, int(tok)) for tok in parts[3].split(","))
            wk = tuple(int(u) for u in parts[4].split(","))
            by_kt.setdefault(k, []).append((lu, sp, wk))
    return by_kc_v5, by_kc_fast, by_kc_full, by_kt


def _h_len(t):
    return len(t[1]) + t[2]


def _r_len(x):
    return len(x[0]) + x[1]


def _consume_slot_pool(pool, st, total_used_before, vis_x, c_x, is_terminal_last=False):
    zc, od, ev = pool
    o_lo, o_hi, e_lo, e_hi = st
    z_used = total_used_before - (o_lo + o_hi + e_lo + e_hi)
    z_rem = zc - z_used
    o_rem = len(od) - o_lo - o_hi
    e_rem = len(ev) - e_lo - e_hi

    if is_terminal_last:
        out = []
        if o_rem > 0:
            if od[o_lo] > c_x:
                out.append(((o_lo + 1, o_hi, e_lo, e_hi), od[o_lo]))
            elif od[len(od) - 1 - o_hi] > c_x:
                out.append(((o_lo, o_hi + 1, e_lo, e_hi), od[len(od) - 1 - o_hi]))
        if e_rem > 0:
            if ev[e_lo] > c_x:
                out.append(((o_lo, o_hi, e_lo + 1, e_hi), ev[e_lo]))
            elif ev[len(ev) - 1 - e_hi] > c_x:
                out.append(((o_lo, o_hi, e_lo, e_hi + 1), ev[len(ev) - 1 - e_hi]))
        return out

    if not vis_x:
        return [(st, 0)] if z_rem > 0 else []

    if c_x % 2 == 1:
        if o_rem <= 0:
            return []
        if c_x == 1:
            return [((o_lo + 1, o_hi, e_lo, e_hi), od[o_lo])]
        val = od[len(od) - 1 - o_hi]
        return [((o_lo, o_hi + 1, e_lo, e_hi), val)] if val >= c_x else []

    out = []
    if e_rem > 0:
        if c_x <= 2:
            out.append(((o_lo, o_hi, e_lo + 1, e_hi), ev[e_lo]))
        else:
            val = ev[len(ev) - 1 - e_hi]
            if val >= c_x:
                out.append(((o_lo, o_hi, e_lo, e_hi + 1), val))
    if c_x == 0 and z_rem > 0:
        out.append((st, 0))
    return out


def _dp_apply_block(owners, hub_pools, active_at, i, k, state_dict, used_counts, spec,
                    last_u=None, allow_zero_first=False, c0_extra=0):
    beam = [(dict(state_dict), dict(used_counts), [])]
    for x in range(k):
        u = owners[i + x]
        if u not in beam[0][0]:
            for b_st, _, _ in beam:
                b_st[u] = (0, 0, 0, 0)
        vis_x, c_x = spec[x]
        if i == 0 and x == 0 and vis_x and c0_extra:
            c_x = c_x + c0_extra
        is_last = (last_u is not None and x == last_u)
        nxt_beam = []
        for b_st, b_uc, q_so_far in beam:
            uc_u = b_uc.get(u, 0)
            opts = _consume_slot_pool(hub_pools[u], b_st[u], uc_u, vis_x, c_x, is_last)
            for nst, qval in opts:
                if not allow_zero_first and i == 0 and x == 0 and qval == 0:
                    continue
                nb_st = dict(b_st)
                nb_st[u] = nst
                nb_uc = dict(b_uc)
                nb_uc[u] = uc_u + 1
                nxt_beam.append((nb_st, nb_uc, q_so_far + [qval]))
                if len(nxt_beam) >= 8:
                    break
            if len(nxt_beam) >= 8:
                break
        if not nxt_beam:
            return []
        beam = nxt_beam
    act_set = set(active_at[i + k])
    valid_out = []
    for b_st, _, q_blk in beam:
        ok = True
        clean_st = {}
        for u, st in b_st.items():
            if u in act_set:
                clean_st[u] = st
            else:
                _, od, ev = hub_pools[u]
                if st[0] + st[1] != len(od) or st[2] + st[3] != len(ev):
                    ok = False
                    break
        if ok:
            key = tuple((u, clean_st[u]) for u in active_at[i + k])
            valid_out.append((key, tuple(q_blk)))
    return valid_out


def _dp_can_finish_zeros(owners, hub_pools, M, i, state_dict, used_counts):
    st_copy = dict(state_dict)
    uc_copy = dict(used_counts)
    q_tail = []
    for pos in range(i, M):
        u = owners[pos]
        if u not in st_copy:
            st_copy[u] = (0, 0, 0, 0)
        zc, _, _ = hub_pools[u]
        o_lo, o_hi, e_lo, e_hi = st_copy[u]
        uc_u = uc_copy.get(u, 0)
        z_used = uc_u - (o_lo + o_hi + e_lo + e_hi)
        if zc - z_used <= 0:
            return None
        uc_copy[u] = uc_u + 1
        q_tail.append(0)
    for u, st in st_copy.items():
        _, od, ev = hub_pools[u]
        if st[0] + st[1] != len(od) or st[2] + st[3] != len(ev):
            return None
    return tuple(q_tail)


def _dp_try_even_bounce(owners, hub_pools, total_cnt, M, i, state_dict, used_counts, c0_extra=0):
    total_stars_rem = 0
    for u, (_, od, ev) in hub_pools.items():
        if used_counts[u] == total_cnt[u]:
            continue
        if u in state_dict:
            st = state_dict[u]
            if len(od) - st[0] - st[1] > 0:
                return None
            total_stars_rem += len(ev) - st[2] - st[3]
        else:
            if len(od) > 0:
                return None
            total_stars_rem += len(ev)
    if total_stars_rem <= 0 or i + total_stars_rem > M:
        return None
    t = total_stars_rem
    st_c = dict(state_dict)
    uc_c = dict(used_counts)
    q_ev = []
    for pos in range(i, i + t):
        u = owners[pos]
        if u not in st_c:
            st_c[u] = (0, 0, 0, 0)
        _, _, ev = hub_pools[u]
        o_lo, o_hi, e_lo, e_hi = st_c[u]
        if len(ev) - e_lo - e_hi <= 0:
            return None
        if pos == 0 and c0_extra:
            val0 = ev[len(ev) - 1 - e_hi]
            if val0 < 2 + c0_extra:
                return None
            q_ev.append(val0)
            st_c[u] = (o_lo, o_hi, e_lo, e_hi + 1)
        else:
            q_ev.append(ev[e_lo])
            st_c[u] = (o_lo, o_hi, e_lo + 1, e_hi)
        uc_c[u] = uc_c.get(u, 0) + 1
    q_z = _dp_can_finish_zeros(owners, hub_pools, M, i + t, st_c, uc_c)
    if q_z is None:
        return None
    bounce = tuple(range(i, i + t)) + tuple(range(i + t - 2, i - 1, -1))
    return q_ev + list(q_z), bounce


def _dp_reconstruct(dp, end_i, end_key, extra_q, extra_w):
    q_parts = [list(extra_q)]
    w_parts = [list(extra_w)]
    ci, ck = end_i, end_key
    while ci > 0:
        pi, pk, qb, wb = dp[ci][ck]
        q_parts.append(list(qb))
        w_parts.append(list(wb))
        ci, ck = pi, pk
    return [x for p in reversed(q_parts) for x in p], tuple(x for p in reversed(w_parts) for x in p)


def solve_owner_dp(owners, hub_pools, max_states=56, init_state=None, init_used=None, c0_extra=0, by_kc=None):
    M = len(owners)
    if M == 0:
        return None
    _, by_kc_fast, _, by_kt = _tiles()
    if by_kc is None:
        by_kc = by_kc_fast
    base_init_uc = Counter(init_used) if init_used else Counter()
    total_cnt = Counter(owners) + base_init_uc
    prefix_seen = [base_init_uc.copy()]
    c_acc = base_init_uc.copy()
    for u in owners:
        c_acc = c_acc.copy()
        c_acc[u] += 1
        prefix_seen.append(c_acc)

    active_at = []
    for i in range(M + 1):
        ps = prefix_seen[i]
        active_at.append(tuple(sorted(u for u, tot in total_cnt.items() if 0 < ps[u] < tot)))

    dp = [{} for _ in range(M + 1)]
    if init_state:
        clean0 = {}
        act0 = set(active_at[0])
        for u, st in init_state.items():
            if u in act0:
                clean0[u] = st
            else:
                _, od, ev = hub_pools[u]
                if st[0] + st[1] != len(od) or st[2] + st[3] != len(ev):
                    return None
        start_key = tuple((u, clean0[u]) for u in active_at[0])
    else:
        start_key = ()
    dp[0][start_key] = None
    allow_z0 = bool(init_state)

    if init_state:
        qz0 = _dp_can_finish_zeros(owners, hub_pools, M, 0, dict(start_key), prefix_seen[0])
        if qz0 is not None:
            return list(qz0), ()

    for i in range(M):
        if not dp[i]:
            continue
        base_uc = prefix_seen[i]
        states_items = list(dp[i].keys())[:max_states]
        for skey in states_items:
            sdict = dict(skey)
            eb = _dp_try_even_bounce(owners, hub_pools, total_cnt, M, i, sdict, base_uc, c0_extra)
            if eb is not None:
                return _dp_reconstruct(dp, i, skey, eb[0], eb[1])

            rem_pos_stars = 0
            for u, (_, od, ev) in hub_pools.items():
                if base_uc[u] == total_cnt[u]:
                    continue
                if u in sdict:
                    st = sdict[u]
                    rem_pos_stars += (len(od) - st[0] - st[1]) + (len(ev) - st[2] - st[3])
                else:
                    rem_pos_stars += len(od) + len(ev)
            if 1 <= rem_pos_stars <= 7:
                for k in range(1, min(7, M - i) + 1):
                    for last_u, spec, w in by_kt[k]:
                        outs = _dp_apply_block(owners, hub_pools, active_at, i, k, sdict, base_uc,
                                               spec, last_u=last_u, allow_zero_first=allow_z0, c0_extra=c0_extra)
                        for nkey, q_blk in outs:
                            qz = _dp_can_finish_zeros(owners, hub_pools, M, i + k, dict(nkey), prefix_seen[i + k])
                            if qz is not None:
                                return _dp_reconstruct(dp, i, skey, list(q_blk) + list(qz), tuple(i + u for u in w))
                if rem_pos_stars == 2:
                    for m in range(1, (M - i - 2) // 2 + 1):
                        k = 2 * m + 2
                        spec_j = [(True, m + 1)] + [(False, 0)] * (2 * m) + [(True, 0)]
                        outs = _dp_apply_block(owners, hub_pools, active_at, i, k, sdict, base_uc,
                                               spec_j, last_u=k - 1, allow_zero_first=allow_z0, c0_extra=c0_extra)
                        for nkey, q_blk in outs:
                            qz = _dp_can_finish_zeros(owners, hub_pools, M, i + k, dict(nkey), prefix_seen[i + k])
                            if qz is not None:
                                return _dp_reconstruct(dp, i, skey, list(q_blk) + list(qz), (i, i + k - 1))

            for k in (1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 20):
                if i + k > M or k not in by_kc:
                    continue
                if len(dp[i + k]) >= max_states:
                    continue
                for spec, w in by_kc[k]:
                    outs = _dp_apply_block(owners, hub_pools, active_at, i, k, sdict, base_uc,
                                           spec, last_u=None, allow_zero_first=allow_z0, c0_extra=c0_extra)
                    for nkey, q_blk in outs:
                        if nkey not in dp[i + k]:
                            dp[i + k][nkey] = (i, skey, q_blk, tuple(i + u for u in w))
                            if len(dp[i + k]) >= max_states:
                                break
                    if len(dp[i + k]) >= max_states:
                        break
            for m in range(3, min(10, (M - i - 2) // 2 + 1)):
                k = 2 * m + 2
                if len(dp[i + k]) >= max_states:
                    continue
                spec_j = [(True, m + 1)] + [(False, 0)] * (2 * m) + [(True, m + 1)]
                outs = _dp_apply_block(owners, hub_pools, active_at, i, k, sdict, base_uc,
                                       spec_j, last_u=None, allow_zero_first=allow_z0, c0_extra=c0_extra)
                for nkey, q_blk in outs:
                    if nkey not in dp[i + k]:
                        dp[i + k][nkey] = (i, skey, q_blk, (i, i + k - 1))
    return None


def _try_prefix_assign(verts, specs, ow_of, hub_pools):
    st = {}
    uc = Counter()
    qs = []
    for idx, (w, (vis_x, c_x)) in enumerate(zip(verts, specs)):
        u = ow_of[w]
        if u not in st:
            st[u] = (0, 0, 0, 0)
        opts = _consume_slot_pool(hub_pools[u], st[u], uc[u], vis_x, c_x, False)
        if idx == 0:
            opts = [(nst, qv) for nst, qv in opts if qv > 0]
        elif c_x == 0 and len(opts) > 1:
            opts.sort(key=lambda x: x[1])
        if not opts:
            return None, None, None
        st[u] = opts[0][0]
        uc[u] += 1
        qs.append(opts[0][1])
    return st, uc, qs


def _fast_excursion_v7(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_exact):
    W0 = tb.cur
    r0 = tb.L + tb.R - W0
    req = {u: hmap[u][3] for u in list(lo_hubs) + list(hi_hubs) if hmap[u][3] > 0}
    sh_list = list(sh_pairs)
    if not req and not sh_list and r_exact == 0:
        return 0
    if r0 not in req:
        return None

    lo_pos = [u for u in lo_hubs if u in req]
    hi_pos = [u for u in hi_hubs if u in req]
    if r0 in lo_pos:
        if lo_pos[0] != r0:
            return None
        s_r0 = 1
    elif r0 in hi_pos:
        if hi_pos[0] != r0:
            return None
        s_r0 = 0
    else:
        return None

    li, hi = 0, 0
    ladder = []
    cur_side = s_r0
    while True:
        if cur_side == 1 and li < len(lo_pos):
            ladder.append(lo_pos[li])
            li += 1
            cur_side = 0
        elif cur_side == 0 and hi < len(hi_pos):
            ladder.append(hi_pos[hi])
            hi += 1
            cur_side = 1
        else:
            break
    extra_hi = hi_pos[hi:]
    extra_lo = lo_pos[li:]
    t = len(ladder)

    odd_rungs = [i for i in range(t) if req[ladder[i]] % 2 == 1]
    mark_4cyc = set()
    rem_odd_set = set(odd_rungs)
    idx_scan = 0
    while idx_scan + 3 < t:
        if (all((idx_scan + d) in rem_odd_set for d in range(4))
                and abs(ladder[idx_scan] - ladder[idx_scan + 2]) % 2 == 1
                and abs(ladder[idx_scan + 1] - ladder[idx_scan + 3]) % 2 == 1):
            mark_4cyc.add(idx_scan + 3)
            for d in range(4):
                rem_odd_set.remove(idx_scan + d)
            idx_scan += 4
        else:
            idx_scan += 1

    pair_d2_at = {}
    for side_mod in (0, 1):
        s_odds = sorted(i for i in rem_odd_set if i % 2 == side_mod)
        ev_bins = [[x for x in s_odds if ladder[x] % 2 == b] for b in (0, 1)]
        for b_list in ev_bins:
            while len(b_list) >= 2:
                i1 = b_list.pop(0)
                i2 = b_list.pop(0)
                opp = [j for j in range(1 - side_mod, t, 2)]
                chosen_v = None
                for jj in range(len(opp) - 1):
                    v1_c, v2_c = ladder[opp[jj]], ladder[opp[jj + 1]]
                    if abs(v1_c - v2_c) % 2 == 1 and req[v1_c] >= 4 and req[v2_c] >= 4:
                        chosen_v = (v1_c, v2_c)
                        break
                if chosen_v is None and (ladder[i1] in hi_pos) and lo_pos and lo_pos[-1] % 2 == 1 and r_exact >= 4 and req[lo_pos[-1]] >= 4:
                    chosen_v = (0, lo_pos[-1])
                if chosen_v is not None:
                    rem_odd_set.remove(i1)
                    rem_odd_set.remove(i2)
                    pair_d2_at.setdefault(chosen_v[0], []).append((ladder[i1], chosen_v[1], ladder[i2]))

    if rem_odd_set or any(req[u] % 2 == 1 for u in extra_hi + extra_lo):
        return None

    walk = [W0]
    d2_done = set()
    for i in range(t):
        u = ladder[i]
        walk.append(u)
        if i in mark_4cyc:
            walk.extend([ladder[i - 1], ladder[i - 2], ladder[i - 3], u])
        if u in pair_d2_at and u not in d2_done:
            d2_done.add(u)
            for ua, v2, ub in pair_d2_at[u]:
                walk.extend([ua, v2, ub, u])

    low_tip = lo_pos[-1] if lo_pos else 0
    high_tip = hi_pos[min(hi, len(hi_pos)) - 1] if hi_pos else None

    if extra_lo:
        if high_tip is None:
            return None
        cur_l = walk[-1]
        for el in extra_lo:
            walk.extend([high_tip, el, high_tip, cur_l])

    if extra_hi:
        if low_tip == 0 and r_exact < 2:
            return None
        piv = 0 if (r_exact >= 4 and (not lo_pos or req[low_tip] < 4)) else low_tip
        if walk[-1] in hi_pos:
            cur_h = walk[-1]
            for eh in extra_hi:
                walk.extend([piv, eh, piv, cur_h])
        else:
            cur_l = walk[-1]
            for eh in extra_hi:
                walk.extend([eh, cur_l])

    if 0 in pair_d2_at and 0 not in d2_done:
        d2_done.add(0)
        if high_tip is None:
            return None
        if walk[-1] not in hi_pos:
            walk.append(high_tip)
        cur_h = walk[-1]
        walk.append(0)
        for ua, v2, ub in pair_d2_at[0]:
            walk.extend([ua, v2, ub, 0])
        walk.append(cur_h)

    if sh_list:
        odd_sh = [(y, q) for y, q in sh_list if q % 2 == 1]
        even_sh = [(y, q) for y, q in sh_list if q % 2 == 0]
        if len(odd_sh) % 2 != 0:
            return None
        ph_cands = []
        for u in lo_pos:
            if u % 2 == 1 and r_exact > 0:
                ph_cands.append((0, u))
                ph_cands.append((u, 0))
        for j in range(len(lo_pos) - 1):
            if abs(lo_pos[j] - lo_pos[j + 1]) % 2 == 1:
                ph_cands.append((lo_pos[j], lo_pos[j + 1]))
                ph_cands.append((lo_pos[j + 1], lo_pos[j]))

        best_ph = None
        best_m = -10**9
        for pv, hp in ph_cands:
            q_pv = r_exact if pv == 0 else req.get(pv, 0)
            q_hp = r_exact if hp == 0 else req.get(hp, 0)
            step_d = abs(pv - hp)
            if odd_sh and any(q < step_d for _, q in odd_sh):
                continue
            if odd_sh and q_hp < (len(odd_sh) // 2) + (2 if hp != 0 else 0):
                continue
            if q_pv + q_hp - 4 * step_d > best_m:
                best_m = q_pv + q_hp - 4 * step_d
                best_ph = (pv, hp)
        if odd_sh and best_ph is None:
            return None
        if high_tip is None:
            return None
        entry_H = walk[-1] if (walk[-1] in hi_pos) else high_tip
        if walk[-1] != entry_H:
            walk.append(entry_H)

        if odd_sh:
            pv, hp = best_ph
            step_d = abs(pv - hp)
            walk.append(pv)
            for p_i in range(0, len(odd_sh), 2):
                y1, q1 = odd_sh[p_i]
                y2, q2 = odd_sh[p_i + 1]
                walk.extend([y1, hp, y2, pv])
                if q1 > step_d:
                    walk.extend([y1, pv])
                if q2 > step_d:
                    walk.extend([y2, pv])
            walk.append(entry_H)

        if even_sh:
            tmp_used = Counter()
            for a, x, b in zip(walk, walk[1:], walk[2:]):
                tmp_used[x] += abs(a - b)
            rem_cap = {}
            if r_exact - tmp_used[0] >= 2:
                rem_cap[0] = r_exact - tmp_used[0]
            for u in lo_pos:
                sp = req[u] - tmp_used[u] - 4
                if sp >= 2:
                    rem_cap[u] = sp
            piv_order = ([0] if 0 in rem_cap else []) + [u for u in reversed(lo_pos) if u in rem_cap]
            ei = 0
            for pv in piv_order:
                if ei >= len(even_sh):
                    break
                cap = rem_cap[pv]
                ej = ei
                while ej < len(even_sh) and 2 * (even_sh[ej][0] - entry_H) <= cap:
                    ej += 1
                if ej > ei:
                    walk.append(pv)
                    for k_i in range(ei, ej):
                        walk.extend([even_sh[k_i][0], pv])
                    walk.append(entry_H)
                    ei = ej
            if ei < len(even_sh):
                return None

        if walk[-1] != ladder[t - 1]:
            walk.append(ladder[t - 1])

    if r_exact > 0 and 0 not in walk[1:]:
        if walk[-1] in hi_pos:
            walk.extend([0, walk[-1]])
        elif high_tip is not None:
            walk.extend([high_tip, 0, high_tip, walk[-1]])
        else:
            return None

    walk.extend(ladder[:t - 1][::-1])
    walk.append(W0)

    low_set = set(lo_pos) | {0} | ({W0} if W0 < tb.L else set())
    high_set = set(hi_pos) | {y for y, _ in sh_list} | ({W0} if W0 > tb.R else set())
    for u, v in zip(walk, walk[1:]):
        if not ((u in low_set and v in high_set) or (u in high_set and v in low_set)):
            return None

    full_quota = dict(req)
    for y, q in sh_list:
        full_quota[y] = q
    if r_exact > 0:
        full_quota[0] = r_exact

    used = Counter()
    for a, x, b in zip(walk, walk[1:], walk[2:]):
        used[x] += abs(a - b)

    visited_inner = set(walk[1:-1])
    for x in visited_inner:
        q_x = full_quota.get(x, 0)
        if q_x < used[x] or (q_x - used[x]) % 2 != 0:
            return None
    for x, q_x in full_quota.items():
        if q_x > 0 and x not in visited_inner:
            return None

    if tb.L + tb.R - W0 != walk[1]:
        return None
    tb.step(walk[1], 0)
    last_pos = {u: idx for idx, u in enumerate(walk)}
    rem_q = {x: full_quota.get(x, 0) for x in visited_inner}
    for j in range(1, len(walk) - 1):
        u = walk[j]
        min_s = abs(walk[j - 1] - walk[j + 1])
        use = rem_q[u] if j == last_pos[u] else min_s
        if use < min_s or use > rem_q[u] or (use - min_s) % 2 != 0:
            return None
        rem_q[u] -= use
        tb.step(walk[j + 1], use)
    if any(v != 0 for v in rem_q.values()) or tb.cur != W0:
        return None
    return r_exact


def _orig_excursion_v6(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_exact):
    W0 = tb.cur
    r0 = tb.L + tb.R - W0
    if r0 in lo_hubs:
        s_r0 = 1
    elif r0 in hi_hubs:
        s_r0 = 0
    else:
        return None

    li, hi = 0, 0
    ladder = []
    cur_side = s_r0
    while True:
        if cur_side == 1 and li < len(lo_hubs):
            ladder.append(lo_hubs[li])
            li += 1
            cur_side = 0
        elif cur_side == 0 and hi < len(hi_hubs):
            ladder.append(hi_hubs[hi])
            hi += 1
            cur_side = 1
        else:
            break
    if not ladder or ladder[0] != r0:
        return None
    extra_hi = hi_hubs[hi:]

    req = {u: hmap[u][3] for u in list(lo_hubs) + list(hi_hubs) if hmap[u][3] > 0}
    sh_list = list(sh_pairs)
    if not req and not sh_list and r_exact == 0:
        return 0

    need_extra_hi = [u for u in extra_hi if req.get(u, 0) > 0]
    req_in_ladder = [i for i, u in enumerate(ladder) if req.get(u, 0) > 0]
    t = (max(req_in_ladder) + 1) if req_in_ladder else 0
    if need_extra_hi or sh_list or r_exact > 0:
        t = len(ladder)
    if t == 0:
        return None

    odd_rungs = [i for i in range(t) if req.get(ladder[i], 0) % 2 == 1]
    mark_4cyc = set()
    rem_odd_set = set(odd_rungs)
    idx_scan = 0
    while idx_scan + 3 < t:
        if all((idx_scan + d) in rem_odd_set for d in range(4)):
            mark_4cyc.add(idx_scan + 3)
            for d in range(4):
                rem_odd_set.remove(idx_scan + d)
            idx_scan += 4
        else:
            idx_scan += 1

    pair_d2_at = {}
    for side_mod in (0, 1):
        s_odds = sorted(i for i in rem_odd_set if i % 2 == side_mod)
        ev_bins = [[x for x in s_odds if (x // 2) % 2 == b] for b in (0, 1)]
        for b_list in ev_bins:
            while len(b_list) >= 2:
                i1 = b_list.pop(0)
                i2 = b_list.pop(0)
                opp = [j for j in range(1 - side_mod, t, 2)]
                chosen_v = None
                for jj in range(len(opp) - 1):
                    v1_c, v2_c = ladder[opp[jj]], ladder[opp[jj + 1]]
                    if abs(v1_c - v2_c) == 1 and req.get(v1_c, 0) >= 4 and req.get(v2_c, 0) >= 4:
                        chosen_v = (v1_c, v2_c)
                        break
                if chosen_v is None and (ladder[i1] in hi_hubs) and 1 in lo_hubs and r_exact >= 4 and req.get(1, 0) >= 4:
                    chosen_v = (0, 1)
                if chosen_v is not None:
                    rem_odd_set.remove(i1)
                    rem_odd_set.remove(i2)
                    pair_d2_at.setdefault(chosen_v[0], []).append((ladder[i1], chosen_v[1], ladder[i2]))

    if rem_odd_set:
        return None

    walk = [W0]
    d2_done = set()
    for i in range(t):
        u = ladder[i]
        walk.append(u)
        if i in mark_4cyc:
            walk.extend([ladder[i - 1], ladder[i - 2], ladder[i - 3], u])
        if u in pair_d2_at and u not in d2_done:
            d2_done.add(u)
            for ua, v2, ub in pair_d2_at[u]:
                walk.extend([ua, v2, ub, u])

    low_tip = lo_hubs[-1]
    high_tip = ladder[t - 1] if (ladder[t - 1] in hi_hubs) else hi_hubs[min(hi, len(hi_hubs)) - 1]

    if need_extra_hi:
        if walk[-1] not in hi_hubs:
            walk.append(high_tip)
        cur_h = walk[-1]
        for eh in need_extra_hi:
            if req[eh] % 2 != 0:
                return None
            piv = 0 if (low_tip == 1 and r_exact >= 4 and req.get(low_tip, 0) < 4) else low_tip
            walk.extend([piv, eh, piv, cur_h])

    if 0 in pair_d2_at and 0 not in d2_done:
        d2_done.add(0)
        if walk[-1] not in hi_hubs:
            walk.append(high_tip)
        cur_h = walk[-1]
        walk.append(0)
        for ua, v2, ub in pair_d2_at[0]:
            walk.extend([ua, v2, ub, 0])
        walk.append(cur_h)

    if sh_list:
        odd_sh = [(y, q) for y, q in sh_list if q % 2 == 1]
        even_sh = [(y, q) for y, q in sh_list if q % 2 == 0]
        if len(odd_sh) % 2 != 0:
            return None
        ph_cands = []
        if low_tip == 1 and r_exact > 0:
            ph_cands.append((0, 1))
            ph_cands.append((1, 0))
        for j in range(len(lo_hubs) - 1):
            if abs(lo_hubs[j] - lo_hubs[j + 1]) == 1:
                ph_cands.append((lo_hubs[j], lo_hubs[j + 1]))
                ph_cands.append((lo_hubs[j + 1], lo_hubs[j]))

        best_ph = None
        best_m = -10**9
        for pv, hp in ph_cands:
            q_pv = r_exact if pv == 0 else req.get(pv, 0)
            q_hp = r_exact if hp == 0 else req.get(hp, 0)
            if odd_sh and q_hp < len(odd_sh) // 2 + (2 if hp != 0 else 0):
                continue
            if q_pv + q_hp > best_m:
                best_m = q_pv + q_hp
                best_ph = (pv, hp)
        if odd_sh and best_ph is None:
            return None

        entry_H = walk[-1] if (walk[-1] in hi_hubs) else high_tip
        if walk[-1] != entry_H:
            walk.append(entry_H)

        if odd_sh:
            pv, hp = best_ph
            walk.append(pv)
            for p_i in range(0, len(odd_sh), 2):
                y1, q1 = odd_sh[p_i]
                y2, q2 = odd_sh[p_i + 1]
                walk.extend([y1, hp, y2, pv])
                if q1 > 1:
                    walk.extend([y1, pv])
                if q2 > 1:
                    walk.extend([y2, pv])
            walk.append(entry_H)

        if even_sh:
            tmp_used = Counter()
            for a, x, b in zip(walk, walk[1:], walk[2:]):
                tmp_used[x] += abs(a - b)
            rem_cap = {}
            if r_exact - tmp_used[0] >= 2:
                rem_cap[0] = r_exact - tmp_used[0]
            for u in lo_hubs:
                sp = req.get(u, 0) - tmp_used[u] - 2
                if sp >= 2:
                    rem_cap[u] = sp
            piv_order = ([0] if 0 in rem_cap else []) + [u for u in lo_hubs if u in rem_cap]
            ei = 0
            for pv in piv_order:
                if ei >= len(even_sh):
                    break
                cap = rem_cap[pv]
                ej = ei
                while ej < len(even_sh) and 2 * (even_sh[ej][0] - entry_H) <= cap:
                    ej += 1
                if ej > ei:
                    walk.append(pv)
                    for k_i in range(ei, ej):
                        walk.extend([even_sh[k_i][0], pv])
                    walk.append(entry_H)
                    ei = ej
            if ei < len(even_sh):
                return None

        if walk[-1] != ladder[t - 1]:
            walk.append(ladder[t - 1])

    if r_exact > 0 and 0 not in walk[1:]:
        if walk[-1] in hi_hubs:
            walk.extend([0, walk[-1]])
        else:
            walk.extend([high_tip, 0, high_tip, walk[-1]])

    walk.extend(ladder[:t - 1][::-1])
    walk.append(W0)

    low_set = set(lo_hubs) | {0} | ({W0} if W0 < tb.L else set())
    high_set = set(hi_hubs) | {y for y, _ in sh_list} | ({W0} if W0 > tb.R else set())
    for u, v in zip(walk, walk[1:]):
        if not ((u in low_set and v in high_set) or (u in high_set and v in low_set)):
            return None

    full_quota = dict(req)
    for y, q in sh_list:
        full_quota[y] = q
    if r_exact > 0:
        full_quota[0] = r_exact

    used = Counter()
    for a, x, b in zip(walk, walk[1:], walk[2:]):
        used[x] += abs(a - b)

    visited_inner = set(walk[1:-1])
    for x in visited_inner:
        q_x = full_quota.get(x, 0)
        if q_x < used[x] or (q_x - used[x]) % 2 != 0:
            return None
    for x, q_x in full_quota.items():
        if q_x > 0 and x not in visited_inner:
            return None

    if tb.L + tb.R - W0 != walk[1]:
        return None
    tb.step(walk[1], 0)
    last_pos = {u: idx for idx, u in enumerate(walk)}
    rem_q = {x: full_quota.get(x, 0) for x in visited_inner}
    for j in range(1, len(walk) - 1):
        u = walk[j]
        min_s = abs(walk[j - 1] - walk[j + 1])
        use = rem_q[u] if j == last_pos[u] else min_s
        if use < min_s or use > rem_q[u] or (use - min_s) % 2 != 0:
            return None
        rem_q[u] -= use
        tb.step(walk[j + 1], use)
    if any(v != 0 for v in rem_q.values()) or tb.cur != W0:
        return None
    return r_exact


def _combined_excursion(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_exact):
    snap = (tb.cur, tb.L, tb.R)
    res = _fast_excursion_v7(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_exact)
    if res is not None:
        return res
    if (tb.cur, tb.L, tb.R) == snap:
        return _orig_excursion_v6(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_exact)
    return None


def _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_avail,
                                 lo_start, hi_start, s_start_side, even_M=False, by_kc=None):
    M = sum(_h_len(t) for t in tagged)
    if M == 0:
        return None
    ext = _ext()
    top = tb.n - len(sh_sorted)
    sh_pairs = [(top + 1 + idx, q) for idx, q in enumerate(sh_sorted)]
    r_used = _combined_excursion(tb, hmap, lo_hubs, hi_hubs, sh_pairs, r_avail)
    if r_used is None:
        return None

    if not even_M:
        tape = [(lo_start + j // 2) if ((s_start_side if j % 2 == 0 else 1 - s_start_side) == 1) else (hi_start - j // 2) for j in range(M)]
        if not tape or tape[0] != tb.cur:
            return None
        owners = []
        for w in tape:
            ps = [u for u in tb.adj[w] if u in hmap]
            if len(ps) != 1:
                return None
            owners.append(ps[0])
        hub_pools = {}
        for u, (_, stars, pt, _) in hmap.items():
            if sum(1 for ow in owners if ow == u) > 0:
                od = tuple(sorted(x for x in stars if x % 2 == 1))
                ev = tuple(sorted(x for x in stars if x % 2 == 0))
                hub_pools[u] = (pt, od, ev)
        prev_std = (hi_start + 1) if s_start_side == 1 else (lo_start - 1)
        prev_act = tb.L + tb.R - tb.cur
        c0_extra = abs(prev_act - prev_std)
        if c0_extra % 2 != 0:
            return None
        dp_ans = solve_owner_dp(owners, hub_pools, c0_extra=c0_extra, by_kc=by_kc)
        if dp_ans is None:
            return None
        q_list, walk_idx = dp_ans
        if q_list[0] == 0:
            return None
        q_dict = {tape[i]: q_list[i] for i in range(len(tape))}
        ext._deposit_walk(tb, [tape[i] for i in walk_idx], {tape[i]: q_dict[tape[i]] for i in set(walk_idx)})
        return tb.adj, 0

    k = M // 2
    wL0, wR0 = lo_start, hi_start
    if tb.cur != wL0 + 1 or k < 2:
        return None
    W_L = [wL0 + i for i in range(k + 1)]
    W_R = [wR0 - i for i in range(k - 1)]
    all_s2 = W_L + W_R
    ow_of = {}
    for w in all_s2:
        ps = [u for u in tb.adj[w] if u in hmap]
        if len(ps) != 1:
            return None
        ow_of[w] = ps[0]
    hub_pools = {}
    for u, (_, stars, pt, _) in hmap.items():
        if sum(1 for w in all_s2 if ow_of[w] == u) > 0:
            od = tuple(sorted(x for x in stars if x % 2 == 1))
            ev = tuple(sorted(x for x in stars if x % 2 == 0))
            hub_pools[u] = (pt, od, ev)

    tail_E2 = []
    for idx in range(k - 1):
        tail_E2.append(wL0 + 2 + idx)
        if idx + 1 < k - 1:
            tail_E2.append(wR0 - 1 - idx)
    st_E2, uc_E2, q_E2 = _try_prefix_assign([wL0 + 1, wR0, wL0], [(True, 1), (True, 3), (True, 0)], ow_of, hub_pools)
    if st_E2 is not None and tail_E2:
        dp_ans = solve_owner_dp([ow_of[w] for w in tail_E2], hub_pools, init_state=st_E2, init_used=uc_E2, by_kc=by_kc)
        if dp_ans is not None:
            q_tail, w_idx = dp_ans
            if not w_idx or q_tail[w_idx[0]] > 0:
                q_dict = {wL0 + 1: q_E2[0], wR0: q_E2[1], wL0: q_E2[2]}
                for idx, w in enumerate(tail_E2):
                    q_dict[w] = q_tail[idx]
                full_walk = [wL0 + 1, wR0, wL0, wR0] + [tail_E2[i] for i in w_idx]
                ext._deposit_walk(tb, full_walk, {w: q_dict[w] for w in set(full_walk)})
                return tb.adj, 0

    if k >= 3:
        tail_E1 = []
        for idx in range(k - 2):
            tail_E1.append(wL0 + 3 + idx)
            tail_E1.append(wR0 - 1 - idx)
        st_E1, uc_E1, q_E1 = _try_prefix_assign([wL0 + 1, wR0, wL0, wL0 + 2],
                                                [(True, 1), (True, 2), (False, 0), (False, 0)], ow_of, hub_pools)
        if st_E1 is not None and tail_E1:
            dp_ans = solve_owner_dp([ow_of[w] for w in tail_E1], hub_pools, init_state=st_E1, init_used=uc_E1, by_kc=by_kc)
            if dp_ans is not None:
                q_tail, w_idx = dp_ans
                if not w_idx or q_tail[w_idx[0]] > 0:
                    q_dict = {wL0 + 1: q_E1[0], wR0: q_E1[1], wL0: 0, wL0 + 2: 0}
                    for idx, w in enumerate(tail_E1):
                        q_dict[w] = q_tail[idx]
                    full_walk = [wL0 + 1, wR0] + [tail_E1[i] for i in w_idx]
                    ext._deposit_walk(tb, full_walk, {w: q_dict[w] for w in set(full_walk)})
                    return tb.adj, 0

        tail_E3 = []
        for idx in range(k - 2):
            tail_E3.append(wL0 + 3 + idx)
            if idx + 1 < k - 2:
                tail_E3.append(wR0 - 2 - idx)
        st_E3, uc_E3, q_E3 = _try_prefix_assign([wL0 + 1, wR0, wL0, wR0 - 1, wL0 + 2],
                                                [(True, 2), (True, 2), (True, 0), (True, 2), (True, 0)], ow_of, hub_pools)
        if st_E3 is not None and tail_E3:
            dp_ans = solve_owner_dp([ow_of[w] for w in tail_E3], hub_pools, init_state=st_E3, init_used=uc_E3, by_kc=by_kc)
            if dp_ans is not None:
                q_tail, w_idx = dp_ans
                if not w_idx or q_tail[w_idx[0]] > 0:
                    q_dict = {wL0 + 1: q_E3[0], wR0: q_E3[1], wL0: q_E3[2], wR0 - 1: q_E3[3], wL0 + 2: q_E3[4]}
                    for idx, w in enumerate(tail_E3):
                        q_dict[w] = q_tail[idx]
                    full_walk = [wL0 + 1, wR0, wL0, wR0, wL0 + 1, wR0 - 1, wL0 + 2, wR0 - 1] + [tail_E3[i] for i in w_idx]
                    ext._deposit_walk(tb, full_walk, {w: q_dict[w] for w in set(full_walk)})
                    return tb.adj, 0
    return None


def _orient_flat_steps_for_r0(flat_steps, any_pe_pos):
    if not any_pe_pos or not flat_steps:
        return flat_steps
    out = list(flat_steps)
    last = out[-1]
    if last[0] == "even2":
        _, h1, h2 = last
        if h1[3] == 0 and h2[3] > 0 and (len(h2[1]) + h2[2]) >= 2:
            out[-1] = ("even2", h2, h1)
    elif last[0] == "odd" and len(out) >= 2 and out[-2][0] == "odd":
        odd_run = 0
        for it in reversed(out):
            if it[0] == "odd":
                odd_run += 1
            else:
                break
        if odd_run >= 2 and out[-1][1][3] == 0 and out[-2][1][3] > 0:
            if len(out) > 2 or len(out[-1][1][1]) > 0:
                out[-2], out[-1] = out[-1], out[-2]
    return out


def _materialize_stage1_odd_or_even(kind, K, q, tagged, sh_sorted, r_avail, flat_steps, header=None, by_kc=None):
    if kind in ("odd_K", "even_K"):
        flat_steps = _orient_flat_steps_for_r0(flat_steps, any(t[3] > 0 for t in tagged))
    k_out = len(sh_sorted)
    r_cands = [0] if (not sh_sorted and r_avail == 0) else sorted(
        {x for x in (r_avail, max(0, r_avail - 1), 0) if 0 <= x <= r_avail}, reverse=bool(sh_sorted)
    )
    for r_exc in r_cands:
        if kind == "odd_K":
            n = K + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
            top = n - k_out
            tb = base.TransferBag(n)
            tb.step(top, K + k_out)
            unused = [[top - i for i in range(q + 1)], [1 + i for i in range(q)]]
            W0_side = [top - q - 1, q + 1]
            s = 0
            hub_specs = []
            for idx, item in enumerate(flat_steps):
                is_last = (idx == len(flat_steps) - 1)
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            hmap = dict(hub_specs)
            lo_hubs = [q - i for i in range(q)]
            hi_hubs = [top - q + i for i in range(q + 1)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               q + 1, top - q - 1, s, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)

        elif kind == "even_K":
            h_A, h_B, h_C = header
            n = K + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
            top = n - k_out
            tb = base.TransferBag(n)
            tb.step(top - 1, K + k_out)
            W0_side = [top - q - 1, q]
            hub_specs = [(top - 1, h_A), (1, h_B), (top, h_C)]
            tb.step(1, _h_len(h_A))
            tb.step(top, 1)
            tb.step(1, _h_len(h_C))
            tb.step(top - 2, _h_len(h_B) - 1)
            unused = [[top - 2 - i for i in range(q - 1)], [2 + i for i in range(q - 2)]]
            s = 0
            for idx, item in enumerate(flat_steps):
                is_last = (idx == len(flat_steps) - 1)
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            hmap = dict(hub_specs)
            lo_hubs = [q - 1 - i for i in range(q - 1)]
            hi_hubs = [top - q + i for i in range(q + 1)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               q, top - q - 1, s, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)

        elif kind == "even_K_rskip1":
            (h_even_last,) = header
            n = (K + 1) + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
            top = n - k_out
            tb = base.TransferBag(n)
            tb.step(top, K + 1 + k_out)
            unused = [[top - i for i in range(q)], [1 + i for i in range(q)]]
            W0_high = top - q - 1
            s = 0
            hub_specs = []
            for item in flat_steps:
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            if s != 1 or len(unused[0]) != 0 or len(unused[1]) != 1:
                continue
            last_low = unused[1].pop(0)
            hub_specs.append((last_low, h_even_last))
            tb.step(W0_high, _h_len(h_even_last))
            hmap = dict(hub_specs)
            lo_hubs = [q - i for i in range(q)]
            hi_hubs = [top - q + 1 + i for i in range(q)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               q + 1, top - q - 1, 0, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
    return None


def _materialize_even_M_odd_K(K, tagged, sh_sorted, r_avail, odds, evens, by_kc=None):
    od_rem = list(odds)
    ev_rem = [t for t in evens if _h_len(t) >= 2]
    if len(ev_rem) != len(evens):
        return None
    prefix_steps = []
    while len(od_rem) + len(ev_rem) > 5:
        if len(od_rem) >= 4 or (len(od_rem) >= 2 and len(ev_rem) >= 5 and any(_h_len(x) >= 4 for x in ev_rem)):
            prefix_steps.append(("odd", od_rem.pop(0)))
            prefix_steps.append(("odd", od_rem.pop(0)))
        elif len(ev_rem) >= 7 or (len(ev_rem) >= 5 and len(od_rem) >= 2):
            if len(od_rem) + len(ev_rem) < 9:
                break
            prefix_steps.append(("even2", ev_rem.pop(0), ev_rem.pop(0)))
            prefix_steps.append(("even2", ev_rem.pop(0), ev_rem.pop(0)))
        else:
            break
    if len(od_rem) + len(ev_rem) != 5:
        return None

    q = K // 2
    k_out = len(sh_sorted)
    r_cands = [0] if (not sh_sorted and r_avail == 0) else sorted(
        {x for x in (r_avail, max(0, r_avail - 1), 0) if 0 <= x <= r_avail}, reverse=bool(sh_sorted)
    )
    for r_exc in r_cands:
        n = K + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
        top = n - k_out
        tb = base.TransferBag(n)
        tb.step(top, K + k_out)
        unused = [[top - i for i in range(q + 1)], [1 + i for i in range(q)]]
        s = 0
        hub_specs = []
        for item in prefix_steps:
            if item[0] == "odd":
                _, h = item
                x = unused[s].pop(0)
                hub_specs.append((x, h))
                tb.step(unused[1 - s][0], _h_len(h))
                s = 1 - s
            else:
                _, h1, h2 = item
                x = unused[s].pop(0)
                y = unused[1 - s].pop(0)
                hub_specs.append((x, h1))
                hub_specs.append((y, h2))
                tb.step(y, 1)
                tb.step(x, _h_len(h2))
                tb.step(unused[1 - s][0], _h_len(h1) - 1)
                s = 1 - s
        if s != 0 or len(unused[0]) != 3 or len(unused[1]) != 2:
            continue
        H0, H1, H2 = unused[0]
        L0, L1 = unused[1]
        wL0, wR0 = q + 1, top - q - 1

        if len(od_rem) == 0 and len(ev_rem) == 5:
            big4 = [t for t in ev_rem if _h_len(t) >= 4]
            if not big4:
                return None
            if len(big4) >= 2:
                z_big = [t for t in big4 if t[2] >= 2]
                if z_big:
                    t_H0 = z_big[0]
                    t_H2 = [t for t in big4 if t is not t_H0][0]
                else:
                    t_H2, t_H0 = big4[0], big4[1]
                rest = [t for t in ev_rem if t is not t_H0 and t is not t_H2]
                t_L1, t_L0, t_H1 = rest
            else:
                t_H2 = big4[0]
                rest = [t for t in ev_rem if t is not t_H2]
                rest.sort(key=lambda t: (-t[2], -sum(1 for x in t[1] if x % 2 == 0)))
                t_H0, t_L1, t_L0, t_H1 = rest
            hub_specs.extend([(H0, t_H0), (L1, t_L1), (L0, t_L0), (H1, t_H1), (H2, t_H2)])
            tb.step(L1, _h_len(t_H0))
            tb.step(H2, _h_len(t_L1))
            tb.step(L0, 1)
            tb.step(H1, 1)
            tb.step(L0, _h_len(t_H1))
            tb.step(H2, _h_len(t_L0) - 1)
            tb.step(wL0 + 1, _h_len(t_H2) - 1)
        elif len(od_rem) == 2 and len(ev_rem) == 3:
            big3 = [t for t in od_rem if _h_len(t) >= 3]
            if not big3:
                return None
            t_H2 = big3[0]
            t_H0 = [t for t in od_rem if t is not t_H2][0]
            t_L0, t_H1, t_L1 = ev_rem
            hub_specs.extend([(H0, t_H0), (L0, t_L0), (H1, t_H1), (L1, t_L1), (H2, t_H2)])
            tb.step(L0, _h_len(t_H0))
            tb.step(H2, _h_len(t_L0))
            tb.step(L1, 1)
            tb.step(H1, 1)
            tb.step(L1, _h_len(t_H1))
            tb.step(H2, _h_len(t_L1) - 1)
            tb.step(wL0 + 1, _h_len(t_H2) - 1)
        else:
            return None

        hmap = dict(hub_specs)
        lo_hubs = [q - i for i in range(q)]
        hi_hubs = [top - q + i for i in range(q + 1)]
        res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                           wL0, wR0, 1, even_M=True, by_kc=by_kc)
        if res is not None:
            return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
    return None


def _materialize_even_M_even_K(K, tagged, sh_sorted, r_avail, odds, evens, by_kc=None):
    ev_pos = [t for t in evens if _h_len(t) >= 2]
    if len(ev_pos) != len(evens):
        return None
    q = K // 2
    k_out = len(sh_sorted)
    r_cands = [0] if (not sh_sorted and r_avail == 0) else sorted(
        {x for x in (r_avail, max(0, r_avail - 1), 0) if 0 <= x <= r_avail}, reverse=bool(sh_sorted)
    )
    for r_exc in r_cands:
        n = K + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
        top = n - k_out
        if K == 6:
            o0, o1 = odds[0], odds[1]
            e0, e1, e2, e3 = evens[0], evens[1], evens[2], evens[3]
            tb = base.TransferBag(n)
            tb.step(top - 1, 6 + k_out)
            hub_specs = [(1, e0), (2, e1), (top, o0), (top - 1, e2), (top - 2, o1), (top - 3, e3)]
            tb.step(2, _h_len(e2))
            tb.step(top, 1)
            tb.step(1, _h_len(o0))
            tb.step(top - 2, _h_len(e0))
            tb.step(2, _h_len(o1))
            tb.step(top - 3, _h_len(e1) - 1)
            tb.step(4, _h_len(e3))
            hmap = dict(hub_specs)
            lo_hubs = [2, 1]
            hi_hubs = [top - 3, top - 2, top - 1, top]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               3, top - 4, 1, even_M=True, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
        else:
            big_o = [t for t in odds if _h_len(t) >= 3]
            if not big_o:
                return None
            t_1 = big_o[0]
            od_rem = [t for t in odds if t is not t_1]
            t_tm1 = od_rem.pop(0)
            ev_rem = list(evens)
            t_top = ev_rem.pop(0)
            prefix_steps = []
            while len(od_rem) + len(ev_rem) > 5:
                if len(od_rem) >= 4 or (len(od_rem) >= 2 and len(ev_rem) >= 5 and any(_h_len(x) >= 4 for x in ev_rem)):
                    prefix_steps.append(("odd", od_rem.pop(0)))
                    prefix_steps.append(("odd", od_rem.pop(0)))
                elif len(od_rem) + len(ev_rem) >= 9 and len(ev_rem) >= 5:
                    prefix_steps.append(("even2", ev_rem.pop(0), ev_rem.pop(0)))
                    prefix_steps.append(("even2", ev_rem.pop(0), ev_rem.pop(0)))
                else:
                    break
            if len(od_rem) + len(ev_rem) != 5:
                return None
            tb = base.TransferBag(n)
            tb.step(top - 1, K + k_out)
            hub_specs = [(top - 1, t_tm1), (1, t_1), (top, t_top)]
            tb.step(1, _h_len(t_tm1))
            tb.step(top, 1)
            tb.step(1, _h_len(t_top))
            tb.step(top - 2, _h_len(t_1) - 1)
            unused = [[top - 2 - i for i in range(q - 1)], [2 + i for i in range(q - 2)]]
            s = 0
            for item in prefix_steps:
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            if s != 0 or len(unused[0]) != 3 or len(unused[1]) != 2:
                continue
            H0, H1, H2 = unused[0]
            L0, L1 = unused[1]
            wL0, wR0 = q, top - q - 1
            if len(od_rem) == 2 and len(ev_rem) == 3:
                b3 = [t for t in od_rem if _h_len(t) >= 3]
                if not b3:
                    continue
                t_H2 = b3[0]
                t_H0 = [t for t in od_rem if t is not t_H2][0]
                t_L0, t_H1, t_L1 = ev_rem
                hub_specs.extend([(H0, t_H0), (L0, t_L0), (H1, t_H1), (L1, t_L1), (H2, t_H2)])
                tb.step(L0, _h_len(t_H0))
                tb.step(H2, _h_len(t_L0))
                tb.step(L1, 1)
                tb.step(H1, 1)
                tb.step(L1, _h_len(t_H1))
                tb.step(H2, _h_len(t_L1) - 1)
                tb.step(wL0 + 1, _h_len(t_H2) - 1)
            elif len(od_rem) == 0 and len(ev_rem) == 5:
                b4 = [t for t in ev_rem if _h_len(t) >= 4]
                if not b4:
                    continue
                t_H2 = b4[0]
                rest = [t for t in ev_rem if t is not t_H2]
                t_H0, t_L1, t_L0, t_H1 = rest
                hub_specs.extend([(H0, t_H0), (L1, t_L1), (L0, t_L0), (H1, t_H1), (H2, t_H2)])
                tb.step(L1, _h_len(t_H0))
                tb.step(H2, _h_len(t_L1))
                tb.step(L0, 1)
                tb.step(H1, 1)
                tb.step(L0, _h_len(t_H1))
                tb.step(H2, _h_len(t_L0) - 1)
                tb.step(wL0 + 1, _h_len(t_H2) - 1)
            else:
                continue
            hmap = dict(hub_specs)
            lo_hubs = [q - 1 - i for i in range(q - 1)]
            hi_hubs = [top - q + i for i in range(q + 1)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               wL0, wR0, 1, even_M=True, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
    return None


def _build_edges_r0(bs):
    edges = []
    nxt = 1
    for b in bs:
        u = nxt
        nxt += 1
        edges.append((0, u))
        for x in b:
            v = nxt
            nxt += 1
            edges.append((u, v))
            for _ in range(x):
                w = nxt
                nxt += 1
                edges.append((v, w))
    return edges


def _existing_extreme_core(bs):
    if sum(1 for b in bs if any(b)) < 2:
        return None
    edges = _build_edges_r0(bs)
    ext = _ext()
    lab = ext._construct_without_skiptape(edges)
    if lab is None:
        return None
    c_lab = lab[0]
    n = len(edges)
    if c_lab not in (0, n):
        return None
    adj = {i: set() for i in range(n + 1)}
    for u, v in edges:
        lu, lv = lab[u], lab[v]
        if c_lab == n:
            lu, lv = n - lu, n - lv
        adj[lu].add(lv)
        adj[lv].add(lu)
    return adj, 0


def _graft_outer_alpha(core_g, l_cnt, h_cnt, edges_xy, r):
    diffs = [y - x for x, y in edges_xy]
    if sorted(diffs) != list(range(1 - l_cnt, h_cnt)):
        raise AssertionError("Invalid outer alpha diffs")
    ext = _ext()
    n = len(core_g) - 1
    center = l_cnt + r + n
    out = {i: set() for i in range(center + h_cnt)}
    for x, y in edges_xy:
        ext._edge(out, x, center + y)
    for x in range(l_cnt, l_cnt + r):
        ext._edge(out, x, center)
    for x, ys in core_g.items():
        for y in ys:
            if x < y:
                ext._edge(out, center - x, center - y)
    return out, center


def _outer_two_caterpillars_s1_1(s1, p1=0):
    if p1 > 0 and s1 > 1:
        return None
    data = [(0, 0), (3, 0), (0, 2), (1, 2), (3, 1), (2, 1)]
    l_cnt, h_cnt = 4, 3
    more = s1 - 1
    if more > 0:
        data = [(u + more, v) for u, v in data] + [(u, h_cnt - 1) for u in range(more)]
        l_cnt += more
    if p1 > 0:
        data = data + [(0, h_cnt + j) for j in range(p1)]
        h_cnt += p1
    return l_cnt, h_cnt, data


def _pair_evens_v5(pool):
    pos = [t for t in pool if _h_len(t) >= 2]
    zer = [t for t in pool if _h_len(t) == 0]
    if len(zer) > len(pos):
        return None
    out = []
    while zer:
        out.append(("even2", pos.pop(0), zer.pop(0)))
    while len(pos) >= 2:
        out.append(("even2", pos.pop(0), pos.pop(0)))
    return out


def _run_core_v5(raw_hubs, mode_even_K=False, first_idx=None, interleave_arms=False):
    K = len(raw_hubs)
    if K < 3:
        return None
    ext = _ext()
    by_kc_v5, _, _, _ = _tiles()
    tagged = [(uid, stars, pt, pe) for uid, (stars, pt, pe) in enumerate(raw_hubs)]
    first_tag = tagged[first_idx] if first_idx is not None else None
    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]
    if interleave_arms:
        odds.sort(key=lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), int(t[2] > 0 and not any(x % 2 == 0 for x in t[1]))))
        evens.sort(key=lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), int(t[2] > 0 and not any(x % 2 == 0 for x in t[1]))))
    else:
        odds.sort(key=lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), -len(t[1])))
        evens.sort(key=lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), -len(t[1])))

    if not mode_even_K:
        if K % 2 == 0 or len(evens) % 2 != 0 or not odds:
            return None
        if first_tag is not None:
            if _h_len(first_tag) % 2 != 1:
                return None
            first_odd = first_tag
            odds.remove(first_odd)
        else:
            star_odds0 = [t for t in odds if len(t[1]) > 0 and t[3] == 0]
            star_odds = star_odds0 if star_odds0 else [t for t in odds if len(t[1]) > 0]
            if not star_odds:
                return None
            first_odd = star_odds[0]
            odds.remove(first_odd)

        ev0 = [t for t in evens if t[3] == 0]
        ev1 = [t for t in evens if t[3] > 0]
        od0 = [t for t in odds if t[3] == 0]
        od1 = [t for t in odds if t[3] > 0]
        od_p0 = []
        while len(od0) >= 2:
            od_p0.append(("odd2", od0.pop(0), od0.pop(0)))
        strad_od, strad_ev = None, None
        if od0 and od1:
            strad_od = ("odd2", od0.pop(0), od1.pop(0))
        if len(ev0) % 2 == 1:
            e0_p = [t for t in ev0 if _h_len(t) >= 2]
            e1_p = [t for t in ev1 if _h_len(t) >= 2]
            if e0_p and e1_p:
                a = e0_p[0]
                ev0.remove(a)
                b = e1_p[0]
                ev1.remove(b)
                strad_ev = ("even2_flex", a, b)
            elif e0_p:
                a = e0_p[0]
                ev0.remove(a)
                b = ev1.pop(0)
                strad_ev = ("even2", a, b)
            elif e1_p:
                b = ev0.pop(0)
                a = e1_p[0]
                ev1.remove(a)
                strad_ev = ("even2", a, b)
            else:
                return None
        ep0 = _pair_evens_v5(ev0)
        ep1 = _pair_evens_v5(ev1)
        if ep0 is None or ep1 is None:
            return None
        if interleave_arms:
            pure0 = []
            i_o, i_e = 0, 0
            while i_o < len(od_p0) or i_e < len(ep0):
                if i_o < len(od_p0):
                    pure0.append(od_p0[i_o])
                    i_o += 1
                if i_e < len(ep0):
                    pure0.append(ep0[i_e])
                    i_e += 1
        else:
            pure0 = od_p0 + ep0
        pure1 = list(ep1)
        while len(od1) >= 2:
            pure1.append(("odd2", od1.pop(0), od1.pop(0)))
        total_even2 = sum(1 for it in pure0 + pure1 if it[0].startswith("even2")) + (1 if strad_ev else 0)
        s_final = (1 + total_even2) % 2
        strad = ([strad_od] if strad_od else []) + ([strad_ev] if strad_ev else [])
        q = K // 2
        n = K + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged)
        tb = base.TransferBag(n)
        tb.step(n, K)
        unused = [[n - i for i in range(q + 1)], [1 + i for i in range(q)]]
        W0_side = [n - q - 1, q + 1]
        s = 0
        hub_specs = []
        raw_seq = [("odd1", first_odd)] + pure0 + strad + pure1
        flat_steps = []
        s_sim = 0
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                a, b = it[1], it[2]
                if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                    a, b = b, a
                flat_steps.append(("odd", a))
                flat_steps.append(("odd", b))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim
        for idx, item in enumerate(flat_steps):
            is_last = (idx == len(flat_steps) - 1)
            if item[0] == "odd":
                _, h = item
                x = unused[s].pop(0)
                hub_specs.append((x, h))
                tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h))
                s = 1 - s
            else:
                _, h1, h2 = item
                x = unused[s].pop(0)
                y = unused[1 - s].pop(0)
                hub_specs.append((x, h1))
                hub_specs.append((y, h2))
                tb.step(y, 1)
                tb.step(x, _h_len(h2))
                tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h1) - 1)
                s = 1 - s
        hmap = dict(hub_specs)
        lo_in = [q - i for i in range(q)]
        hi_in = [n - q + i for i in range(q + 1)]
        ladder = []
        for step_i in range(K):
            side_r = (1 - s) if (step_i % 2 == 0) else s
            if side_r == 1 and lo_in:
                ladder.append(lo_in.pop(0))
            elif side_r == 0 and hi_in:
                ladder.append(hi_in.pop(0))
            else:
                break
        lo_start, hi_start = q + 1, n - q - 1
    else:
        if K < 4 or K % 2 != 0 or len(evens) % 2 != 1 or len(odds) < 3:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if not ev_pos:
            return None
        if first_tag is not None:
            if _h_len(first_tag) < 2 or _h_len(first_tag) % 2 != 0 or first_tag[3] != 0:
                return None
            h_C = first_tag
        else:
            ev_pos0 = [t for t in ev_pos if t[3] == 0]
            if not ev_pos0:
                return None
            h_C = ev_pos0[0]
        evens.remove(h_C)
        big_odds0 = [t for t in odds if _h_len(t) >= 3 and (t[3] == 0 or K == 4)]
        if not big_odds0:
            big_odds0 = [t for t in odds if _h_len(t) >= 3]
        if not big_odds0:
            return None
        h_B = big_odds0[0]
        odds.remove(h_B)
        odds0 = [t for t in odds if t[3] == 0 and len(t[1]) > 0]
        if not odds0:
            odds0 = [t for t in odds if t[3] == 0]
        if not odds0:
            return None
        h_A = odds0[0]
        odds.remove(h_A)
        first2 = odds.pop(0)
        ev0 = [t for t in evens if t[3] == 0]
        ev1 = [t for t in evens if t[3] > 0]
        od0 = [t for t in odds if t[3] == 0]
        od1 = [t for t in odds if t[3] > 0]
        od_p0 = []
        while len(od0) >= 2:
            od_p0.append(("odd2", od0.pop(0), od0.pop(0)))
        strad_od, strad_ev = None, None
        if od0 and od1:
            strad_od = ("odd2", od0.pop(0), od1.pop(0))
        if len(ev0) % 2 == 1:
            e0_p = [t for t in ev0 if _h_len(t) >= 2]
            e1_p = [t for t in ev1 if _h_len(t) >= 2]
            if e0_p and e1_p:
                a = e0_p[0]
                ev0.remove(a)
                b = e1_p[0]
                ev1.remove(b)
                strad_ev = ("even2_flex", a, b)
            elif e0_p:
                a = e0_p[0]
                ev0.remove(a)
                b = ev1.pop(0)
                strad_ev = ("even2", a, b)
            elif e1_p:
                b = ev0.pop(0)
                a = e1_p[0]
                ev1.remove(a)
                strad_ev = ("even2", a, b)
            else:
                return None
        ep0 = _pair_evens_v5(ev0)
        ep1 = _pair_evens_v5(ev1)
        if ep0 is None or ep1 is None:
            return None
        pure0 = od_p0 + ep0
        pure1 = list(ep1)
        while len(od1) >= 2:
            pure1.append(("odd2", od1.pop(0), od1.pop(0)))
        total_even2 = sum(1 for it in pure0 + pure1 if it[0].startswith("even2")) + (1 if strad_ev else 0)
        s_final = (1 + total_even2) % 2
        strad = ([strad_od] if strad_od else []) + ([strad_ev] if strad_ev else [])
        raw_seq = [("odd1", first2)] + pure0 + strad + pure1
        flat_steps = []
        s_sim = 0
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                a, b = it[1], it[2]
                if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                    a, b = b, a
                flat_steps.append(("odd", a))
                flat_steps.append(("odd", b))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim

        q = K // 2
        n = K + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged)
        tb = base.TransferBag(n)
        tb.step(n - 1, K)
        W0_side = [n - q - 1, q]
        hub_specs = [(n - 1, h_A), (1, h_B), (n, h_C)]
        tb.step(1, _h_len(h_A))
        tb.step(n, 1)
        tb.step(1, _h_len(h_C))
        tb.step(n - 2, _h_len(h_B) - 1)
        unused = [[n - 2 - i for i in range(q - 1)], [2 + i for i in range(q - 2)]]
        s = 0
        for idx, item in enumerate(flat_steps):
            is_last = (idx == len(flat_steps) - 1)
            if item[0] == "odd":
                _, h = item
                x = unused[s].pop(0)
                hub_specs.append((x, h))
                tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h))
                s = 1 - s
            else:
                _, h1, h2 = item
                x = unused[s].pop(0)
                y = unused[1 - s].pop(0)
                hub_specs.append((x, h1))
                hub_specs.append((y, h2))
                tb.step(y, 1)
                tb.step(x, _h_len(h2))
                tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h1) - 1)
                s = 1 - s
        hmap = dict(hub_specs)
        lo_in = [q - 1 - i for i in range(q - 1)]
        hi_in = [n - q + i for i in range(q - 1)]
        ladder = []
        for step_i in range(2 * (q - 1)):
            side_r = (1 - s) if (step_i % 2 == 0) else s
            if side_r == 1 and lo_in:
                ladder.append(lo_in.pop(0))
            elif side_r == 0 and hi_in:
                ladder.append(hi_in.pop(0))
            else:
                break
        lo_start, hi_start = q, n - q - 1

    all_pos_hubs = {u for u, h in hmap.items() if h[3] > 0}
    if not all_pos_hubs.issubset(set(ladder)):
        return None
    if all_pos_hubs:
        t = max(i for i, u in enumerate(ladder) if u in all_pos_hubs) + 1
        if any(hmap[ladder[i]][3] < 2 for i in range(t - 1)):
            return None
        W0 = tb.cur
        exc_walk = [W0] + ladder[:t] + ladder[:t - 1][::-1] + [W0]
        if tb.L + tb.R - W0 != ladder[0]:
            return None
        tb.step(ladder[0], 0)
        last_pos = {u: idx for idx, u in enumerate(exc_walk)}
        rem_exc = {u: hmap[u][3] for u in ladder[:t]}
        for j in range(1, len(exc_walk) - 1):
            u = exc_walk[j]
            min_step = abs(exc_walk[j - 1] - exc_walk[j + 1])
            use = rem_exc[u] if j == last_pos[u] else min_step
            if use < min_step or use > rem_exc[u] or (use - min_step) % 2 != 0:
                return None
            rem_exc[u] -= use
            tb.step(exc_walk[j + 1], use)

    M = sum(_h_len(t) for t in tagged)
    tape = [(lo_start + j // 2) if ((s if j % 2 == 0 else 1 - s) == 1) else (hi_start - j // 2) for j in range(M)]
    if not tape or tape[0] != tb.cur:
        return None
    owners = []
    for w in tape:
        ps = [u for u in tb.adj[w] if u in hmap]
        if len(ps) != 1:
            return None
        owners.append(ps[0])
    hub_pools = {}
    for u, (_, stars, pt, _) in hmap.items():
        if sum(1 for ow in owners if ow == u) > 0:
            od = tuple(sorted(x for x in stars if x % 2 == 1))
            ev = tuple(sorted(x for x in stars if x % 2 == 0))
            hub_pools[u] = (pt, od, ev)
    dp_ans = solve_owner_dp(owners, hub_pools, max_states=48, by_kc=by_kc_v5)
    if dp_ans is None or dp_ans[0][0] == 0:
        return None
    q_list, walk_idx = dp_ans
    q_dict = {tape[i]: q_list[i] for i in range(len(tape))}
    ext._deposit_walk(tb, [tape[i] for i in walk_idx], {tape[i]: q_dict[tape[i]] for i in set(walk_idx)})
    return tb.adj, 0


def _make_raw_hubs_v5(bs, sh_mode=0, force_outer_zeros=0, keep3=False):
    raw = []
    forced = 0
    for b in bs:
        stars = tuple(sorted(x for x in b if x > 0))
        p = b.count(0)
        if stars:
            if forced < force_outer_zeros and p >= 2:
                pt = p
                pe = 0
                forced += 1
            else:
                pt = p % 2
                pe = p - pt
                if keep3 and len(stars) == 1 and pe >= 2:
                    pt += 2
                    pe -= 2
                    keep3 = False
            raw.append((stars, pt, pe))
        else:
            if sh_mode == 0:
                raw.append(((), 1, p - 1) if p % 2 == 1 else ((), 0, p))
            elif sh_mode == 1:
                raw.append(((), 1, p - 1) if p % 2 == 1 else ((), 2, p - 2))
            else:
                raw.append(((), p, 0))
    return tuple(raw)


def _try_v5(bs, r):
    ext = _ext()
    seen_direct = set()
    seen_wrapped = set()
    seen_lifted = set()
    for foz in (0, 1, 3):
        for sh_mode in (1, 0, 2):
            for keep3 in (False, True):
                raw = _make_raw_hubs_v5(bs, sh_mode, foz, keep3)
                for inter in (False, True):
                    for mk in (False, True):
                        key = (raw, mk, inter)
                        if key in seen_direct:
                            continue
                        seen_direct.add(key)
                        res = _run_core_v5(raw, mk, None, inter)
                        if res is not None:
                            return base._apply_free_leaf_peeling(res[0], r)
                seen_wrap_b = set()
                for i, b in enumerate(bs):
                    if b in seen_wrap_b:
                        continue
                    seen_wrap_b.add(b)
                    stars = [x for x in b if x > 0]
                    if len(stars) <= 1:
                        sub_raw = _make_raw_hubs_v5(bs[:i] + bs[i + 1:], sh_mode, foz, keep3)
                        for inter in (False, True):
                            for mk in (False, True):
                                wkey = (b, sub_raw, mk, inter)
                                if wkey in seen_wrapped:
                                    continue
                                seen_wrapped.add(wkey)
                                res = _run_core_v5(sub_raw, mk, None, inter)
                                if res is not None:
                                    return base._apply_general_alpha_wrapping(res[0], b.count(0), sum(stars), r)
                if r == 0:
                    seen_p1 = set()
                    for i, b in enumerate(bs):
                        if b in seen_p1 or not any(x > 0 for x in b):
                            continue
                        seen_p1.add(b)
                        p = b.count(0)
                        pos = [x for x in b if x > 0]
                        types = {x % 2: x for x in pos}
                        for s_del in [0] + list(types.values()):
                            rem_pos = pos.copy()
                            if s_del:
                                rem_pos.remove(s_del)
                            if not rem_pos:
                                continue
                            for p_keep in ((0, 1) if p >= 1 else (0,)):
                                if not s_del and p_keep == p:
                                    continue
                                b_red = tuple(sorted(rem_pos)) + (0,) * p_keep
                                sub_bs = [b_red] + bs[:i] + bs[i + 1:]
                                sub_raw = _make_raw_hubs_v5(sub_bs, sh_mode, foz, keep3)
                                for inter in (False, True):
                                    for mk in (False, True):
                                        lkey = (p - p_keep, s_del, sub_raw, mk, inter)
                                        if lkey in seen_lifted:
                                            continue
                                        seen_lifted.add(lkey)
                                        res = _run_core_v5(sub_raw, mk, 0, inter)
                                        if res is not None:
                                            return ext._lift(res[0], p - p_keep, s_del)
    return None


def _pair_evens_v6(pool):
    pos = [t for t in pool if _h_len(t) >= 2]
    zer = [t for t in pool if _h_len(t) == 0]
    if len(zer) > len(pos):
        return None
    out = []
    while zer:
        out.append(("even2", pos.pop(0), zer.pop(0)))
    while len(pos) >= 2:
        a, b = pos.pop(0), pos.pop(0)
        if b[2] > 0 and a[2] == 0:
            a, b = b, a
        out.append(("even2", a, b))
    return out


def _build_pairs_seq_v6(od_pool, ev_pool, inter_mode):
    ev0 = [t for t in ev_pool if t[3] == 0]
    ev1 = [t for t in ev_pool if t[3] > 0]
    od0 = [t for t in od_pool if t[3] == 0]
    od1 = [t for t in od_pool if t[3] > 0]
    od_p0 = []
    while len(od0) >= 2:
        od_p0.append(("odd2", od0.pop(0), od0.pop(0)))
    strad_od, strad_ev = None, None
    if od0 and od1:
        strad_od = ("odd2", od0.pop(0), od1.pop(0))
    if len(ev0) % 2 == 1:
        e0_p = [t for t in ev0 if _h_len(t) >= 2]
        e1_p = [t for t in ev1 if _h_len(t) >= 2]
        if e0_p and e1_p:
            a = e0_p[-1]
            ev0.remove(a)
            b = e1_p[0]
            ev1.remove(b)
            strad_ev = ("even2_flex", a, b)
        elif e0_p:
            a = e0_p[-1]
            ev0.remove(a)
            b = ev1.pop(0)
            strad_ev = ("even2", a, b)
        elif e1_p:
            b = ev0.pop(0)
            a = e1_p[0]
            ev1.remove(a)
            strad_ev = ("even2", a, b)
        else:
            return None
    ep0 = _pair_evens_v6(ev0)
    ep1 = _pair_evens_v6(ev1)
    if ep0 is None or ep1 is None:
        return None
    if inter_mode == 1:
        pure0 = []
        io, ie = 0, 0
        while io < len(od_p0) or ie < len(ep0):
            if io < len(od_p0):
                pure0.append(od_p0[io])
                io += 1
            if ie < len(ep0):
                pure0.append(ep0[ie])
                ie += 1
    elif inter_mode == 2:
        pure0 = []
        io, ie = 0, 0
        while io < len(od_p0) or ie < len(ep0):
            if ie < len(ep0):
                pure0.append(ep0[ie])
                ie += 1
            if io < len(od_p0):
                pure0.append(od_p0[io])
                io += 1
    else:
        pure0 = od_p0 + ep0
    pure1 = list(ep1)
    while len(od1) >= 2:
        pure1.append(("odd2", od1.pop(0), od1.pop(0)))
    strad = ([strad_od] if strad_od else []) + ([strad_ev] if strad_ev else [])
    return pure0, strad, pure1


def _run_core_v6(raw_hubs, outer_sh_sizes=(), r_avail=0, mode="odd_K", first_idx=None, inter_mode=0, by_kc=None):
    K = len(raw_hubs)
    if K < 3:
        return None
    tagged = [(uid, stars, pt, pe) for uid, (stars, pt, pe) in enumerate(raw_hubs)]
    first_tag = tagged[first_idx] if first_idx is not None else None
    sh_odd = sorted(q for q in outer_sh_sizes if q % 2 == 1)
    sh_even = sorted(q for q in outer_sh_sizes if q % 2 == 0)
    if len(sh_odd) % 2 != 0:
        return None
    sh_sorted = sh_odd + sh_even
    k_out = len(sh_sorted)

    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]
    if inter_mode == 2:
        skey = lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), 0 if any(x % 2 == 0 for x in t[1]) else 1, -len(t[1]))
    elif inter_mode == 1:
        skey = lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), int(t[2] > 0 and not any(x % 2 == 0 for x in t[1])))
    else:
        skey = lambda t: (1 if t[3] > 0 else 0, int(len(t[1]) == 0), 1 if t[2] > 0 else 0, -len(t[1]))
    odds.sort(key=skey)
    evens.sort(key=skey)

    if mode == "odd_K":
        if K % 2 == 0 or len(evens) % 2 != 0 or not odds:
            return None
        if first_tag is not None:
            if k_out > 0 or _h_len(first_tag) % 2 != 1:
                return None
            first_odd = first_tag
            odds.remove(first_odd)
        else:
            cands = [t for t in odds if len(t[1]) > 0 and t[3] == 0] or [t for t in odds if len(t[1]) > 0]
            if not cands:
                return None
            first_odd = cands[0]
            odds.remove(first_odd)
        ps = _build_pairs_seq_v6(odds, evens, inter_mode)
        if ps is None:
            return None
        pure0, strad, pure1 = ps
        tot_ev2 = sum(1 for it in pure0 + strad + pure1 if it[0].startswith("even2"))
        s_final = (1 + tot_ev2) % 2
        raw_seq = [("odd1", first_odd)] + pure0 + strad + pure1
        flat_steps = []
        s_sim = 0
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                a, b = it[1], it[2]
                if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                    a, b = b, a
                flat_steps.append(("odd", a))
                flat_steps.append(("odd", b))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim
        return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, sh_sorted, r_avail, flat_steps, by_kc=by_kc)

    if mode == "odd_K_last":
        if K % 2 == 0 or len(evens) % 2 != 0 or not odds or first_tag is not None:
            return None
        cands_last = [t for t in odds if t[2] > 0 or t[3] > 0] or list(odds)
        last_odd = cands_last[-1]
        odds.remove(last_odd)
        ps = _build_pairs_seq_v6(odds, evens, inter_mode)
        if ps is None:
            return None
        pure0, strad, pure1 = ps
        raw_seq = pure0 + strad + pure1 + [("odd1", last_odd)]
        tot_ev2 = sum(1 for it in pure0 + strad + pure1 if it[0].startswith("even2"))
        if tot_ev2 % 2 != 0:
            return None
        s_final = (1 + tot_ev2) % 2
        flat_steps = []
        s_sim = 0
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                flat_steps.append(("odd", it[1]))
                flat_steps.append(("odd", it[2]))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim
        return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, sh_sorted, r_avail, flat_steps, by_kc=by_kc)

    if mode == "even_K":
        if K < 4 or K % 2 != 0 or len(evens) % 2 != 1 or len(odds) < 3:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if not ev_pos:
            return None
        if first_tag is not None:
            if k_out > 0 or _h_len(first_tag) < 2 or _h_len(first_tag) % 2 != 0:
                return None
            h_C = first_tag
        else:
            ev_pos0 = [t for t in ev_pos if t[3] == 0]
            h_C = ev_pos0[0] if ev_pos0 else ev_pos[0]
        evens.remove(h_C)
        big_odds = [t for t in odds if _h_len(t) >= 3 and t[3] == 0] or [t for t in odds if _h_len(t) >= 3]
        if not big_odds:
            return None
        h_B = big_odds[0]
        odds.remove(h_B)
        cands_A = [t for t in odds if len(t[1]) > 0 and t[3] == 0] or [t for t in odds if len(t[1]) > 0] or list(odds)
        h_A = cands_A[0]
        odds.remove(h_A)
        first2 = odds.pop(0)
        ps = _build_pairs_seq_v6(odds, evens, inter_mode)
        if ps is None:
            return None
        pure0, strad, pure1 = ps
        tot_ev2 = sum(1 for it in pure0 + strad + pure1 if it[0].startswith("even2"))
        s_final = (1 + tot_ev2) % 2
        raw_seq = [("odd1", first2)] + pure0 + strad + pure1
        flat_steps = []
        s_sim = 0
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                a, b = it[1], it[2]
                if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                    a, b = b, a
                flat_steps.append(("odd", a))
                flat_steps.append(("odd", b))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim
        return _materialize_stage1_odd_or_even("even_K", K, K // 2, tagged, sh_sorted, r_avail,
                                               flat_steps, header=(h_A, h_B, h_C), by_kc=by_kc)

    if mode == "even_K_rskip1":
        if r_avail < 1 or K < 4 or K % 2 != 0 or len(evens) % 2 != 1 or not odds:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if not ev_pos:
            return None
        if first_tag is not None:
            if k_out > 0 or _h_len(first_tag) % 2 != 1:
                return None
            first_odd = first_tag
            odds.remove(first_odd)
            ev_rem_cands = [t for t in evens if _h_len(t) >= 2]
            if not ev_rem_cands:
                return None
            h_even_last = ev_rem_cands[-1]
            evens.remove(h_even_last)
        else:
            h_even_last = ev_pos[-1]
            evens.remove(h_even_last)
            cands = [t for t in odds if len(t[1]) > 0 and t[3] == 0] or [t for t in odds if len(t[1]) > 0]
            if not cands:
                return None
            first_odd = cands[0]
            odds.remove(first_odd)
        ps = _build_pairs_seq_v6(odds, evens, inter_mode)
        if ps is None:
            return None
        pure0, strad, pure1 = ps
        tot_ev2 = sum(1 for it in pure0 + strad + pure1 if it[0].startswith("even2"))
        if tot_ev2 % 2 != 0:
            return None
        raw_seq = [("odd1", first_odd)] + pure0 + strad + pure1
        flat_steps = []
        s_sim = 0
        s_final = 1
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
                s_sim = 1 - s_sim
            elif it[0] == "odd2":
                a, b = it[1], it[2]
                if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                    a, b = b, a
                flat_steps.append(("odd", a))
                flat_steps.append(("odd", b))
            elif it[0] == "even2_flex":
                a, b = it[1], it[2]
                flat_steps.append(("even2", a, b) if s_sim == s_final else ("even2", b, a))
                s_sim = 1 - s_sim
            else:
                flat_steps.append(it)
                s_sim = 1 - s_sim
        return _materialize_stage1_odd_or_even("even_K_rskip1", K, K // 2, tagged, sh_sorted, r_avail - 1,
                                               flat_steps, header=(h_even_last,), by_kc=by_kc)
    return None


def _run_core_v7(raw_hubs, outer_sh_sizes=(), r_avail=0, mode="odd_K", first_idx=None, inter_mode=0, by_kc=None):
    K = len(raw_hubs)
    if K < 3:
        return None
    tagged = [(uid, stars, pt, pe) for uid, (stars, pt, pe) in enumerate(raw_hubs)]
    any_pe_pos = any(t[3] > 0 for t in tagged)
    first_tag = tagged[first_idx] if first_idx is not None else None
    sh_odd = sorted(q for q in outer_sh_sizes if q % 2 == 1)
    sh_even = sorted(q for q in outer_sh_sizes if q % 2 == 0)
    if len(sh_odd) % 2 != 0:
        return None
    sh_sorted = sh_odd + sh_even
    k_out = len(sh_sorted)

    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]

    if mode == "odd_K_mid":
        if K < 5 or K % 2 == 0 or len(evens) % 2 != 0 or len(evens) < 2 or not odds or first_tag is not None:
            return None
        cands_mid = sorted(odds, key=lambda t: (1 if (any_pe_pos and t[3] > 0 and len(tagged) > 1) else 0, len(t[1]), -t[2]))
        mid_odd = cands_mid[0]
        odds.remove(mid_odd)
        pos_e = sorted([t for t in evens if _h_len(t) >= 2], key=lambda t: (1 if t[3] > 0 else 0, 1 if t[2] > 0 else 0, -len(t[1])))
        zer_e = sorted([t for t in evens if _h_len(t) == 0], key=lambda t: (1 if t[3] > 0 else 0,))
        if len(zer_e) > len(pos_e):
            return None
        ev_pairs = []
        while zer_e:
            ev_pairs.append(("even2", pos_e.pop(0), zer_e.pop(0)))
        while len(pos_e) >= 2:
            a, b = pos_e.pop(0), pos_e.pop(0)
            if b[3] > 0 and a[3] == 0:
                a, b = b, a
            elif a[3] == b[3] and b[2] > 0 and a[2] == 0:
                a, b = b, a
            ev_pairs.append(("even2", a, b))
        ev_pairs.sort(key=lambda p: (1 if (p[1][3] > 0 or p[2][3] > 0) else 0))
        od_rem = sorted(odds, key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
        od_pairs = [("odd2", od_rem[i], od_rem[i + 1]) for i in range(0, len(od_rem), 2)]

        tot_ev2 = len(ev_pairs)
        if tot_ev2 % 2 == 1:
            if tot_ev2 >= 3:
                pre = od_pairs + ev_pairs[:-1]
                post = [ev_pairs[-1]]
            elif od_pairs:
                pre = od_pairs
                post = ev_pairs
            else:
                return None
        else:
            pre0 = [p for p in od_pairs + ev_pairs if p[1][3] == 0 and p[2][3] == 0]
            post_p = [p for p in od_pairs + ev_pairs if not (p[1][3] == 0 and p[2][3] == 0)]
            pre = pre0 + post_p
            post = []

        flat_steps = []
        for it in pre:
            if it[0] == "odd2":
                flat_steps.append(("odd", it[1]))
                flat_steps.append(("odd", it[2]))
            else:
                flat_steps.append(it)
        flat_steps.append(("odd", mid_odd))
        for it in post:
            if it[0] == "odd2":
                flat_steps.append(("odd", it[1]))
                flat_steps.append(("odd", it[2]))
            else:
                flat_steps.append(it)
        return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, sh_sorted, r_avail, flat_steps, by_kc=by_kc)

    if mode == "even_K_n_odd":
        if K != 4 or len(odds) != 3 or len(evens) != 1 or k_out > 0:
            return None
        h_ev = evens[0]
        if _h_len(h_ev) < 2:
            return None
        if first_tag is not None:
            if _h_len(first_tag) % 2 != 1:
                return None
            h_top = first_tag
            odds.remove(h_top)
        else:
            c_top = [t for t in odds if t[3] > 0] if any_pe_pos else list(odds)
            if not c_top:
                c_top = list(odds)
            h_top = c_top[-1]
            odds.remove(h_top)
        big_o = [t for t in odds if _h_len(t) >= 3]
        if not big_o:
            return None
        h_1 = big_o[0]
        odds.remove(h_1)
        h_tm1 = odds[0]
        if len(h_tm1[1]) == 0 and h_tm1[2] > 0:
            return None
        r_cands = [0] if r_avail == 0 else sorted({r_avail, max(0, r_avail - 1), 0})
        for r_exc in r_cands:
            n = 4 + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + r_exc
            tb = base.TransferBag(n)
            tb.step(n - 1, 4)
            hub_specs = [(n - 1, h_tm1), (1, h_1), (n - 2, h_ev), (n, h_top)]
            tb.step(1, _h_len(h_tm1))
            tb.step(n - 2, 1)
            tb.step(1, _h_len(h_ev))
            tb.step(n, _h_len(h_1) - 1)
            tb.step(2, _h_len(h_top))
            hmap = dict(hub_specs)
            res = _finish_excursion_and_stage2(tb, hmap, tagged, [1], [n, n - 1, n - 2], (), r_exc,
                                               2, n - 3, 1, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
        return None

    if inter_mode == 3 and mode == "odd_K":
        if K % 2 == 0 or len(evens) % 2 != 0 or not odds or first_tag is not None:
            return None
        long_odds = [t for t in odds if len(t[1]) > 0]
        sh_odds_in = [t for t in odds if len(t[1]) == 0]
        if not long_odds or (not sh_odds_in and not evens):
            return None
        first_odd = long_odds.pop(0)
        pos_e = [t for t in evens if _h_len(t) >= 2]
        zer_e = [t for t in evens if _h_len(t) == 0]
        if len(zer_e) > len(pos_e):
            return None
        ep = []
        while zer_e:
            ep.append(("even2", pos_e.pop(0), zer_e.pop(0)))
        while len(pos_e) >= 2:
            ep.append(("even2", pos_e.pop(0), pos_e.pop(0)))
        mixed_od2 = []
        while long_odds and sh_odds_in:
            mixed_od2.append(("odd2", long_odds.pop(0), sh_odds_in.pop(0)))
        rem_o = long_odds + sh_odds_in
        while len(rem_o) >= 2:
            mixed_od2.append(("odd2", rem_o.pop(0), rem_o.pop(0)))
        seq0 = [x for x in mixed_od2 if x[1][3] == 0 and x[2][3] == 0]
        ep0 = [x for x in ep if x[1][3] == 0 and x[2][3] == 0]
        seq1 = [x for x in mixed_od2 if not (x[1][3] == 0 and x[2][3] == 0)]
        ep1 = [x for x in ep if not (x[1][3] == 0 and x[2][3] == 0)]
        comb0 = []
        i1, i2 = 0, 0
        while i1 < len(seq0) or i2 < len(ep0):
            if i1 < len(seq0):
                comb0.append(seq0[i1])
                i1 += 1
            if i2 < len(ep0):
                comb0.append(ep0[i2])
                i2 += 1
        raw_seq = [("odd1", first_odd)] + comb0 + ep1 + seq1
        flat_steps = []
        for it in raw_seq:
            if it[0] == "odd1":
                flat_steps.append(("odd", it[1]))
            elif it[0] == "odd2":
                flat_steps.append(("odd", it[1]))
                flat_steps.append(("odd", it[2]))
            else:
                flat_steps.append(it)
        return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, sh_sorted, r_avail, flat_steps, by_kc=by_kc)

    if mode in ("even_M_odd_K", "even_M_even_K"):
        odds_sorted = sorted(odds, key=lambda t: (1 if t[3] > 0 else 0, _h_len(t)))
        evens_sorted = sorted(evens, key=lambda t: (1 if t[3] > 0 else 0, _h_len(t)))
        if mode == "even_M_odd_K":
            if K < 5 or K % 2 == 0 or len(odds) % 2 != 0 or len(evens) % 2 != 1 or first_tag is not None:
                return None
            return _materialize_even_M_odd_K(K, tagged, sh_sorted, r_avail, odds_sorted, evens_sorted, by_kc=by_kc)
        if K < 6 or K % 2 != 0 or len(odds) % 2 != 0 or len(odds) < 2 or len(evens) < 4 or first_tag is not None:
            return None
        return _materialize_even_M_even_K(K, tagged, sh_sorted, r_avail, odds_sorted, evens_sorted, by_kc=by_kc)

    return _run_core_v6(raw_hubs, outer_sh_sizes, r_avail, mode=mode, first_idx=first_idx, inter_mode=inter_mode, by_kc=by_kc)


def _run_core_v8(raw_hubs, outer_sh_sizes=(), r_avail=0, mode="odd_K", first_idx=None, inter_mode=0, by_kc=None):
    K = len(raw_hubs)
    if K < 3:
        return None
    tagged = [(uid, stars, pt, pe) for uid, (stars, pt, pe) in enumerate(raw_hubs)]
    any_pe_pos = any(t[3] > 0 for t in tagged)
    first_tag = tagged[first_idx] if first_idx is not None else None
    sh_odd = sorted(q for q in outer_sh_sizes if q % 2 == 1)
    sh_even = sorted(q for q in outer_sh_sizes if q % 2 == 0)
    if len(sh_odd) % 2 != 0:
        return None
    sh_sorted = sh_odd + sh_even
    k_out = len(sh_sorted)

    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]

    if mode == "even_K_1odd":
        if K < 6 or K % 2 != 0 or len(evens) < 5 or len(evens) % 2 != 1 or not odds:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if len(ev_pos) < 5:
            return None
        ev_pos_sorted = sorted(ev_pos, key=lambda t: (1 if t[3] > 0 else 0, 0 if len(t[1]) > 0 else 1, -len(t[1])))
        if first_tag is not None:
            if k_out > 0 or _h_len(first_tag) < 2 or _h_len(first_tag) % 2 != 0:
                return None
            e0 = first_tag
            ev_pos_sorted.remove(e0)
            e2, e1, e3, e4 = ev_pos_sorted[:4]
        else:
            e0, e2, e1, e3, e4 = ev_pos_sorted[:5]
        for eh in (e0, e1, e2, e3, e4):
            evens.remove(eh)

        cands_first = [t for t in odds if len(t[1]) > 0 and t[3] == 0] or [t for t in odds if t[3] == 0] or list(odds)
        if len(odds) + len(evens) == 1:
            first_odd = odds.pop(0)
            flat_steps = [("odd", first_odd)]
        else:
            first_odd = cands_first[0]
            odds.remove(first_odd)
            pos_e = sorted([t for t in evens if _h_len(t) >= 2], key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
            zer_e = sorted([t for t in evens if _h_len(t) == 0], key=lambda t: (1 if t[3] > 0 else 0,))
            if len(zer_e) > len(pos_e):
                return None
            ev_pairs = []
            while zer_e:
                ev_pairs.append(("even2", pos_e.pop(0), zer_e.pop(0)))
            while len(pos_e) >= 2:
                a, b = pos_e.pop(0), pos_e.pop(0)
                if b[3] > 0 and a[3] == 0:
                    a, b = b, a
                ev_pairs.append(("even2", a, b))
            ev_pairs.sort(key=lambda p: (1 if (p[1][3] > 0 or p[2][3] > 0) else 0,))
            od_rem = sorted(odds, key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
            od_pairs = [("odd2", od_rem[i], od_rem[i + 1]) for i in range(0, len(od_rem), 2)]
            seq0 = [x for x in od_pairs + ev_pairs if x[1][3] == 0 and x[2][3] == 0]
            seq1 = [x for x in od_pairs + ev_pairs if not (x[1][3] == 0 and x[2][3] == 0)]
            flat_steps = [("odd", first_odd)]
            for it in seq0 + seq1:
                if it[0] == "odd2":
                    flat_steps.append(("odd", it[1]))
                    flat_steps.append(("odd", it[2]))
                else:
                    flat_steps.append(it)
            flat_steps = _orient_flat_steps_for_r0(flat_steps, any_pe_pos)

        q = K // 2
        r_cands = [0] if (not sh_sorted and r_avail == 0) else sorted(
            {x for x in (r_avail, max(0, r_avail - 1), 0) if 0 <= x <= r_avail}, reverse=bool(sh_sorted)
        )
        for r_exc in r_cands:
            n = K + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
            top = n - k_out
            tb = base.TransferBag(n)
            tb.step(top - 1, K + k_out)
            W0_side = [top - q - 1, q]
            hub_specs = [(top, e0), (1, e1), (top - 1, e2), (top - 2, e3), (2, e4)]
            tb.step(1, 1)
            tb.step(top, 1)
            tb.step(1, _h_len(e0))
            tb.step(top - 1, _h_len(e1) - 1)
            tb.step(2, _h_len(e2) - 1)
            tb.step(top - 2, 1)
            tb.step(2, _h_len(e3))
            tb.step(top - 3, _h_len(e4) - 1)
            unused = [[top - 3 - i for i in range(q - 2)], [3 + i for i in range(q - 3)]]
            s = 0
            for idx, item in enumerate(flat_steps):
                is_last = (idx == len(flat_steps) - 1)
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(W0_side[1 - s] if is_last else unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            hmap = dict(hub_specs)
            lo_hubs = [q - 1 - i for i in range(q - 1)]
            hi_hubs = [top - q + i for i in range(q + 1)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               q, top - q - 1, s, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail - r_exc)
        return None

    if mode == "even_K_rskip1_odd_ev2":
        if r_avail < 1 or K < 4 or K % 2 != 0 or len(evens) % 2 != 1 or not odds or first_tag is not None:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if not ev_pos:
            return None
        cands_ol = [t for t in odds if t[3] > 0] if any_pe_pos else []
        if not cands_ol:
            cands_ol = sorted(odds, key=lambda t: (len(t[1]), -t[2]))
        h_odd_last = cands_ol[-1]
        odds.remove(h_odd_last)
        ev_pos_rem = sorted([t for t in evens if _h_len(t) >= 2], key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
        h_even_last = ev_pos_rem[-1]
        evens.remove(h_even_last)

        pos_e = sorted([t for t in evens if _h_len(t) >= 2], key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
        zer_e = sorted([t for t in evens if _h_len(t) == 0], key=lambda t: (1 if t[3] > 0 else 0,))
        if len(zer_e) > len(pos_e):
            return None
        ev_pairs = []
        while zer_e:
            ev_pairs.append(("even2", pos_e.pop(0), zer_e.pop(0)))
        while len(pos_e) >= 2:
            a, b = pos_e.pop(0), pos_e.pop(0)
            if b[3] > 0 and a[3] == 0:
                a, b = b, a
            ev_pairs.append(("even2", a, b))
        if len(ev_pairs) % 2 != 1:
            return None
        od_rem = sorted(odds, key=lambda t: (1 if t[3] > 0 else 0, -len(t[1])))
        od_pairs = [("odd2", od_rem[i], od_rem[i + 1]) for i in range(0, len(od_rem), 2)]
        seq0 = [x for x in od_pairs + ev_pairs if x[1][3] == 0 and x[2][3] == 0]
        seq1 = [x for x in od_pairs + ev_pairs if not (x[1][3] == 0 and x[2][3] == 0)]
        flat_steps = []
        for it in seq0 + seq1:
            if it[0] == "odd2":
                flat_steps.append(("odd", it[1]))
                flat_steps.append(("odd", it[2]))
            else:
                flat_steps.append(it)

        q = K // 2
        r_rem_avail = r_avail - 1
        r_cands = [0] if (not sh_sorted and r_rem_avail == 0) else sorted(
            {x for x in (r_rem_avail, max(0, r_rem_avail - 1), 0) if 0 <= x <= r_rem_avail}, reverse=bool(sh_sorted)
        )
        for r_exc in r_cands:
            n = (K + 1) + k_out + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged) + sum(sh_sorted) + r_exc
            top = n - k_out
            tb = base.TransferBag(n)
            tb.step(top, K + 1 + k_out)
            unused = [[top - i for i in range(q - 1)], [1 + i for i in range(q - 1)] + [q]]
            s = 0
            hub_specs = []
            for item in flat_steps:
                if item[0] == "odd":
                    _, h = item
                    x = unused[s].pop(0)
                    hub_specs.append((x, h))
                    tb.step(unused[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = item
                    x = unused[s].pop(0)
                    y = unused[1 - s].pop(0)
                    hub_specs.append((x, h1))
                    hub_specs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(unused[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
            if s != 1 or unused[0] or unused[1] != [q]:
                continue
            hub_specs.append((q, h_even_last))
            tb.step(top - q, _h_len(h_even_last))
            hub_specs.append((top - q, h_odd_last))
            tb.step(q + 1, _h_len(h_odd_last))
            hmap = dict(hub_specs)
            lo_hubs = [q - i for i in range(q)]
            hi_hubs = [top - q] + [top - q + 2 + i for i in range(q - 1)]
            res = _finish_excursion_and_stage2(tb, hmap, tagged, lo_hubs, hi_hubs, sh_sorted, r_exc,
                                               q + 1, top - q - 1, 1, even_M=False, by_kc=by_kc)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_rem_avail - r_exc)
        return None

    return _run_core_v7(raw_hubs, outer_sh_sizes, r_avail, mode=mode, first_idx=first_idx, inter_mode=inter_mode, by_kc=by_kc)


def _gen_hub_splits_v8(bs, r_avail=0, allow_odd_pe=False):
    longs = [b for b in bs if any(b)]
    shs = sorted(len(b) for b in bs if not any(b))
    configs = []
    seen = set()

    long_variants = []
    for foz in (0, 1):
        rl = []
        forced = 0
        for b in longs:
            stars = tuple(sorted(x for x in b if x > 0))
            p = b.count(0)
            if forced < foz and p >= 2:
                rl.append((stars, p, 0))
                forced += 1
            else:
                pt = p % 2
                rl.append((stars, pt, p - pt))
        long_variants.append(rl)

    if allow_odd_pe:
        odd_p3_idxs = [idx for idx, b in enumerate(longs) if b.count(0) >= 3 and b.count(0) % 2 == 1]
        for take in sorted({len(odd_p3_idxs) - (len(odd_p3_idxs) % 4), len(odd_p3_idxs) - (len(odd_p3_idxs) % 2), 4, 2}, reverse=True):
            if 2 <= take <= len(odd_p3_idxs):
                chosen = set(odd_p3_idxs[:take])
                rl = []
                for idx, b in enumerate(longs):
                    stars = tuple(sorted(x for x in b if x > 0))
                    p = b.count(0)
                    if idx in chosen:
                        rl.append((stars, 0, p))
                    else:
                        pt = p % 2
                        rl.append((stars, pt, p - pt))
                long_variants.append(rl)

    sh_odds = [q for q in shs if q % 2 == 1]
    sh_evens = [q for q in shs if q % 2 == 0]
    for rl in long_variants:
        n_ev_pos_l = sum(1 for st, pt, _ in rl if (len(st) + pt) % 2 == 0 and (len(st) + pt) >= 2)
        if shs:
            odd_splits = [([((), 1, q - 1) for q in sh_odds], [])]
            if len(sh_odds) % 2 == 0:
                odd_splits.append(([], sh_odds))
                if len(sh_odds) >= 2:
                    odd_splits.append(([((), 1, sh_odds[-1] - 1), ((), 1, sh_odds[-2] - 1)], sh_odds[:-2]))
            else:
                odd_splits.append(([((), 1, sh_odds[0] - 1)], sh_odds[1:]))
                if len(sh_odds) >= 3:
                    odd_splits.append(([((), 1, sh_odds[-1] - 1)], sh_odds[:-1]))
            for o_in, o_out in odd_splits:
                need_in = max(0, len(sh_evens) - max(0, r_avail // 2))
                cands_m = {0, 1, min(len(sh_evens), n_ev_pos_l), min(len(sh_evens), n_ev_pos_l, need_in), min(len(sh_evens), n_ev_pos_l, need_in + 1)}
                for m_in in sorted(cands_m):
                    if 0 <= m_in <= min(len(sh_evens), n_ev_pos_l):
                        ev_desc = sorted(sh_evens, reverse=True)
                        sh_in = o_in + [((), 0, q) for q in ev_desc[:m_in]]
                        sh_out = o_out + ev_desc[m_in:]
                        if sum(1 for q in sh_out if q % 2 == 1) % 2 == 0:
                            key = (tuple(rl), tuple(sh_in), tuple(sorted(sh_out)))
                            if key not in seen:
                                seen.add(key)
                                configs.append((tuple(list(rl) + list(sh_in)), tuple(sorted(sh_out))))
        for sh_mode in (0, 1, 2):
            sh_in = []
            for q in shs:
                if sh_mode == 0:
                    sh_in.append(((), 1, q - 1) if q % 2 == 1 else ((), 0, q))
                elif sh_mode == 1:
                    sh_in.append(((), 1, q - 1) if q % 2 == 1 else ((), 2, q - 2))
                else:
                    sh_in.append(((), q, 0))
            key = (tuple(rl), tuple(sh_in), ())
            if key not in seen:
                seen.add(key)
                configs.append((tuple(list(rl) + sh_in), ()))
    return configs


def _try_core_all_v8(bs, r_avail, first_b_for_lift=None, by_kc=None):
    tried = set()
    for allow_odd in (False, True):
        for raw, sh_out in _gen_hub_splits_v8(bs, r_avail=r_avail, allow_odd_pe=allow_odd):
            if first_b_for_lift is not None and sh_out:
                continue
            K = len(raw)
            if K < 3:
                continue
            n_odds = sum(1 for st, pt, _ in raw if (len(st) + pt) % 2 == 1)
            n_evens = K - n_odds
            if K % 2 == 1:
                modes = ("odd_K", "odd_K_mid", "odd_K_last") if (n_odds % 2 == 1) else ("even_M_odd_K",)
            else:
                if n_odds % 2 == 1:
                    mlst = ["even_K"]
                    if n_evens >= 5:
                        mlst.append("even_K_1odd")
                    if K == 4 and n_odds == 3 and not sh_out:
                        mlst.append("even_K_n_odd")
                    if r_avail >= 1:
                        mlst.extend(["even_K_rskip1", "even_K_rskip1_odd_ev2"])
                    modes = tuple(mlst)
                else:
                    modes = ("even_M_even_K",) if K >= 6 else ()
            if not modes:
                continue
            f_idx = 0 if first_b_for_lift is not None else None
            for inter in (0, 2, 1, 3):
                for md in modes:
                    if inter == 3 and md != "odd_K":
                        continue
                    if f_idx is not None and md not in ("odd_K", "even_K", "even_K_1odd", "even_K_n_odd"):
                        continue
                    if inter > 0 and md in ("odd_K_mid", "even_K_1odd", "even_K_n_odd", "even_K_rskip1_odd_ev2", "even_M_odd_K", "even_M_even_K"):
                        continue
                    ckey = (raw, sh_out, r_avail, md, f_idx, inter)
                    if ckey in tried:
                        continue
                    tried.add(ckey)
                    res = _run_core_v8(raw, sh_out, r_avail, mode=md, first_idx=f_idx, inter_mode=inter, by_kc=by_kc)
                    if res is not None:
                        return res
    return None


def _try_core_for_lift_v8(sub_bs, r_exact_needed, by_kc=None):
    tried = set()
    for allow_odd in (False, True):
        for raw, sh_out in _gen_hub_splits_v8(sub_bs, r_avail=r_exact_needed, allow_odd_pe=allow_odd):
            if sh_out:
                continue
            K = len(raw)
            if K < 3:
                continue
            n_odds = sum(1 for st, pt, _ in raw if (len(st) + pt) % 2 == 1)
            if n_odds % 2 != 1:
                continue
            modes = ("odd_K",) if (K % 2 == 1) else ("even_K", "even_K_1odd", "even_K_n_odd")
            for inter in (0, 2, 1):
                for md in modes:
                    if inter > 0 and md in ("even_K_1odd", "even_K_n_odd"):
                        continue
                    ckey = (raw, md, inter)
                    if ckey in tried:
                        continue
                    tried.add(ckey)
                    res = _run_core_v8(raw, (), r_exact_needed, mode=md, first_idx=0, inter_mode=inter, by_kc=by_kc)
                    if res is not None:
                        g = res[0]
                        if r_exact_needed == 0 or len(g[len(g) - 1]) >= 2:
                            return res
    return None


def _try_v8(bs, r, by_kc, try_existing_outer=True):
    ext = _ext()
    if try_existing_outer:
        seen_w = set()
        for i, b in enumerate(bs):
            if b in seen_w:
                continue
            seen_w.add(b)
            stars = [x for x in b if x > 0]
            if len(stars) <= 1:
                ec = _existing_extreme_core(bs[:i] + bs[i + 1:])
                if ec is not None:
                    return base._apply_general_alpha_wrapping(ec[0], b.count(0), sum(stars), r)

    ones_idxs = [i for i, b in enumerate(bs) if b == (1,)]
    if ones_idxs:
        i1 = ones_idxs[0]
        rem1 = bs[:i1] + bs[i1 + 1:]
        seen_c2 = set()
        for j, b2 in enumerate(rem1):
            if b2 in seen_c2:
                continue
            seen_c2.add(b2)
            st2 = [x for x in b2 if x > 0]
            p2 = b2.count(0)
            if len(st2) == 1 and (p2 == 0 or st2[0] == 1):
                oa = _outer_two_caterpillars_s1_1(st2[0], p2)
                if oa is not None:
                    rem2 = rem1[:j] + rem1[j + 1:]
                    ec = _existing_extreme_core(rem2) if try_existing_outer else None
                    if ec is None and sum(1 for x in rem2 if any(x)) >= 3:
                        ec = _try_core_all_v8(rem2, 0, by_kc=by_kc)
                    if ec is not None:
                        return _graft_outer_alpha(ec[0], oa[0], oa[1], oa[2], r)

    res = _try_core_all_v8(bs, r, by_kc=by_kc)
    if res is not None:
        return res

    seen_w = set()
    for i, b in enumerate(bs):
        if b in seen_w:
            continue
        seen_w.add(b)
        stars = [x for x in b if x > 0]
        if len(stars) <= 1:
            res = _try_core_all_v8(bs[:i] + bs[i + 1:], r, by_kc=by_kc)
            if res is not None:
                return base._apply_general_alpha_wrapping(res[0], b.count(0), sum(stars), 0)
            if r > 0:
                res0 = _try_core_all_v8(bs[:i] + bs[i + 1:], 0, by_kc=by_kc)
                if res0 is not None:
                    return base._apply_general_alpha_wrapping(res0[0], b.count(0), sum(stars), r)

    sh_idxs = [i for i, b in enumerate(bs) if not any(b)]
    if sh_idxs:
        seen_sh = set()
        for i_sh in sh_idxs:
            t_sh = len(bs[i_sh])
            if t_sh in seen_sh:
                continue
            seen_sh.add(t_sh)
            rem1 = bs[:i_sh] + bs[i_sh + 1:]
            seen_cat = set()
            for j, b2 in enumerate(rem1):
                if b2 in seen_cat or not any(b2):
                    continue
                seen_cat.add(b2)
                st2 = [x for x in b2 if x > 0]
                p2 = b2.count(0)
                if len(st2) == 1 and (st2[0] == t_sh or (p2 == 0 and st2[0] >= t_sh)):
                    l_c, h_c, ed_xy = alpha_rows._outside("single", [t_sh], st2, p2)
                    rem2 = rem1[:j] + rem1[j + 1:]
                    if sum(1 for x in rem2 if any(x)) >= 3:
                        core_res = _try_core_all_v8(rem2, 0, by_kc=by_kc)
                        if core_res is not None:
                            return _graft_outer_alpha(core_res[0], l_c, h_c, ed_xy, r)

    seen_l = set()
    for i, b in enumerate(bs):
        if b in seen_l or not any(x > 0 for x in b):
            continue
        seen_l.add(b)
        p = b.count(0)
        pos = [x for x in b if x > 0]
        types = {x % 2: x for x in pos}
        for s_del in [0] + list(types.values()):
            rem_pos = pos.copy()
            if s_del:
                rem_pos.remove(s_del)
            if not rem_pos:
                continue
            p_keeps = sorted({k for k in (p, p - 1, p - 2, 2, 1, 0) if 0 <= k <= p}, reverse=True)
            for p_keep in p_keeps:
                if not s_del and p_keep == p:
                    continue
                b_red = tuple(sorted(rem_pos)) + (0,) * p_keep
                sub_bs = [b_red] + bs[:i] + bs[i + 1:]
                res = _try_core_for_lift_v8(sub_bs, r, by_kc=by_kc)
                if res is not None:
                    return ext._lift(res[0], p - p_keep, s_del)
    return None


def _kind_tag(st, pt):
    if len(st) == 0:
        return "SH"
    has_od = any(x % 2 == 1 for x in st)
    has_ev = any(x % 2 == 0 for x in st)
    if has_od and not has_ev and pt == 0:
        return "PO"
    if not has_od:
        return "PE"
    if pt > 0 and max(x for x in st if x % 2 == 1) < 3:
        return "WEAK"
    return "MX"


def _run_even_M_K4(raw_hubs, r_avail=0):
    if len(raw_hubs) != 4:
        return None
    tagged = [(uid, st, pt, pe) for uid, (st, pt, pe) in enumerate(raw_hubs)]
    odds = [t for t in tagged if _h_len(t) % 2 == 1 and _h_len(t) >= 3]
    evens = [t for t in tagged if _h_len(t) % 2 == 0 and _h_len(t) >= 2]
    if len(odds) != 2 or len(evens) != 2:
        return None
    for o1, o2 in ((odds[0], odds[1]), (odds[1], odds[0])):
        for e1, e2 in ((evens[0], evens[1]), (evens[1], evens[0])):
            n = 4 + sum(_h_len(t) + sum(t[1]) + t[3] for t in tagged)
            tb = base.TransferBag(n)
            tb.step(n - 1, 4)
            hub_specs = [(n - 1, o1), (1, o2), (n, e1), (n - 2, e2)]
            tb.step(1, 1)
            tb.step(n, 1)
            tb.step(1, _h_len(e1))
            tb.step(n - 1, 1)
            tb.step(1, _h_len(o1) - 1)
            tb.step(n - 2, _h_len(o2) - 2)
            tb.step(3, _h_len(e2))
            res = _finish_excursion_and_stage2(tb, dict(hub_specs), tagged, [1], [n - 2, n - 1, n],
                                               (), 0, 2, n - 3, 1, even_M=True)
            if res is not None:
                return base._apply_free_leaf_peeling(res[0], r_avail)
    return None


def _pair_odds_sandwich(pool):
    bad = [t for t in pool if _kind_tag(t[1], t[2]) in ("PE", "WEAK")]
    mx = [t for t in pool if _kind_tag(t[1], t[2]) == "MX"]
    po = [t for t in pool if _kind_tag(t[1], t[2]) == "PO"]
    sho = [t for t in pool if _kind_tag(t[1], t[2]) == "SH"]
    out = []
    while bad and mx:
        out.append(("odd2", mx.pop(0), bad.pop(0)))
    while len(po) >= 2:
        out.append(("odd2", po.pop(0), po.pop(0)))
    rem = po + mx + bad + sho
    for i in range(0, len(rem), 2):
        out.append(("odd2", rem[i], rem[i + 1]))
    return out


def _pair_ev_sandwich(pool):
    pos = [t for t in pool if _h_len(t) >= 2]
    zer = [t for t in pool if _h_len(t) == 0]
    if len(zer) > len(pos):
        return None
    out = []
    bad = [t for t in pos if _kind_tag(t[1], t[2]) in ("PE", "WEAK")]
    mx = [t for t in pos if _kind_tag(t[1], t[2]) == "MX"]
    po = [t for t in pos if _kind_tag(t[1], t[2]) == "PO"]
    sh_ev = [t for t in pos if _kind_tag(t[1], t[2]) == "SH"]
    while bad and zer:
        out.append(("even2", bad.pop(0), zer.pop(0)))
    while bad and mx:
        out.append(("even2", mx.pop(0), bad.pop(0)))
    while len(po) >= 2 and (len(mx) + len(po) + len(bad) + len(sh_ev) - 2) >= len(zer):
        out.append(("even2", po.pop(0), po.pop(0)))
    rem_pos = po + mx + bad + sh_ev
    while zer:
        out.append(("even2", rem_pos.pop(0), zer.pop(0)))
    while len(rem_pos) >= 2:
        out.append(("even2", rem_pos.pop(0), rem_pos.pop(0)))
    return out


def _sort_tier_sandwich(pairs):
    pw, mx, po, sh = [], [], [], []
    for p in pairs:
        ks = {_kind_tag(p[1][1], p[1][2]), _kind_tag(p[2][1], p[2][2])}
        if "SH" in ks:
            sh.append(p)
        elif "PE" in ks or "WEAK" in ks:
            pw.append(p)
        elif "PO" in ks:
            po.append(p)
        else:
            mx.append(p)
    mx_tail = [mx.pop(-1)] if len(mx) >= 2 else []
    out = []
    while pw and mx:
        out.append(mx.pop(0))
        out.append(pw.pop(0))
    if mx:
        out.append(mx.pop(0))
    out.extend(po)
    out.extend(mx)
    out.extend(pw)
    out.extend(mx_tail)
    out.extend(sh)
    return out


def _run_sandwich_odd_K(raw_hubs, outer_sh_sizes=(), r_avail=0):
    K = len(raw_hubs)
    if K < 3 or K % 2 == 0:
        return None
    sh_odd = sorted(q for q in outer_sh_sizes if q % 2 == 1)
    sh_even = sorted(q for q in outer_sh_sizes if q % 2 == 0)
    if len(sh_odd) % 2 != 0:
        return None
    sh_sorted = sh_odd + sh_even
    tagged = [(i, st, pt, pe) for i, (st, pt, pe) in enumerate(raw_hubs)]
    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]
    if len(evens) % 2 != 0 or not odds:
        return None
    cands_f0 = (
        [t for t in odds if t[3] == 0 and _kind_tag(t[1], t[2]) == "MX"]
        or [t for t in odds if t[3] == 0 and _kind_tag(t[1], t[2]) == "PO"]
        or [t for t in odds if len(t[1]) > 0 and _kind_tag(t[1], t[2]) in ("MX", "PO")]
        or [t for t in odds if len(t[1]) > 0]
    )
    if not cands_f0:
        return None
    f0 = cands_f0[0]
    odds.remove(f0)
    od0 = [t for t in odds if t[3] == 0]
    od1 = [t for t in odds if t[3] > 0]
    ev0 = [t for t in evens if t[3] == 0]
    ev1 = [t for t in evens if t[3] > 0]

    strad = []
    if len(od0) % 2 == 1:
        if not od1:
            return None
        a0 = next((x for x in od0 if _kind_tag(x[1], x[2]) == "MX"), od0[-1])
        od0.remove(a0)
        m1 = next((x for x in od1 if _kind_tag(x[1], x[2]) == "MX"), od1[0])
        od1.remove(m1)
        strad.append(("odd2", a0, m1))
    if len(ev0) % 2 == 1:
        if not ev1:
            return None
        e0_l = next((x for x in ev0 if _kind_tag(x[1], x[2]) == "MX" and _h_len(x) >= 2), ev0[-1])
        ev0.remove(e0_l)
        if _h_len(e0_l) >= 2:
            e1_m = next((x for x in ev1 if _kind_tag(x[1], x[2]) == "MX" and _h_len(x) >= 2), ev1[0])
            ev1.remove(e1_m)
            strad.append(("even2", e0_l, e1_m))
        else:
            e1_pos = [x for x in ev1 if _h_len(x) >= 2]
            if not e1_pos:
                return None
            e1_m = next((x for x in e1_pos if _kind_tag(x[1], x[2]) == "MX"), e1_pos[0])
            ev1.remove(e1_m)
            strad.append(("even2", e1_m, e0_l))

    ep0 = _pair_ev_sandwich(ev0)
    ep1 = _pair_ev_sandwich(ev1)
    if ep0 is None or ep1 is None:
        return None
    pure0 = _sort_tier_sandwich(ep0 + _pair_odds_sandwich(od0))
    pure1 = _sort_tier_sandwich(ep1 + _pair_odds_sandwich(od1))
    tot_ev2 = sum(1 for it in pure0 + strad + pure1 if it[0] == "even2")
    s_final = (1 + tot_ev2) % 2
    fs = [("odd", f0)]
    s_sim = 1
    for it in pure0 + strad + pure1:
        if it[0] == "odd2":
            a, b = it[1], it[2]
            if a[3] == 0 and b[3] > 0 and s_sim != s_final:
                a, b = b, a
            elif b[3] == 0 and a[3] > 0 and s_sim == s_final:
                a, b = b, a
            fs.extend([("odd", a), ("odd", b)])
        else:
            _, a, b = it
            if a[3] == 0 and b[3] > 0 and _h_len(b) >= 2 and s_sim != s_final:
                a, b = b, a
            elif b[3] == 0 and a[3] > 0 and _h_len(b) >= 2 and s_sim == s_final:
                a, b = b, a
            fs.append(("even2", a, b))
            s_sim = 1 - s_sim
    return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, sh_sorted, r_avail, fs)


def _try_core_pure_odd_bridge(sub_bs):
    arms = []
    by_q = {}
    uid = 0
    for b in sub_bs:
        if any(b):
            arms.append((uid, tuple(sorted(x for x in b if x > 0)), 1, 0))
        else:
            by_q.setdefault(len(b), []).append((uid, (), len(b), 0))
        uid += 1
    K = uid
    sh_evens_all = [x for q, lst in sorted(by_q.items()) if q % 2 == 0 for x in lst]
    if K % 2 != 1 or len(sh_evens_all) % 2 != 0 or not arms:
        return None
    s1 = list(by_q.get(1, []))
    s2 = list(by_q.get(2, []))
    s3 = list(by_q.get(3, []))
    s4 = list(by_q.get(4, []))
    other_od = [x for q, lst in sorted(by_q.items()) if q % 2 == 1 and q not in (1, 3) for x in lst]
    other_ev = [x for q, lst in sorted(by_q.items()) if q % 2 == 0 and q not in (2, 4) for x in lst]

    fs = [("odd", arms.pop(0))]
    while arms and s3:
        fs.extend([("odd", s3.pop(0)), ("odd", arms.pop(0))])
    while len(arms) >= 2 and len(s1) >= 2:
        fs.extend([("odd", s1.pop(0)), ("odd", s1.pop(0)), ("odd", arms.pop(0)), ("odd", arms.pop(0))])
    while len(arms) >= 2 and s2 and s4:
        fs.append(("even2", s2.pop(0), s4.pop(0)))
        fs.extend([("odd", arms.pop(0)), ("odd", arms.pop(0))])
    while len(arms) >= 2:
        fs.extend([("odd", arms.pop(0)), ("odd", arms.pop(0))])
    rem_odds = arms + s1 + s3 + other_od
    if len(rem_odds) % 2 != 0:
        return None
    fs.extend(("odd", x) for x in rem_odds)
    rem_evs = s2 + s4 + other_ev
    for i in range(0, len(rem_evs), 2):
        fs.append(("even2", rem_evs[i], rem_evs[i + 1]))
    tagged = [x[1] for x in fs if x[0] == "odd"] + [h for x in fs if x[0] == "even2" for h in (x[1], x[2])]
    return _materialize_stage1_odd_or_even("odd_K", K, K // 2, tagged, [], 0, fs)


def _run_pure_odd_zero_bridge(bs, r_avail):
    longs = [tuple(sorted(x for x in b if x > 0)) for b in bs if any(b)]
    long_ps = [b.count(0) for b in bs if any(b)]
    if len(longs) < 3 or not all(p == 1 for p in long_ps):
        return None
    if not all(all(x % 2 == 1 for x in st) and any(x >= 3 for x in st) for st in longs):
        return None
    shs = sorted(len(b) for b in bs if not any(b))
    if not shs:
        return None
    res0 = _try_core_pure_odd_bridge(bs)
    if res0 is not None:
        return base._apply_free_leaf_peeling(res0[0], r_avail)
    seen_q = set()
    for i, b in enumerate(bs):
        if not any(b) and len(b) not in seen_q:
            seen_q.add(len(b))
            res_w = _try_core_pure_odd_bridge(bs[:i] + bs[i + 1:])
            if res_w is not None:
                return base._apply_general_alpha_wrapping(res_w[0], len(b), 0, r_avail)
    return None


def _pair_ev_ze(pool):
    pos = [t for t in pool if _h_len(t) >= 2]
    zer = [t for t in pool if _h_len(t) == 0]
    if len(zer) > len(pos):
        return None
    out = []
    while zer:
        out.append(("even2", pos.pop(0), zer.pop(-1)))
    while len(pos) >= 2:
        a, b = pos.pop(0), pos.pop(0)
        if (len(a[1]) > 0 and len(b[1]) == 0) or (b[2] > a[2] and len(b[1]) == 0):
            a, b = b, a
        out.append(("even2", a, b))
    return out


def _run_core_ze(raw_hubs, mode, inter=0):
    if inter == 2:
        return _run_core_v8(raw_hubs, (), 0, mode=mode, inter_mode=2)
    K = len(raw_hubs)
    if K < 3:
        return None
    tagged = [(uid, st, pt, pe) for uid, (st, pt, pe) in enumerate(raw_hubs)]
    tagged.sort(key=lambda t: (1 if len(t[1]) == 0 else 0, 1 if t[2] > 0 else 0, -len(t[1])))
    odds = [t for t in tagged if _h_len(t) % 2 == 1]
    evens = [t for t in tagged if _h_len(t) % 2 == 0]
    q = K // 2

    if mode == "odd_K":
        if K % 2 == 0 or len(evens) % 2 != 0 or not odds:
            return None
        c0 = [t for t in odds if len(t[1]) > 0]
        if not c0:
            return None
        f0 = c0[0]
        odds.remove(f0)
        ep = _pair_ev_ze(evens)
        if ep is None:
            return None
        od_p = [("odd2", odds[i], odds[i + 1]) for i in range(0, len(odds), 2)]
        items = sorted(od_p + ep, key=lambda it: (1 if len(it[1][1]) == 0 else 0) + (1 if len(it[2][1]) == 0 else 0))
        fs = [("odd", f0)]
        for it in items:
            if it[0] == "odd2":
                fs.extend([("odd", it[1]), ("odd", it[2])])
            else:
                fs.append(it)
        return _materialize_stage1_odd_or_even("odd_K", K, q, tagged, [], 0, fs)

    if mode == "even_K_1odd":
        if K < 6 or K % 2 != 0 or len(odds) % 2 != 1 or len(evens) < 5:
            return None
        ev_pos = [t for t in evens if _h_len(t) >= 2]
        if len(ev_pos) < 5:
            return None
        ev_pos.sort(key=lambda t: (1 if len(t[1]) == 0 else 0, t[2]))
        e0, e1, e2, e3, e4 = ev_pos[:5]
        for x in (e0, e1, e2, e3, e4):
            evens.remove(x)
        ep = _pair_ev_ze(evens)
        if ep is None:
            return None
        n = K + sum(_h_len(t) + sum(t[1]) for t in tagged)
        tb = base.TransferBag(n)
        tb.step(n - 1, K)
        hs = [(n, e0), (n - 1, e1), (1, e2), (2, e3), (n - 2, e4)]
        tb.step(1, 1)
        tb.step(n, 1)
        tb.step(1, _h_len(e0))
        tb.step(n - 1, _h_len(e2) - 1)
        tb.step(2, _h_len(e1) - 1)
        tb.step(n - 2, 1)
        tb.step(2, _h_len(e4))
        W0s = [n - q - 1, q]
        if K == 6:
            o_last = odds[0]
            hs.append((n - 3, o_last))
            tb.step(n - 3, _h_len(e3) - 1)
            tb.step(W0s[1], _h_len(o_last))
            s = 1
        else:
            tb.step(n - 3, _h_len(e3) - 1)
            un = [[n - 3 - i for i in range(q - 2)], [3 + i for i in range(q - 3)]]
            s = 0
            if len(ep) % 2 == 0:
                o_last = odds.pop(-1)
                od_p = [("odd2", odds[i], odds[i + 1]) for i in range(0, len(odds), 2)]
                items = sorted(od_p + ep, key=lambda it: (1 if len(it[1][1]) == 0 else 0) + (1 if len(it[2][1]) == 0 else 0))
                fs = []
                for it in items:
                    if it[0] == "odd2":
                        fs.extend([("odd", it[1]), ("odd", it[2])])
                    else:
                        fs.append(it)
                fs.append(("odd", o_last))
            else:
                o_first = odds.pop(0)
                od_p = [("odd2", odds[i], odds[i + 1]) for i in range(0, len(odds), 2)]
                items = sorted(od_p + ep, key=lambda it: (1 if len(it[1][1]) == 0 else 0) + (1 if len(it[2][1]) == 0 else 0))
                fs = [("odd", o_first)]
                for it in items:
                    if it[0] == "odd2":
                        fs.extend([("odd", it[1]), ("odd", it[2])])
                    else:
                        fs.append(it)
            for idx, it in enumerate(fs):
                il = (idx == len(fs) - 1)
                if it[0] == "odd":
                    _, h = it
                    x = un[s].pop(0)
                    hs.append((x, h))
                    tb.step(W0s[1 - s] if il else un[1 - s][0], _h_len(h))
                    s = 1 - s
                else:
                    _, h1, h2 = it
                    x = un[s].pop(0)
                    y = un[1 - s].pop(0)
                    hs.append((x, h1))
                    hs.append((y, h2))
                    tb.step(y, 1)
                    tb.step(x, _h_len(h2))
                    tb.step(W0s[1 - s] if il else un[1 - s][0], _h_len(h1) - 1)
                    s = 1 - s
        return _finish_excursion_and_stage2(tb, dict(hs), tagged, [q - 1 - i for i in range(q - 1)],
                                            [n - q + i for i in range(q + 1)], (), 0, q, n - q - 1, s, even_M=False)
    return None


def _run_zero_exc_or_5ev(bs, r_avail):
    if sum(b.count(0) for b in bs if any(b)) > 120:
        return None
    cands = [(None, bs)]
    seen_b = set()
    for i, b in enumerate(bs):
        if b not in seen_b and sum(1 for x in b if x > 0) <= 1:
            seen_b.add(b)
            cands.append((b, bs[:i] + bs[i + 1:]))
    for w_b, sub in cands:
        raw_z = [(tuple(sorted(x for x in b if x > 0)), b.count(0), 0) for b in sub]
        for inter in (0, 2):
            for md in ("odd_K", "even_K_1odd"):
                res = _run_core_ze(raw_z, md, inter=inter)
                if res is not None:
                    if w_b is None:
                        return base._apply_free_leaf_peeling(res[0], r_avail)
                    return base._apply_general_alpha_wrapping(res[0], w_b.count(0), sum(x for x in w_b if x > 0), r_avail)

    sh_idxs = [i for i, b in enumerate(bs) if not any(b)]
    seen_sh = set()
    for i_sh in sh_idxs:
        t_sh = len(bs[i_sh])
        if t_sh in seen_sh:
            continue
        seen_sh.add(t_sh)
        rem1 = bs[:i_sh] + bs[i_sh + 1:]
        seen_cat = set()
        for j, b2 in enumerate(rem1):
            if b2 in seen_cat or not any(b2):
                continue
            seen_cat.add(b2)
            st2 = [x for x in b2 if x > 0]
            p2 = b2.count(0)
            if len(st2) == 1 and (st2[0] == t_sh or (p2 == 0 and st2[0] >= t_sh)):
                rem2 = rem1[:j] + rem1[j + 1:]
                if sum(1 for x in rem2 if any(x)) >= 3:
                    raw_z2 = [(tuple(sorted(x for x in b if x > 0)), b.count(0), 0) for b in rem2]
                    for inter in (0, 2):
                        for md in ("odd_K", "even_K_1odd"):
                            core_res = _run_core_ze(raw_z2, md, inter=inter)
                            if core_res is not None:
                                l_c, h_c, ed_xy = alpha_rows._outside("single", [t_sh], st2, p2)
                                return _graft_outer_alpha(core_res[0], l_c, h_c, ed_xy, r_avail)
    return None


def _try_center_as_tape_owner(bs, r):
    longs = [b for b in bs if any(b)]
    shs = sorted(len(b) for b in bs if not any(b))
    D = len(longs)
    if D < 3 or (not shs and r == 0):
        return None
    ext = _ext()
    sh_od = tuple(sorted(q for q in shs if q % 2 == 1))
    sh_ev = tuple(sorted(q for q in shs if q % 2 == 0))

    r_splits = []
    for pt_0 in range(0, min(r, 2) + 1):
        rem_r = r - pt_0
        for pe_0 in sorted({rem_r, max(0, rem_r - 1), 0}, reverse=True):
            if 0 <= pe_0 <= rem_r:
                r_splits.append((pt_0, pe_0, rem_r - pe_0))

    for pt_0, pe_0, r_peel in r_splits:
        k_tape = len(shs) + pt_0
        if k_tape == 0:
            continue
        long_splits = []
        if pe_0 % 2 == 0:
            long_splits.append([(tuple(sorted(x for x in b if x > 0)), b.count(0) % 2, b.count(0) - (b.count(0) % 2)) for b in longs])
            for idx_f in range(D):
                if longs[idx_f].count(0) >= 2:
                    rl = []
                    for j, b in enumerate(longs):
                        st = tuple(sorted(x for x in b if x > 0))
                        p = b.count(0)
                        rl.append((st, p, 0) if j == idx_f else (st, p % 2, p - (p % 2)))
                    long_splits.append(rl)
        else:
            for idx_o in range(D):
                if longs[idx_o].count(0) == 0:
                    continue
                rl = []
                for j, b in enumerate(longs):
                    st = tuple(sorted(x for x in b if x > 0))
                    p = b.count(0)
                    pt_j = (0 if p % 2 == 1 else 1) if j == idx_o else (p % 2)
                    rl.append((st, pt_j, p - pt_j))
                long_splits.append(rl)

        for rl in long_splits:
            if D == 3:
                orders = [
                    (rl[0], rl[1], rl[2]), (rl[0], rl[2], rl[1]),
                    (rl[1], rl[0], rl[2]), (rl[1], rl[2], rl[0]),
                    (rl[2], rl[0], rl[1]), (rl[2], rl[1], rl[0]),
                ]
            elif D == 4:
                orders = [tuple(rl), tuple(reversed(rl)), (rl[1], rl[0], rl[2], rl[3]), (rl[2], rl[1], rl[0], rl[3])]
            else:
                orders = [tuple(rl)]

            for ord_rl in dict.fromkeys(orders):
                tagged = [(i + 1, st, pt, pe) for i, (st, pt, pe) in enumerate(ord_rl)]
                M_arms = sum(_h_len(t) for t in tagged)
                M_tot = k_tape + M_arms
                even_M_flag = (M_tot % 2 == 0)
                if even_M_flag and M_tot < 4:
                    continue
                n = D + k_tape + M_arms + sum(sum(t[1]) + t[3] for t in tagged) + sum(shs) + pe_0
                dep0 = D + k_tape
                start_hub = n if (dep0 % 2 == 1) else (n - 1)
                q0 = (dep0 + (n + 1 - start_hub)) // 2
                p0 = (dep0 - (n + 1 - start_hub)) // 2

                for d_lo in range(max(1, p0 - k_tape), min(D - 1, p0) + 1):
                    d_hi = D - d_lo
                    if not (n - d_hi + 1 <= start_hub <= n):
                        continue
                    lo_arms = list(range(1, d_lo + 1))
                    hi_arms = list(range(n, n - d_hi, -1))
                    lo_start = d_lo + 1
                    hi_start = n - d_hi
                    s1_plans = []
                    if D == 3 and d_lo == 1 and d_hi == 2:
                        t0_h, t1_h, t2_h = tagged[0], tagged[1], tagged[2]
                        w0_cands = ((lo_start + 1, 1),) if even_M_flag else ((lo_start, 1), (hi_start, 0))
                        if start_hub == n:
                            for W0, s_t0 in w0_cands:
                                if _h_len(t0_h) % 2 == 1 and _h_len(t1_h) % 2 == 1:
                                    dl = ((n - 1) + W0) - n
                                    if _h_len(t2_h) >= abs(dl) and (_h_len(t2_h) - dl) % 2 == 0:
                                        s1_plans.append(([(n, t0_h), (1, t1_h), (n - 1, t2_h)],
                                                         [(1, _h_len(t0_h)), (n - 1, _h_len(t1_h)), (W0, _h_len(t2_h))], W0, s_t0))
                                if _h_len(t0_h) % 2 == 1 and _h_len(t1_h) >= 2 and _h_len(t2_h) % 2 == 0:
                                    dl = (1 + W0) - n
                                    if (_h_len(t1_h) - 1) >= abs(dl) and ((_h_len(t1_h) - 1) - dl) % 2 == 0:
                                        s1_plans.append(([(n, t0_h), (1, t1_h), (n - 1, t2_h)],
                                                         [(1, _h_len(t0_h)), (n - 1, 1), (1, _h_len(t2_h)), (W0, _h_len(t1_h) - 1)], W0, s_t0))
                                if _h_len(t0_h) >= 2 and _h_len(t1_h) >= 2 and _h_len(t1_h) % 2 == 0 and _h_len(t2_h) % 2 == 0:
                                    dl = (n + W0) - (n + 1)
                                    if (_h_len(t0_h) - 1) >= abs(dl) and ((_h_len(t0_h) - 1) - dl) % 2 == 0:
                                        s1_plans.append(([(n, t0_h), (1, t1_h), (n - 1, t2_h)],
                                                         [(1, 1), (n - 1, 1), (1, _h_len(t2_h)), (n, _h_len(t1_h) - 1), (W0, _h_len(t0_h) - 1)], W0, s_t0))
                        elif start_hub == n - 1:
                            for W0, s_t0 in w0_cands:
                                if _h_len(t0_h) % 2 == 1 and _h_len(t2_h) % 2 == 0 and _h_len(t1_h) >= 2:
                                    dl = (1 + W0) - (n + 1)
                                    if (_h_len(t1_h) - 1) >= abs(dl) and ((_h_len(t1_h) - 1) - dl) % 2 == 0:
                                        s1_plans.append(([(n - 1, t0_h), (1, t1_h), (n, t2_h)],
                                                         [(1, _h_len(t0_h)), (n, 1), (1, _h_len(t2_h)), (W0, _h_len(t1_h) - 1)], W0, s_t0))
                                if _h_len(t0_h) >= 2 and _h_len(t2_h) % 2 == 0 and _h_len(t1_h) % 2 == 0 and _h_len(t1_h) >= 2:
                                    dl = ((n - 1) + W0) - n
                                    if (_h_len(t0_h) - 1) >= abs(dl) and ((_h_len(t0_h) - 1) - dl) % 2 == 0:
                                        s1_plans.append(([(n - 1, t0_h), (1, t1_h), (n, t2_h)],
                                                         [(1, 1), (n, 1), (1, _h_len(t2_h)), (n - 1, _h_len(t1_h) - 1), (W0, _h_len(t0_h) - 1)], W0, s_t0))
                                if _h_len(t0_h) % 2 == 1 and _h_len(t1_h) % 2 == 0 and _h_len(t1_h) >= 2:
                                    dl = (n + W0) - (n + 1)
                                    if _h_len(t2_h) >= abs(dl) and (_h_len(t2_h) - dl) % 2 == 0:
                                        s1_plans.append(([(n - 1, t0_h), (1, t1_h), (n, t2_h)],
                                                         [(1, _h_len(t0_h)), (n, _h_len(t1_h) - 1), (W0, _h_len(t2_h))], W0, s_t0))

                    for h_specs, steps, W0, s_t0 in s1_plans:
                        tb = base.TransferBag(n)
                        tb.step(start_hub, dep0)
                        ok_st = True
                        for nxt_u, dep_u in steps:
                            delta_u = (tb.cur + nxt_u) - (tb.L + tb.R)
                            if dep_u < abs(delta_u) or (dep_u - delta_u) % 2 != 0:
                                ok_st = False
                                break
                            L2_u = tb.L + (dep_u + delta_u) // 2
                            R2_u = tb.R - (dep_u - delta_u) // 2
                            if not (tb.L <= L2_u <= R2_u <= tb.R) or (L2_u <= nxt_u <= R2_u):
                                ok_st = False
                                break
                            tb.step(nxt_u, dep_u)
                        if not ok_st:
                            continue

                        hmap = dict(h_specs)
                        n_lo_s2 = tb.L - lo_start
                        n_hi_s2 = hi_start - tb.R
                        if n_lo_s2 + n_hi_s2 != M_tot:
                            continue
                        if not even_M_flag:
                            if s_t0 == 1 and (n_lo_s2 - n_hi_s2 != 1 or W0 != lo_start):
                                continue
                            if s_t0 == 0 and (n_hi_s2 - n_lo_s2 != 1 or W0 != hi_start):
                                continue
                        else:
                            if n_lo_s2 - n_hi_s2 != 2 or W0 != lo_start + 1:
                                continue

                        r0 = tb.L + tb.R - W0
                        fq = {u: hmap[u][3] for u in lo_arms + hi_arms if hmap[u][3] > 0}
                        if pe_0 > 0:
                            fq[0] = pe_0
                        if fq:
                            if r0 not in fq:
                                continue
                            low_E = ([0] if pe_0 > 0 else []) + [u for u in lo_arms if u in fq]
                            high_E = [u for u in hi_arms if u in fq]
                            cand_walks = []
                            if r0 in high_E:
                                h_rest = [u for u in high_E if u != r0]
                                if 1 in low_E and 0 in low_E:
                                    if h_rest:
                                        h2 = h_rest[0]
                                        cand_walks.append([W0, r0, 1, h2, 0, r0, W0])
                                        cand_walks.append([W0, r0, 0, h2, 1, r0, W0])
                                        cand_walks.append([W0, r0, 1, h2, 1, r0, 0, r0, W0])
                                        cand_walks.append([W0, r0, 0, r0, 1, h2, 1, r0, W0])
                                    else:
                                        cand_walks.append([W0, r0, 0, r0, 1, r0, W0])
                                elif 0 in low_E:
                                    w_tmp = [W0, r0]
                                    for hr in h_rest:
                                        w_tmp.extend([0, hr])
                                    w_tmp.extend([0, r0, W0])
                                    cand_walks.append(w_tmp)
                                elif 1 in low_E:
                                    w_tmp = [W0, r0]
                                    for hr in h_rest:
                                        w_tmp.extend([1, hr])
                                    w_tmp.extend([1, r0, W0])
                                    cand_walks.append(w_tmp)
                            elif r0 in low_E:
                                if len(high_E) == 2 and 0 in low_E:
                                    ha, hb = high_E[0], high_E[1]
                                    cand_walks.append([W0, 1, ha, 0, hb, 1, W0])
                                    cand_walks.append([W0, 1, hb, 0, ha, 1, W0])
                                    cand_walks.append([W0, 1, ha, 0, ha, 1, hb, 1, W0])
                                    cand_walks.append([W0, 1, hb, 1, ha, 0, ha, 1, W0])
                                elif len(high_E) == 1 and 0 in low_E:
                                    ha = high_E[0]
                                    cand_walks.append([W0, 1, ha, 0, ha, 1, W0])
                                elif len(high_E) >= 1 and 0 not in low_E:
                                    w_tmp = [W0, 1]
                                    for ha in high_E:
                                        w_tmp.extend([ha, 1])
                                    w_tmp.append(W0)
                                    cand_walks.append(w_tmp)

                            chosen_wk = None
                            for wk in cand_walks:
                                used = Counter()
                                for a_w, x_w, b_w in zip(wk, wk[1:], wk[2:]):
                                    used[x_w] += abs(a_w - b_w)
                                vis = set(wk[1:-1])
                                if all(x in vis for x in fq) and all(fq[x] >= used[x] and (fq[x] - used[x]) % 2 == 0 for x in vis):
                                    chosen_wk = wk
                                    break
                            if chosen_wk is None:
                                continue
                            tb.step(chosen_wk[1], 0)
                            lp = {u: idx_w for idx_w, u in enumerate(chosen_wk)}
                            rq = dict(fq)
                            for jw in range(1, len(chosen_wk) - 1):
                                uw = chosen_wk[jw]
                                ms = abs(chosen_wk[jw - 1] - chosen_wk[jw + 1])
                                use = rq[uw] if jw == lp[uw] else ms
                                rq[uw] -= use
                                tb.step(chosen_wk[jw + 1], use)

                        valid_owners = {0} | set(hmap.keys())
                        hub_pools = {0: (pt_0, sh_od, sh_ev)}
                        for u, (_, st, pt, _) in hmap.items():
                            hub_pools[u] = (pt, tuple(sorted(x for x in st if x % 2 == 1)), tuple(sorted(x for x in st if x % 2 == 0)))
                        if not even_M_flag:
                            tape = [(lo_start + j // 2) if ((s_t0 if j % 2 == 0 else 1 - s_t0) == 1) else (hi_start - j // 2) for j in range(M_tot)]
                            if tape[0] != tb.cur:
                                continue
                            owners = []
                            ok_ow = True
                            for w in tape:
                                ps = [u for u in tb.adj[w] if u in valid_owners]
                                if len(ps) != 1:
                                    ok_ow = False
                                    break
                                owners.append(ps[0])
                            if not ok_ow:
                                continue
                            hp_act = {u: hub_pools[u] for u in set(owners)}
                            prev_std = (hi_start + 1) if s_t0 == 1 else (lo_start - 1)
                            c0_extra = abs((tb.L + tb.R - tb.cur) - prev_std)
                            if c0_extra % 2 != 0:
                                continue
                            dp_ans = solve_owner_dp(owners, hp_act, c0_extra=c0_extra)
                            if dp_ans is not None and dp_ans[0][0] > 0:
                                qd = {tape[i]: dp_ans[0][i] for i in range(M_tot)}
                                ext._deposit_walk(tb, [tape[i] for i in dp_ans[1]], {tape[i]: qd[tape[i]] for i in set(dp_ans[1])})
                                return base._apply_free_leaf_peeling(tb.adj, r_peel)
                        else:
                            k_h = M_tot // 2
                            wL0, wR0 = lo_start, hi_start
                            if tb.cur != wL0 + 1 or k_h < 2:
                                continue
                            all_s2 = [wL0 + i for i in range(k_h + 1)] + [wR0 - i for i in range(k_h - 1)]
                            ow_of = {}
                            ok_ow = True
                            for w in all_s2:
                                ps = [u for u in tb.adj[w] if u in valid_owners]
                                if len(ps) != 1:
                                    ok_ow = False
                                    break
                                ow_of[w] = ps[0]
                            if not ok_ow:
                                continue
                            hp_act = {u: hub_pools[u] for u in set(ow_of.values())}
                            c0_ex = abs((tb.L + tb.R - tb.cur) - (wR0 + 1))
                            if c0_ex % 2 != 0:
                                continue
                            tail_E2 = [wL0 + 2 + idx if pos_t == 0 else wR0 - 1 - idx
                                       for idx in range(k_h - 1) for pos_t in ((0, 1) if idx + 1 < k_h - 1 else (0,))]
                            st_E2, uc_E2, q_E2 = _try_prefix_assign([wL0 + 1, wR0, wL0], [(True, 1 + c0_ex), (True, 3), (True, 0)], ow_of, hp_act)
                            if st_E2 is not None and tail_E2:
                                dp_ans = solve_owner_dp([ow_of[w] for w in tail_E2], hp_act, init_state=st_E2, init_used=uc_E2)
                                if dp_ans is not None and (not dp_ans[1] or dp_ans[0][dp_ans[1][0]] > 0):
                                    qd = {wL0 + 1: q_E2[0], wR0: q_E2[1], wL0: q_E2[2]}
                                    for idx_t, w in enumerate(tail_E2):
                                        qd[w] = dp_ans[0][idx_t]
                                    fw = [wL0 + 1, wR0, wL0, wR0] + [tail_E2[i] for i in dp_ans[1]]
                                    ext._deposit_walk(tb, fw, {w: qd[w] for w in set(fw)})
                                    return base._apply_free_leaf_peeling(tb.adj, r_peel)
                            if k_h >= 3:
                                tail_E1 = [x for idx in range(k_h - 2) for x in (wL0 + 3 + idx, wR0 - 1 - idx)]
                                st_E1, uc_E1, q_E1 = _try_prefix_assign([wL0 + 1, wR0, wL0, wL0 + 2],
                                                                        [(True, 1 + c0_ex), (True, 2), (False, 0), (False, 0)], ow_of, hp_act)
                                if st_E1 is not None and tail_E1:
                                    dp_ans = solve_owner_dp([ow_of[w] for w in tail_E1], hp_act, init_state=st_E1, init_used=uc_E1)
                                    if dp_ans is not None and (not dp_ans[1] or dp_ans[0][dp_ans[1][0]] > 0):
                                        qd = {wL0 + 1: q_E1[0], wR0: q_E1[1], wL0: 0, wL0 + 2: 0}
                                        for idx_t, w in enumerate(tail_E1):
                                            qd[w] = dp_ans[0][idx_t]
                                        fw = [wL0 + 1, wR0] + [tail_E1[i] for i in dp_ans[1]]
                                        ext._deposit_walk(tb, fw, {w: qd[w] for w in set(fw)})
                                        return base._apply_free_leaf_peeling(tb.adj, r_peel)
                                tail_E3 = [wL0 + 3 + idx if pos_t == 0 else wR0 - 2 - idx
                                           for idx in range(k_h - 2) for pos_t in ((0, 1) if idx + 1 < k_h - 2 else (0,))]
                                st_E3, uc_E3, q_E3 = _try_prefix_assign([wL0 + 1, wR0, wL0, wR0 - 1, wL0 + 2],
                                                                        [(True, 2 + c0_ex), (True, 2), (True, 0), (True, 2), (True, 0)], ow_of, hp_act)
                                if st_E3 is not None and tail_E3:
                                    dp_ans = solve_owner_dp([ow_of[w] for w in tail_E3], hp_act, init_state=st_E3, init_used=uc_E3)
                                    if dp_ans is not None and (not dp_ans[1] or dp_ans[0][dp_ans[1][0]] > 0):
                                        qd = {wL0 + 1: q_E3[0], wR0: q_E3[1], wL0: q_E3[2], wR0 - 1: q_E3[3], wL0 + 2: q_E3[4]}
                                        for idx_t, w in enumerate(tail_E3):
                                            qd[w] = dp_ans[0][idx_t]
                                        fw = [wL0 + 1, wR0, wL0, wR0, wL0 + 1, wR0 - 1, wL0 + 2, wR0 - 1] + [tail_E3[i] for i in dp_ans[1]]
                                        ext._deposit_walk(tb, fw, {w: qd[w] for w in set(fw)})
                                        return base._apply_free_leaf_peeling(tb.adj, r_peel)
    return None


def _try_center_tape_with_wrap(bs, r):
    ans = _try_center_as_tape_owner(bs, r)
    if ans is not None:
        return ans
    seen_b = set()
    for i, b in enumerate(bs):
        if b in seen_b:
            continue
        seen_b.add(b)
        if sum(1 for x in b if x > 0) <= 1:
            res_w = _try_center_as_tape_owner(bs[:i] + bs[i + 1:], r)
            if res_w is not None:
                return base._apply_general_alpha_wrapping(res_w[0], b.count(0), sum(x for x in b if x > 0), 0)
            if r > 0:
                res_w0 = _try_center_as_tape_owner(bs[:i] + bs[i + 1:], 0)
                if res_w0 is not None:
                    return base._apply_general_alpha_wrapping(res_w0[0], b.count(0), sum(x for x in b if x > 0), r)
    return None


def _try_k4_center_tape_hybrid(bs, r):
    longs = [b for b in bs if any(b)]
    shs = sorted(len(b) for b in bs if not any(b))
    if len(longs) != 3 or len(shs) < 2:
        return None
    ext = _ext()
    for idx_s in range(len(shs)):
        if idx_s > 0 and shs[idx_s] == shs[idx_s - 1]:
            continue
        q_in = shs[idx_s]
        sh_rem = shs[:idx_s] + shs[idx_s + 1:]
        sh_od = tuple(sorted(q for q in sh_rem if q % 2 == 1))
        sh_ev = tuple(sorted(q for q in sh_rem if q % 2 == 0))
        sh_in_opts = ([((), 1, q_in - 1), ((), q_in, 0)] if q_in % 2 == 1 else [((), 0, q_in), ((), 2, q_in - 2), ((), q_in, 0)])
        sh_in_opts = list(dict.fromkeys(sh_in_opts))
        for sh_hub in sh_in_opts:
            rl_base = [(tuple(sorted(x for x in b if x > 0)), b.count(0) % 2, b.count(0) - (b.count(0) % 2)) for b in longs] + [sh_hub]
            for pt_0 in range(0, min(r, 2) + 1):
                k_tape = len(sh_rem) + pt_0
                for r_skip in ((0, 1) if (r - pt_0) >= 1 else (0,)):
                    rem_r = r - pt_0 - r_skip
                    for pe_0 in sorted({rem_r, max(0, rem_r - 1), 0}, reverse=True):
                        if not (0 <= pe_0 <= rem_r) or pe_0 % 2 != 0:
                            continue
                        r_peel = rem_r - pe_0
                        M_arms = sum(_r_len(x) for x in rl_base)
                        M_tot = k_tape + M_arms
                        if M_tot % 2 != 1:
                            continue
                        n = (4 + r_skip) + k_tape + M_arms + sum(sum(x[0]) + x[2] for x in rl_base) + sum(sh_rem) + pe_0
                        dep0 = 4 + r_skip + k_tape
                        for start_hub in (n, n - 1):
                            if (dep0 - (n + 1 - start_hub)) % 2 != 0 or dep0 < (n + 1 - start_hub):
                                continue
                            q0 = (dep0 + (n + 1 - start_hub)) // 2
                            p0 = (dep0 - (n + 1 - start_hub)) // 2
                            for d_lo in (1, 2):
                                d_hi_tot = 4 + r_skip - d_lo
                                if not (d_lo <= p0 and d_hi_tot <= q0 and (p0 - d_lo) + (q0 - d_hi_tot) == k_tape):
                                    continue
                                lo_start = d_lo + 1
                                hi_start = n - d_hi_tot
                                lo_set = list(range(1, d_lo + 1))
                                hi_all = list(range(n, n - d_hi_tot, -1))
                                hi_subsets = [hi_all] if r_skip == 0 else [hi_all[:j] + hi_all[j + 1:] for j in range(len(hi_all)) if hi_all[j] != start_hub]
                                for hi_set in hi_subsets:
                                    all_4 = lo_set + hi_set
                                    tagged = [(i + 1, st, pt, pe) for i, (st, pt, pe) in enumerate(rl_base)]
                                    perms4 = [
                                        (tagged[a], tagged[b], tagged[c], tagged[d])
                                        for a in range(4) for b in range(4) if b != a
                                        for c in range(4) if c != a and c != b
                                        for d in range(4) if d != a and d != b and d != c
                                    ]
                                    for perm_t in perms4:
                                        hmap = dict(zip(all_4, perm_t))
                                        steps_cands = []
                                        if d_lo == 1 and len(hi_set) == 3 and start_hub == hi_set[1]:
                                            ht, hm, hin = hi_set
                                            hl = lo_set[0]
                                            for W0, st0 in ((lo_start, 1), (hi_start, 0)):
                                                steps_cands.append(([(hl, _h_len(hmap[hm])), (ht, 1), (hl, _h_len(hmap[ht])),
                                                                     (hin, _h_len(hmap[hl]) - 1), (W0, _h_len(hmap[hin]))], W0, st0))
                                        if d_lo == 2 and len(hi_set) == 2 and start_hub == hi_set[0]:
                                            h0, h1 = hi_set
                                            l0, l1 = lo_set
                                            for W0, st0 in ((lo_start, 1), (hi_start, 0)):
                                                steps_cands.append(([(l0, 1), (h0, _h_len(hmap[l0])), (l1, _h_len(hmap[h0]) - 1),
                                                                     (h1, _h_len(hmap[l1])), (W0, _h_len(hmap[h1]))], W0, st0))
                                                steps_cands.append(([(l0, _h_len(hmap[h0])), (h1, 1), (l0, _h_len(hmap[h1])),
                                                                     (l1, _h_len(hmap[l0]) - 1), (W0, _h_len(hmap[l1]))], W0, st0))
                                        for steps, W0, s_t0 in steps_cands:
                                            if any(d_u < 0 for _, d_u in steps):
                                                continue
                                            tb = base.TransferBag(n)
                                            tb.step(start_hub, dep0)
                                            ok_s = True
                                            for nu, du in steps:
                                                dlt = (tb.cur + nu) - (tb.L + tb.R)
                                                if du < abs(dlt) or (du - dlt) % 2 != 0:
                                                    ok_s = False
                                                    break
                                                L2u = tb.L + (du + dlt) // 2
                                                R2u = tb.R - (du - dlt) // 2
                                                if not (tb.L <= L2u <= R2u <= tb.R) or (L2u <= nu <= R2u):
                                                    ok_s = False
                                                    break
                                                tb.step(nu, du)
                                            if not ok_s:
                                                continue
                                            n_lo_s2 = tb.L - lo_start
                                            n_hi_s2 = hi_start - tb.R
                                            if n_lo_s2 + n_hi_s2 != M_tot:
                                                continue
                                            if s_t0 == 1 and (n_lo_s2 - n_hi_s2 != 1 or W0 != lo_start):
                                                continue
                                            if s_t0 == 0 and (n_hi_s2 - n_lo_s2 != 1 or W0 != hi_start):
                                                continue
                                            r0 = tb.L + tb.R - W0
                                            fq = {u: hmap[u][3] for u in all_4 if hmap[u][3] > 0}
                                            if pe_0 > 0:
                                                fq[0] = pe_0
                                            if fq:
                                                if r0 not in fq:
                                                    continue
                                                low_E = ([0] if pe_0 > 0 else []) + [u for u in lo_set if u in fq]
                                                high_E = [u for u in hi_set if u in fq]
                                                c_wks = []
                                                if r0 in high_E and low_E:
                                                    hr = [u for u in high_E if u != r0]
                                                    for l_main in low_E:
                                                        l_oth = [u for u in low_E if u != l_main]
                                                        wt = [W0, r0]
                                                        for hu in hr:
                                                            wt.extend([l_main, hu])
                                                        for lu in l_oth:
                                                            wt.extend([lu, r0])
                                                        wt.extend([l_main, r0, W0] if wt[-1] != r0 else [W0])
                                                        c_wks.append(wt)
                                                elif r0 in low_E and high_E:
                                                    lr = [u for u in low_E if u != r0]
                                                    for h_main in high_E:
                                                        h_oth = [u for u in high_E if u != h_main]
                                                        wt = [W0, r0]
                                                        for lu in lr:
                                                            wt.extend([h_main, lu])
                                                        for hu in h_oth:
                                                            wt.extend([hu, r0])
                                                        wt.extend([h_main, r0, W0] if wt[-1] != r0 else [W0])
                                                        c_wks.append(wt)
                                                ch_wk = None
                                                for wk in c_wks:
                                                    lows_ok = set(low_E) | ({W0} if W0 < tb.L else set())
                                                    highs_ok = set(high_E) | ({W0} if W0 > tb.R else set())
                                                    if not all((a in lows_ok and b in highs_ok) or (a in highs_ok and b in lows_ok)
                                                               for a, b in zip(wk, wk[1:])):
                                                        continue
                                                    used = Counter()
                                                    for aw, xw, bw in zip(wk, wk[1:], wk[2:]):
                                                        used[xw] += abs(aw - bw)
                                                    vis = set(wk[1:-1])
                                                    if all(x in vis for x in fq) and all(fq[x] >= used[x] and (fq[x] - used[x]) % 2 == 0 for x in vis):
                                                        ch_wk = wk
                                                        break
                                                if ch_wk is None:
                                                    continue
                                                tb.step(ch_wk[1], 0)
                                                lp = {u: iw for iw, u in enumerate(ch_wk)}
                                                rq = dict(fq)
                                                for jw in range(1, len(ch_wk) - 1):
                                                    uw = ch_wk[jw]
                                                    ms = abs(ch_wk[jw - 1] - ch_wk[jw + 1])
                                                    use = rq[uw] if jw == lp[uw] else ms
                                                    rq[uw] -= use
                                                    tb.step(ch_wk[jw + 1], use)
                                            tape = [(lo_start + j // 2) if ((s_t0 if j % 2 == 0 else 1 - s_t0) == 1) else (hi_start - j // 2) for j in range(M_tot)]
                                            if tape[0] != tb.cur:
                                                continue
                                            valid_ow = {0} | set(hmap.keys())
                                            owners = [[u for u in tb.adj[w] if u in valid_ow][0] for w in tape]
                                            hp = {0: (pt_0, sh_od, sh_ev)}
                                            for u, (_, st, pt, _) in hmap.items():
                                                if u in owners:
                                                    hp[u] = (pt, tuple(sorted(x for x in st if x % 2 == 1)), tuple(sorted(x for x in st if x % 2 == 0)))
                                            prev_std = (hi_start + 1) if s_t0 == 1 else (lo_start - 1)
                                            c0_ex = abs((tb.L + tb.R - tb.cur) - prev_std)
                                            if c0_ex % 2 != 0:
                                                continue
                                            dp_ans = solve_owner_dp(owners, {u: hp[u] for u in set(owners)}, c0_extra=c0_ex)
                                            if dp_ans is not None and dp_ans[0][0] > 0:
                                                qd = {tape[i]: dp_ans[0][i] for i in range(M_tot)}
                                                ext._deposit_walk(tb, [tape[i] for i in dp_ans[1]], {tape[i]: qd[tape[i]] for i in set(dp_ans[1])})
                                                return base._apply_free_leaf_peeling(tb.adj, r_peel)
    return None


def _run_sandwich_dispatch(bs, r):
    cands_wrap = [(None, bs)]
    seen_w = set()
    for i, b in enumerate(bs):
        if b not in seen_w and sum(1 for x in b if x > 0) <= 1:
            seen_w.add(b)
            cands_wrap.append((b, bs[:i] + bs[i + 1:]))
    for w_b, sub_bs in cands_wrap:
        longs = [b for b in sub_bs if any(b)]
        shs = sorted(len(b) for b in sub_bs if not any(b))
        sh_odds = [q for q in shs if q % 2 == 1]
        sh_evens = sorted([q for q in shs if q % 2 == 0], reverse=True)
        for ez_cap in (0, 2):
            rl = []
            ez = 0
            for b in longs:
                st = tuple(sorted(x for x in b if x > 0))
                p = b.count(0)
                if ez < ez_cap and p == 2 and any(x >= 3 and x % 2 == 1 for x in st) and any(x % 2 == 0 for x in st):
                    rl.append((st, 2, 0))
                    ez += 1
                else:
                    pt = p % 2
                    rl.append((st, pt, p - pt))
            n_ev_pos = sum(1 for st, pt, _ in rl if (len(st) + pt) % 2 == 0 and (len(st) + pt) >= 2)
            r_core_opts = [r] if w_b is None else ([r, 0] if r > 0 else [0])
            for r_c in r_core_opts:
                for m_in in sorted({min(len(sh_evens), n_ev_pos), max(0, len(sh_evens) - max(0, r_c // 2))}):
                    if 0 <= m_in <= min(len(sh_evens), n_ev_pos):
                        sh_in = [((), 1, q - 1) for q in sh_odds] + [((), 0, q) for q in sh_evens[:m_in]]
                        sh_out = sh_evens[m_in:]
                        res_s = _run_sandwich_odd_K(rl + sh_in, sh_out, r_c)
                        if res_s is not None:
                            if w_b is None:
                                return res_s
                            return base._apply_general_alpha_wrapping(res_s[0], w_b.count(0), sum(x for x in w_b if x > 0), r - r_c)
    return None


def _solve_with_tag(bs_list, r):
    ans = _try_v5(bs_list, r)
    if ans is not None:
        return "ladder", ans

    if len(bs_list) == 4 and all(any(b) for b in bs_list):
        rl4 = [(tuple(sorted(x for x in b if x > 0)), b.count(0) % 2, b.count(0) - (b.count(0) % 2)) for b in bs_list]
        ans = _run_even_M_K4(rl4, r)
        if ans is not None:
            return "even_k4", ans

    ans = _run_sandwich_dispatch(bs_list, r)
    if ans is not None:
        return "sandwich", ans

    ans = _run_zero_exc_or_5ev(bs_list, r)
    if ans is not None:
        return "zero_exc", ans

    ans = _run_pure_odd_zero_bridge(bs_list, r)
    if ans is not None:
        return "pure_odd", ans

    ans = _try_center_tape_with_wrap(bs_list, r)
    if ans is not None:
        return "center_tape", ans

    ans = _try_k4_center_tape_hybrid(bs_list, r)
    if ans is not None:
        return "center_tape", ans

    _, by_kc_fast, by_kc_full, _ = _tiles()
    ans = _try_v8(bs_list, r, by_kc_fast, try_existing_outer=True)
    if ans is not None:
        return "multimode", ans

    ans = _try_v8(bs_list, r, by_kc_full, try_existing_outer=False)
    if ans is not None:
        return "multimode", ans

    return None


@lru_cache(maxsize=8)
def select(bs_tuple, r):
    hit = _solve_with_tag(list(bs_tuple), r)
    if hit is None:
        return None
    subtag, (adj, center) = hit
    edges_uv = tuple((u, v) for u, ys in adj.items() for v in ys if u < v)
    return subtag, len(adj), edges_uv, center


def build(plan):
    _, n_nodes, edges_uv, center = plan
    adj = {i: set() for i in range(n_nodes)}
    for u, v in edges_uv:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center


def construct_graceful_labeling(edges):
    ext = _ext()
    root, bs = ext._parse(list(edges))
    plan = select(tuple(bs), len(root[-1]))
    if plan is None:
        raise ValueError(f"Outside skip_tape theorem scope: {bs!r}, r={len(root[-1])}")
    return base._map_labeled_adj_to_original(*root, *build(plan))
