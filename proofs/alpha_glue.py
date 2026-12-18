"""Zero-search Alpha-Inversion Center-Gluing constructor for diameter-6 trees.

Implements the `AlphaGlue` theorems from `GracefulDiam6.AlphaGlue` (Lean 4.36.0)
together with four deterministic closed-form parametric alpha-cap families:

  1. Rosa alpha-inversion, threshold center-gluing (`T_cap U_c T_0 + r` leaves),
     and max-hub `L_2`-leaf inflation (`+q` `L_2`-leaves attached to an `L_1` hub
     labeled `n_cap` in a threshold alpha-labeling; dual formulation also in
     `proofs/alpha_rows.md` section 4). [Lean 4 proved]
  2. `_FIXED_CAPS`: 4 constant-size threshold alpha-caps (self-verified from
     first principles on import; optional `+q` `L_2`-leaf inflation at label `n`):
       - `U2_cap`    (24 edges, `fc=14`): `([1^4,0^2], [1^2,0^2], [0^2], [0^2])`
       - `U2_3cap`   (13 edges, `fc=8`):  `([1^2,0^2], [0^2], [0^2])`
       - `V_cap`     (18 edges, `fc=10`): `([1^4,0^2], [1^2,0^2])`
       - `V_cap_eq4` (16 edges, `fc=8`):  `([1^4], [1^2,0^2])`
     Gluing onto any 0-centered graceful core `T_0` (e.g. Lean-4-proved
     `GracefulDiam6.ShiftReflect` pure-`s=1` cores) proves `V_m` and `U_{2,m}`
     for all `m >= 4` (even and odd, plus arbitrary `q, r >= 0`). [Lean 4 proved]
  3. Four deterministic zero-search parametric threshold alpha-cap families
     built from exact `z = w + d` affine-window bijections, reversed diagonals,
     and balanced `(b*(k-a), a*(k+b))` additive blocks:
       - `Cap22`:    2-arm equal length `m_1 = m_2 = 2` (two closed-form skeletons).
       - `NearTwin`: 2-arm equal length `m_1 = m_2 = k >= 2` sharing `k - 1`
                     star counts (`MirrorPyramidCap`), plus outer-zero mode.
       - `CapLK`:    2-arm general length `(k, l)` contiguous-split alpha-cap
                     using canonical deterministic orderings (desc, asc, pyramid,
                     valley, alternating, reversals, cyclic shifts), 7 exact
                     `D_bot` tiles, and closed-form zero-shift additive tiling.
       - `Split1v2`: 3-arm `(l vs k_1 + k_2, k_1 >= 2)` contiguous alpha-cap with
                     1-hole deterministic cancellation `w* = t_2 + 2 - k_1`.
  4. Strictly non-recursive, fast-path core solver on strictly smaller peeled
     cores `T_0`: tries our own 2/3-arm 0-centered alpha-caps first (pure
     `Alpha U Alpha`), then queries `shift_reflect`, `construct_labeling`,
     `extended_labeling._select`, `superdock62`, `skip_tape`, `kcut_closure`,
     and `kcut_closure.select_over_shift_reflect` directly — never recursing into
     `alpha_glue` or `extended_labeling._select_with_skiptape`, and skipping
     `doubled_forest` and `two_cursor`.

Zero backtracking, zero recursion, zero while-loops, zero randomness, zero
external files/tables, zero solver imports, and zero case-ID lookup tables.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
from typing import Hashable, Iterable, Sequence

if __package__:
    from . import construct_labeling as base, kcut_closure as kc
    from .construct_labeling import (
        construct_graceful_labeling as _base_construct,
        is_in_theorem_scope as _base_in_scope,
    )
    from .kcut_closure import (
        select as _kc_select,
        select_over_shift_reflect as _kc_select_sr,
    )
    from .shift_reflect import select as _sr_select
    from .skip_tape import build as _st_build, select as _st_select
    from .superdock62 import build as _s62_build, select as _s62_select
else:
    import construct_labeling as base
    import kcut_closure as kc
    from construct_labeling import (
        construct_graceful_labeling as _base_construct,
        is_in_theorem_scope as _base_in_scope,
    )
    from kcut_closure import (
        select as _kc_select,
        select_over_shift_reflect as _kc_select_sr,
    )
    from shift_reflect import select as _sr_select
    from skip_tape import build as _st_build, select as _st_select
    from superdock62 import build as _s62_build, select as _s62_select

Edge = tuple[Hashable, Hashable]
LabeledEdge = tuple[int, int]
Plan = tuple[str, int, int, tuple[LabeledEdge, ...]]
# Labeled-arm list: [(a_label, [(w_label, [z_label, ...]), ...]), ...]
LabeledArms = list[tuple[int, list[tuple[int, list[int]]]]]
# Alpha-cap representation (either 0-centered fc=0 or threshold fc=t2):
#   (n_cap, fc, arms_labeled)
# where low = [0..t2], high = [t2+1..n_cap].
AlphaCap = tuple[int, int, LabeledArms]
ArmProfile = tuple[int, ...]

# ---------------------------------------------------------------------------
# Elementary closed-form additive bijections (z = w + d)
# ---------------------------------------------------------------------------

def _emit_odd_window(zs: dict[int, list[int]], u: int, center: int, q: int) -> None:
    """Biject D = [u..u+2q] -> Z = [u+center..u+center+2q] using W = [center-q..center+q]."""
    for j in range(q + 1):
        w = center - q + j
        d = u + 2 * (q - j)
        zs[w].append(d + w)
    for j in range(1, q + 1):
        w = center + j
        d = u + 2 * (q - j) + 1
        zs[w].append(d + w)


def _emit_even_punc_window(zs: dict[int, list[int]], u: int, center: int, q: int) -> None:
    """Biject D = [u..u+2q-1] -> Z = [u+center..u+center+2q-1] using W = [center-q..center+q]\\{center}."""
    for j in range(1, q + 1):
        w = center - j
        d = u + 2 * j - 1
        zs[w].append(d + w)
    for j in range(1, q + 1):
        w = center + j
        d = u + 2 * (q - j)
        zs[w].append(d + w)


def _emit_rev_diag(zs: dict[int, list[int]], u: int, v_top: int, length: int) -> None:
    """Biject D = [u..u+length-1] -> Z = [v_top-length+1..v_top] using W = {v_top-u - 2i}."""
    for i in range(length):
        d = u + i
        z = v_top - i
        zs[z - d].append(z)


def _emit_block_ab(zs: dict[int, list[int]], u: int, center: int, a: int, b: int) -> None:
    """Biject D = [u..u+a+b-1] -> Z = [u+center..u+center+a+b-1] using b*(center-a) + a*(center+b)."""
    for i in range(b):
        d = u + a + i
        zs[center - a].append(d + center - a)
    for i in range(a):
        d = u + i
        zs[center + b].append(d + center + b)


def _emit_symmetric_pyramid(
    zs: dict[int, list[int]], u: int, center: int, rc: int, rj: Sequence[int]
) -> int:
    """Slice a nonincreasing symmetric pyramid r(center +/- j) = rj[j-1] (j=1..R), r(center) = rc."""
    R = len(rj)
    cur_h = 0
    for j in range(R, 0, -1):
        target_h = rj[j - 1]
        if target_h <= cur_h:
            continue
        layers = target_h - cur_h
        for _ in range(layers):
            if rc > 0:
                _emit_odd_window(zs, u, center, j)
                rc -= 1
                u += 2 * j + 1
            else:
                _emit_even_punc_window(zs, u, center, j)
                u += 2 * j
        cur_h = target_h
    for _ in range(rc):
        zs[center].append(u + center)
        u += 1
    return u


def _tile_zero_shift(
    zs: dict[int, list[int]], u: int, center: int, r: list[int], max_w: int
) -> bool:
    """Deterministically tile D=[u..u+N-1] -> Z=[u+center..u+center+N-1] with multiset r[1..max_w].

    Uses only exact closed-form additive atoms (no backtracking, no while-loops):
      1. Largest odd / even-punctured windows centered at `center`,
      2. Reversed diagonals of length L >= 3 centered at `center`,
      3. Balanced (a, b)-blocks: b*(center-a) + a*(center+b),
      4. Nested (-a, +a) wrapping (a - 1) copies of {center},
      5. Nested (-3, +3) wrapping a (-1, +1) pair,
      6. Asymmetric 3-cycles {-c, +a, +b} / {+c, -a, -b} (c = a + b) wrapping
         (a - 1) + (b - 1) copies of {center},
      7. Remaining unit {center}.
    """
    rem = list(r)
    total = sum(rem[1 : max_w + 1])
    if total == 0:
        return True
    if sum((w - center) * rem[w] for w in range(1, max_w + 1)) != 0:
        return False
    max_e = max(center - 1, max_w - center)

    # 1. Largest symmetric odd / even-punctured windows
    for q in range(max_e, 0, -1):
        if center - q < 1 or center + q > max_w:
            continue
        layers = min(min(rem[center - j], rem[center + j]) for j in range(1, q + 1))
        for _ in range(layers):
            if rem[center] >= 1:
                _emit_odd_window(zs, u, center, q)
                rem[center] -= 1
                u += 2 * q + 1
            else:
                _emit_even_punc_window(zs, u, center, q)
                u += 2 * q
            for j in range(1, q + 1):
                rem[center - j] -= 1
                rem[center + j] -= 1

    # 2. Reversed diagonals of length L >= 3 centered at `center`
    for length in range(max_e + 1, 2, -1):
        ws = [center + (length - 1) - 2 * i for i in range(length)]
        if ws[-1] < 1 or ws[0] > max_w:
            continue
        layers = min(rem[w] for w in ws)
        for _ in range(layers):
            _emit_rev_diag(zs, u, u + center + length - 1, length)
            for w in ws:
                rem[w] -= 1
            u += length

    # 3. Balanced (a, b)-blocks sorted by (a + b, a)
    ab_pairs = sorted(
        (a + b, a, b)
        for a in range(1, center)
        for b in range(1, max_w - center + 1)
    )
    for _, a, b in ab_pairs:
        cnt = min(rem[center - a] // b, rem[center + b] // a)
        for _ in range(cnt):
            _emit_block_ab(zs, u, center, a, b)
            rem[center - a] -= b
            rem[center + b] -= a
            u += a + b

    # 4. Nested (-a, +a) wrapping (a - 1) copies of {center}
    sym_lim = min(center - 1, max_w - center)
    for a in range(2, sym_lim + 1):
        cnt = min(rem[center - a], rem[center + a], rem[center] // (a - 1))
        for _ in range(cnt):
            zs[center + a].append(u + center + a)
            zs[center - a].append(u + center)
            for off in range(1, a):
                zs[center].append(u + off + center)
            rem[center - a] -= 1
            rem[center + a] -= 1
            rem[center] -= a - 1
            u += a + 1

    # 5. Nested (-3, +3) wrapping (-1, +1) (and (-2, +2) already handled above)
    if sym_lim >= 3:
        cnt = min(rem[center - 3], rem[center + 3], rem[center - 1], rem[center + 1])
        for _ in range(cnt):
            zs[center + 3].append(u + center + 3)
            zs[center - 3].append(u + center)
            zs[center + 1].append(u + center + 2)
            zs[center - 1].append(u + center + 1)
            rem[center - 3] -= 1
            rem[center + 3] -= 1
            rem[center - 1] -= 1
            rem[center + 1] -= 1
            u += 4

    # 6. Asymmetric 3-cycles {-(a+b), +a, +b} wrapping (a+b-2) copies of {center}
    for a in range(1, max_w - center + 1):
        for b in range(a, max_w - center + 1):
            c_step = a + b
            if center - c_step < 1 or c_step < 3:
                continue
            need_z = c_step - 2
            if a == b:
                cnt = min(rem[center - c_step], rem[center + a] // 2, rem[center] // need_z)
            else:
                cnt = min(rem[center - c_step], rem[center + a], rem[center + b], rem[center] // need_z)
            for _ in range(cnt):
                # 0 -> +a -> a -> +b -> c_step -> -c_step -> 0; fill rest with 0
                zs[center + a].append(u + center + a)
                zs[center + b].append(u + center + c_step)
                zs[center - c_step].append(u + center)
                for off in range(1, c_step):
                    if off != a:
                        zs[center].append(u + off + center)
                rem[center - c_step] -= 1
                rem[center + a] -= 1
                rem[center + b] -= 1
                rem[center] -= need_z
                u += c_step + 1

    # 6b. Dual 3-cycles {+(a+b), -a, -b} wrapping (a+b-2) copies of {center}
    for a in range(1, center):
        for b in range(a, center):
            c_step = a + b
            if center + c_step > max_w or c_step < 3:
                continue
            need_z = c_step - 2
            if a == b:
                cnt = min(rem[center + c_step], rem[center - a] // 2, rem[center] // need_z)
            else:
                cnt = min(rem[center + c_step], rem[center - a], rem[center - b], rem[center] // need_z)
            for _ in range(cnt):
                # 0 -> +c_step -> c_step -> -b -> a -> -a -> 0; fill rest with 0
                zs[center + c_step].append(u + center + c_step)
                zs[center - b].append(u + center + a)
                zs[center - a].append(u + center)
                for off in range(1, c_step):
                    if off != a:
                        zs[center].append(u + off + center)
                rem[center + c_step] -= 1
                rem[center - a] -= 1
                rem[center - b] -= 1
                rem[center] -= need_z
                u += c_step + 1

    # 7. Remaining unit {center}
    for _ in range(rem[center]):
        zs[center].append(u + center)
        u += 1
    rem[center] = 0

    return all(rem[w] == 0 for w in range(1, max_w + 1))


# ---------------------------------------------------------------------------
# Rosa alpha-inversion (0-centered <-> threshold) & endpoint L2-leaf inflation
# ---------------------------------------------------------------------------

def _zero_to_thresh(n: int, t2: int, arms_zero: LabeledArms) -> AlphaCap:
    """Convert 0-centered alpha (low=[0..t2], c=0) to threshold alpha (c=t2)."""
    hi_sum = n + t2 + 1
    out: LabeledArms = []
    for a, ws in arms_zero:
        na = hi_sum - a
        nws = [(t2 - w, [hi_sum - z for z in zs]) for w, zs in ws]
        out.append((na, nws))
    return n, t2, out


def _thresh_to_zero(cap: AlphaCap) -> AlphaCap:
    """Invert threshold alpha (c=t2, low=[0..t2]) to 0-centered alpha (c=0)."""
    n, t2, arms_th = cap
    hi_sum = n + t2 + 1
    out: LabeledArms = []
    for a, ws in arms_th:
        na = hi_sum - a
        nws = [(t2 - w, [hi_sum - z for z in zs]) for w, zs in ws]
        out.append((na, nws))
    return n, 0, out


def _inflate_max_hub(cap: AlphaCap, arm_idx: int, q: int) -> AlphaCap | None:
    """Attach q >= 0 L2-leaves to arm_idx if its L1 hub has label n_cap."""
    if q == 0:
        return cap
    n, fc, arms = cap
    if arms[arm_idx][0] != n:
        return None
    out: LabeledArms = []
    for i, (a, ws) in enumerate(arms):
        nws = [(w + q, [z + q for z in zs]) for w, zs in ws]
        if i == arm_idx:
            for j in range(q):
                nws.append((j, []))
        out.append((a + q, nws))
    return n + q, fc + q, out


# ---------------------------------------------------------------------------
# Closed-form canonical deterministic orderings (zero permutation search)
# ---------------------------------------------------------------------------

def _canon_orders(seq: Sequence[int]) -> list[tuple[int, ...]]:
    """Return bounded closed-form deterministic orderings: desc, asc, pyramid,
    valley, alternating hi/lo (and reversals), plus cyclic shifts of asc/desc.
    """
    n = len(seq)
    if n == 0:
        return [()]
    asc = sorted(seq)
    desc = list(reversed(asc))
    raw: list[tuple[int, ...]] = [tuple(desc), tuple(asc)]
    if n >= 3:
        pyr = [0] * n
        lo, hi = 0, n - 1
        for i, v in enumerate(asc):
            if i % 2 == 0:
                pyr[lo] = v
                lo += 1
            else:
                pyr[hi] = v
                hi -= 1
        raw.append(tuple(pyr))
        raw.append(tuple(reversed(pyr)))

        val = [0] * n
        lo, hi = 0, n - 1
        for i, v in enumerate(desc):
            if i % 2 == 0:
                val[lo] = v
                lo += 1
            else:
                val[hi] = v
                hi -= 1
        raw.append(tuple(val))
        raw.append(tuple(reversed(val)))

        alt: list[int] = []
        lo, hi = 0, n - 1
        for i in range(n):
            if i % 2 == 0:
                alt.append(desc[lo])
                lo += 1
            else:
                alt.append(desc[hi])
                hi -= 1
        raw.append(tuple(alt))
        raw.append(tuple(reversed(alt)))

        # Cyclic shifts of desc and asc (closed-form rotation permutations)
        for sh in range(1, n):
            raw.append(tuple(desc[sh:] + desc[:sh]))
            raw.append(tuple(asc[sh:] + asc[:sh]))
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for t in raw:
        if t not in seen:
            seen.add(t)
            out.append(t)
    return out


# ---------------------------------------------------------------------------
# Family 1: Cap22 — exact closed-form threshold alpha-cap for m1 = m2 = 2
# ---------------------------------------------------------------------------

def cap_22(arm1: ArmProfile, arm2: ArmProfile) -> AlphaCap | None:
    """Exact closed-form threshold alpha-cap (fc = 4) for 2 arms of length 2."""
    if len(arm1) != 2 or len(arm2) != 2:
        return None
    a, b = arm1
    c, d = arm2
    n = 6 + a + b + c + d
    for (p, q), (r, u), swapped in (((a, b), (c, d), False), ((c, d), (a, b), True)):
        for x, y in ((p, q), (q, p)):
            for v, z0 in ((r, u), (u, r)):
                # Skeleton 1: s0=v, s1=z0 on a2=m; s2=x, s3=y on a1=5
                s0, s1, s2, s3 = v, z0, x, y
                if (s3 - s1) % 2 == 0:
                    s0p = (s3 - s1 + 2) // 2
                    t = s0 - s0p
                    if 0 <= t <= s0 and s0p >= 0:
                        m = n - t
                        opt = 0
                        if s1 >= 2:
                            opt = 1
                        elif s0p >= 1 and s2 >= 1:
                            opt = 2
                        if opt != 0 and m >= 6:
                            zs: dict[int, list[int]] = {
                                0: list(range(m + 1, n + 1)),
                                1: [],
                                2: [],
                                3: [],
                            }
                            r0, r1, r2, r3 = s0p, s1, s2, s3
                            if opt == 1:
                                zs[1].extend((m - 2, m - 1))
                                r1 -= 2
                            else:
                                zs[0].append(m - 2)
                                zs[2].append(m - 1)
                                r0 -= 1
                                r2 -= 1
                            if r3 == r1 + 2 * r0:
                                ud = 4
                                for _ in range(r2):
                                    zs[2].append(ud + 2)
                                    ud += 1
                                for _ in range(r1):
                                    _emit_block_ab(zs, ud, 2, 1, 1)
                                    ud += 2
                                for _ in range(r0):
                                    _emit_block_ab(zs, ud, 2, 2, 1)
                                    ud += 3
                                ra1 = (5, [(2, zs[2]), (3, zs[3])])
                                ra2 = (m, [(0, zs[0]), (1, zs[1])])
                                return n, 4, ([ra2, ra1] if swapped else [ra1, ra2])
                # Skeleton 2: s0=v, s2=z0 on a2=m; s1=x, s3=y on a1=5
                s0, s2, s1, s3 = v, z0, x, y
                if (s3 - s1) % 2 == 0 and s3 >= 1 and s1 >= 1:
                    s0p = (s3 - s1 + 2) // 2
                    t = s0 - s0p
                    m = n - t
                    if 0 <= t <= s0 and s0p >= 1 and m >= 7:
                        zs = {0: list(range(m + 1, n + 1)), 1: [], 2: [], 3: []}
                        zs[3].append(6)
                        zs[0].append(m - 1)
                        zs[1].append(m - 2)
                        r0, r1, r2, r3 = s0p - 1, s1 - 1, s2, s3 - 1
                        if r3 == r1 + 2 * r0:
                            ud = 5
                            for _ in range(r2):
                                zs[2].append(ud + 2)
                                ud += 1
                            for _ in range(r1):
                                _emit_block_ab(zs, ud, 2, 1, 1)
                                ud += 2
                            for _ in range(r0):
                                _emit_block_ab(zs, ud, 2, 2, 1)
                                ud += 3
                            ra1 = (5, [(1, zs[1]), (3, zs[3])])
                            ra2 = (m, [(0, zs[0]), (2, zs[2])])
                            return n, 4, ([ra2, ra1] if swapped else [ra1, ra2])
    return None


# ---------------------------------------------------------------------------
# Family 2: MirrorPyramidCap (NearTwin) — m1 = m2 = k >= 2 sharing k-1 stars
# ---------------------------------------------------------------------------

def cap_near_twin(arm1: ArmProfile, arm2: ArmProfile) -> AlphaCap | None:
    """Exact closed-form MirrorPyramidCap for |arm1| = |arm2| = k >= 2 sharing k-1 entries."""
    k = len(arm1)
    if k < 2 or len(arm2) != k:
        return None
    ca, cb = Counter(arm1), Counter(arm2)
    shared = sorted((ca & cb).elements(), reverse=True)
    if len(shared) < k - 1:
        return None

    cands: list[tuple[int, int, list[int], bool]] = []
    if len(shared) == k:
        for pop_idx in sorted({0, k - 1}):
            val = shared[pop_idx]
            rem = shared[:pop_idx] + shared[pop_idx + 1 :]
            cands.append((val, val, rem, False))
    else:
        ra = next(iter((ca - Counter(shared)).elements()))
        rb = next(iter((cb - Counter(shared)).elements()))
        cands.append((ra, rb, shared, False))
        cands.append((rb, ra, shared, True))

    for x, y, common, swapped in cands:
        if x < 1:
            continue
        t = x - 1
        n = 2 + 2 * k + x + y + 2 * sum(common)
        m = 2 * k + 1 + t

        # Mode (a): all common >= 1 and y >= 1 (unconditional!)
        if y >= 1 and all(s >= 1 for s in common):
            zs = {w: [] for w in range(1, 2 * k + 1)}
            zs[2 * k].extend(range(2 * k + 1, 2 * k + t + 1))
            zs[2 * k].append(m + k)
            _emit_rev_diag(zs, m - k + 1, m + k - 1, k - 1)
            _emit_rev_diag(zs, m + 1, m + 2 * k, k)
            rj = [s - 1 for s in common]
            _emit_symmetric_pyramid(zs, m + k + 1, k, y - 1, rj)
            w1 = [(w, zs[w]) for w in range(k + 1, 2 * k + 1)]
            w2 = [(w, zs[w]) for w in range(1, k + 1)]
            arms_z = [(n, w2), (m, w1)] if swapped else [(m, w1), (n, w2)]
            return _zero_to_thresh(n, 2 * k, arms_z)

        # Mode (b): single centered window of length k-1 on D_bot (allows outer zeros!)
        rad = (k - 1) // 2
        need_y = 1 if (k - 1) % 2 == 1 else 0
        if y >= need_y and all(common[i] >= 1 for i in range(rad)):
            rj = list(common)
            for i in range(rad):
                rj[i] -= 1
            if all(rj[i] >= rj[i + 1] for i in range(len(rj) - 1)):
                zs = {w: [] for w in range(1, 2 * k + 1)}
                zs[2 * k].extend(range(2 * k + 1, 2 * k + t + 1))
                zs[2 * k].append(m + k)
                if need_y == 1:
                    _emit_odd_window(zs, m - k + 1, k, rad)
                else:
                    _emit_even_punc_window(zs, m - k + 1, k, rad)
                _emit_symmetric_pyramid(zs, m + 1, k, y - need_y, rj)
                w1 = [(w, zs[w]) for w in range(k + 1, 2 * k + 1)]
                w2 = [(w, zs[w]) for w in range(1, k + 1)]
                arms_z = [(n, w2), (m, w1)] if swapped else [(m, w1), (n, w2)]
                return _zero_to_thresh(n, 2 * k, arms_z)
    return None


# ---------------------------------------------------------------------------
# Family 3: CapLK — general contiguous-split 2-arm (k, l) alpha-cap
# ---------------------------------------------------------------------------

def _bot_tiles(length: int, shift: int, max_w: int) -> list[tuple[str, tuple[int, ...]]]:
    """Closed-form tiles for D = [u..u+length-1] -> Z = [u+shift..u+shift+length-1]."""
    if length == 0:
        return [("empty", ())]
    tiles: list[tuple[str, tuple[int, ...]]] = []
    # (1) Constant shift: `length` copies of w = shift
    if 1 <= shift <= max_w:
        tiles.append(("const", (shift,) * length))
    # (2) Reversed diagonal centered at shift: {shift + length - 1 - 2i}
    hi_r = shift + length - 1
    lo_r = shift - (length - 1)
    if lo_r >= 1 and hi_r <= max_w and length >= 2:
        tiles.append(("revdiag", tuple(hi_r - 2 * i for i in range(length))))
    # (3) Odd / even-punctured window centered at shift
    q = length // 2
    if length >= 2 and shift - q >= 1 and shift + q <= max_w:
        if length % 2 == 1:
            tiles.append(("oddw", tuple(range(shift - q, shift + q + 1))))
        else:
            tiles.append(("evenp", tuple(w for w in range(shift - q, shift + q + 1) if w != shift)))
    # (4) Top-anchor (u + (shift + length - 1) = u + shift + length - 1) + inner tile of (length-1, shift-1)
    top_w = shift + length - 1
    if length >= 3 and top_w <= max_w and shift >= 2:
        in_len = length - 1
        in_sh = shift - 1
        q2 = in_len // 2
        if in_sh - q2 >= 1 and in_sh + q2 <= max_w:
            if in_len % 2 == 1:
                tiles.append(("top+odd", (top_w,) + tuple(range(in_sh - q2, in_sh + q2 + 1))))
            else:
                tiles.append(
                    ("top+evenp", (top_w,) + tuple(w for w in range(in_sh - q2, in_sh + q2 + 1) if w != in_sh))
                )
        if in_sh - (in_len - 1) >= 1 and in_sh + (in_len - 1) <= max_w:
            tiles.append(("top+rev", (top_w,) + tuple(in_sh + in_len - 1 - 2 * i for i in range(in_len))))
    return tiles


def _emit_bot_tile(zs: dict[int, list[int]], u: int, length: int, shift: int, kind: str) -> None:
    if kind == "empty":
        return
    if kind == "const":
        for i in range(length):
            zs[shift].append(u + i + shift)
    elif kind == "revdiag":
        _emit_rev_diag(zs, u, u + shift + length - 1, length)
    elif kind == "oddw":
        _emit_odd_window(zs, u, shift, length // 2)
    elif kind == "evenp":
        _emit_even_punc_window(zs, u, shift, length // 2)
    elif kind == "top+odd":
        top_w = shift + length - 1
        zs[top_w].append(u + top_w)
        _emit_odd_window(zs, u + 1, shift - 1, (length - 1) // 2)
    elif kind == "top+evenp":
        top_w = shift + length - 1
        zs[top_w].append(u + top_w)
        _emit_even_punc_window(zs, u + 1, shift - 1, (length - 1) // 2)
    elif kind == "top+rev":
        top_w = shift + length - 1
        zs[top_w].append(u + top_w)
        _emit_rev_diag(zs, u + 1, u + shift + length - 2, length - 1)


def _cap_lk_ordered(A: ArmProfile, B: ArmProfile, prefer_t0: bool = False) -> AlphaCap | None:
    """|A| = k >= 2, |B| = l >= 2. 0-centered alpha: a2=n -> [1..l] (B), a1=k+l+1+t -> [l+1..k+l] (A)."""
    k, l = len(A), len(B)
    if k < 2 or l < 2:
        return None
    t2 = k + l
    n = 2 + t2 + sum(A) + sum(B)
    bots = _bot_tiles(l, l + 1, t2)
    if not bots:
        return None

    # Canonical orders of A (choose distinct x for t-absorber w = t2)
    pAs: list[tuple[int, ...]] = []
    seen_a: set[tuple[int, ...]] = set()
    seen_x: set[int] = set()
    for xi in range(k):
        x = A[xi]
        if x in seen_x:
            continue
        seen_x.add(x)
        rest = A[:xi] + A[xi + 1 :]
        for o in _canon_orders(rest):
            tup = o + (x,)
            if tup not in seen_a:
                seen_a.add(tup)
                pAs.append(tup)

    # Canonical orders of B (choose distinct y for shift-0 center w = l)
    pBs: list[tuple[int, ...]] = []
    seen_b: set[tuple[int, ...]] = set()
    seen_y: set[int] = set()
    for yi in range(l):
        y = B[yi]
        if y in seen_y:
            continue
        seen_y.add(y)
        rest = B[:yi] + B[yi + 1 :]
        for o in _canon_orders(rest):
            tup = o + (y,)
            if tup not in seen_b:
                seen_b.add(tup)
                pBs.append(tup)

    for pA in pAs:
        # Precompute A contribution to sum (w - l) * s_w
        sum_a = sum((i + 1) * pA[i] for i in range(k))
        s_top = pA[k - 1]
        for pB in pBs:
            sum_b = sum((i + 1 - l) * pB[i] for i in range(l))
            num = sum_a + sum_b - l
            if num % k != 0:
                continue
            t = num // k
            if prefer_t0 and t != 0:
                continue
            if not (0 <= t <= s_top):
                continue
            sp = [0] + list(pB) + list(pA)
            sp[t2] -= t
            for bkind, bw in bots:
                r = list(sp)
                ok = True
                for w in bw:
                    if r[w] < 1:
                        ok = False
                        break
                    r[w] -= 1
                if not ok:
                    continue
                m = t2 + 1 + t
                zs: dict[int, list[int]] = {w: [] for w in range(1, t2 + 1)}
                zs[t2].extend(range(t2 + 1, t2 + 1 + t))
                _emit_bot_tile(zs, m - l, l, l + 1, bkind)
                if _tile_zero_shift(zs, m + 1, l, r, t2):
                    w1 = [(w, zs[w]) for w in range(l + 1, t2 + 1)]
                    w2 = [(w, zs[w]) for w in range(1, l + 1)]
                    return _zero_to_thresh(n, t2, [(m, w1), (n, w2)])
    return None


def cap_lk(arm1: ArmProfile, arm2: ArmProfile, prefer_t0_idx: int = -1) -> AlphaCap | None:
    if prefer_t0_idx == 0:
        return _cap_lk_ordered(arm1, arm2, prefer_t0=True)
    if prefer_t0_idx == 1:
        res = _cap_lk_ordered(arm2, arm1, prefer_t0=True)
        return (res[0], res[1], [res[2][1], res[2][0]]) if res is not None else None
    res = _cap_lk_ordered(arm1, arm2)
    if res is not None:
        return res
    if arm1 != arm2:
        res = _cap_lk_ordered(arm2, arm1)
        if res is not None:
            return res[0], res[1], [res[2][1], res[2][0]]
    return None


# ---------------------------------------------------------------------------
# Family 4: Split1v2 — general 3-arm (l vs k1 + k2, k1 >= 2) alpha-cap
# ---------------------------------------------------------------------------

def cap_split_1_vs_2_gen(
    A: ArmProfile, B1: ArmProfile, B2: ArmProfile
) -> AlphaCap | None:
    """0-centered alpha-cap for A (len l >= 1), B1 (len k1 >= 2), B2 (len k2 >= 1).

    a_hi = n -> [1..l] (A), b1 = t2+1+t -> [t2-k1+1..t2] (B1),
    b2 = t2+2+t -> [l+1..t2-k1] (B2), t2 = l + k1 + k2, k = k1 + k2.
    Single bottom d-hole d* = t + k1 + 1 pairs with z* = m + 2 via w* = t2 + 2 - k1.
    D_bot = [m-l+1..m-1] -> Z_bot = [m+3..m+l+1] (len l-1, shift l+2).
    D_main = [m+2..n-l-1] -> Z_main = [m+l+2..n-1] (pure shift l).
    """
    l, k1, k2 = len(A), len(B1), len(B2)
    if l < 1 or k1 < 2 or k2 < 1:
        return None
    k = k1 + k2
    t2 = l + k
    n = 3 + t2 + sum(A) + sum(B1) + sum(B2)
    wstar = t2 + 2 - k1  # in [t2 - k1 + 1 .. t2] (B1)
    bots = _bot_tiles(l - 1, l + 2, t2)
    if not bots:
        return None

    # First check fast closed-form k1 = 2, l = k near-mirror specialization (handles huge k)
    if k1 == 2 and l == k and k >= 3:
        extra = Counter({2 * k - 2 * i: 1 for i in range(k - 1)})
        extra[2 * k] += 1
        for x, b in ((B1[0], B1[1]), (B1[1], B1[0])):
            if x < 2:
                continue
            t = x - 2
            m = 2 * k + 1 + t
            ca = Counter(A)
            if ca[b] < 1:
                continue
            ca[b] -= 1
            seen_c: set[int] = set()
            for c_hi in B2:
                if c_hi in seen_c or c_hi < 1 or ca[c_hi - 1] < 1:
                    continue
                seen_c.add(c_hi)
                ca2 = Counter(ca)
                cb2 = Counter(B2)
                cb2[c_hi] -= 1
                ca2[c_hi - 1] -= 1
                if any(ca2[v] < cnt for v, cnt in cb2.items()):
                    continue
                ca2 -= cb2
                y = next(iter(ca2.elements()))
                if y < extra[k]:
                    continue
                mid_vals = sorted(cb2.elements(), reverse=True)
                s = [0] * (t2 + 1)
                s[2 * k] = x
                s[2 * k - 1] = b
                s[1] = b
                s[2 * k - 2] = c_hi
                s[2] = c_hi - 1
                s[k] = y
                for idx, val in enumerate(mid_vals):
                    s[k + idx + 1] = val
                    s[k - idx - 1] = val
                r = list(s)
                r[2 * k] -= t
                if any(r[w] < cnt for w, cnt in extra.items()):
                    continue
                for w, cnt in extra.items():
                    r[w] -= cnt
                zs: dict[int, list[int]] = {w: [] for w in range(1, t2 + 1)}
                zs[2 * k].extend(range(t2 + 1, t2 + 1 + t))
                zs[2 * k].append(m + 2)
                _emit_rev_diag(zs, m - k + 1, m + k + 1, k - 1)
                if _tile_zero_shift(zs, m + 2, k, r, t2):
                    wA = [(w, zs[w]) for w in range(1, k + 1)]
                    wB1 = [(2 * k - 1, zs[2 * k - 1]), (2 * k, zs[2 * k])]
                    wB2 = [(w, zs[w]) for w in range(k + 1, 2 * k - 1)]
                    return _zero_to_thresh(n, t2, [(n, wA), (m, wB1), (m + 1, wB2)])

    # General canonical-order specialization (only desc/asc/pyramid/valley to stay ultra-fast)
    def _small_orders(seq: Sequence[int]) -> list[tuple[int, ...]]:
        return _canon_orders(seq)[:4]

    # Pick x for w=t2 in B1, rest of B1 in _small_orders
    pB1s: list[tuple[int, ...]] = []
    seen1: set[int] = set()
    for xi in range(k1):
        x = B1[xi]
        if x in seen1:
            continue
        seen1.add(x)
        rest = B1[:xi] + B1[xi + 1 :]
        for o in _small_orders(rest):
            pB1s.append(o + (x,))
    pB2s = _small_orders(B2)
    pAs: list[tuple[int, ...]] = []
    seen_y: set[int] = set()
    for yi in range(l):
        y = A[yi]
        if y in seen_y:
            continue
        seen_y.add(y)
        rest = A[:yi] + A[yi + 1 :]
        for o in _small_orders(rest):
            pAs.append(o + (y,))

    rhs_const = (wstar - l) + 2 * (l - 1)
    for pB1 in pB1s:
        s_top = pB1[k1 - 1]
        sum_b1 = sum((k2 + i + 1) * pB1[i] for i in range(k1))
        for pB2 in pB2s:
            sum_b2 = sum((i + 1) * pB2[i] for i in range(k2))
            for pA in pAs:
                sum_a = sum((i + 1 - l) * pA[i] for i in range(l))
                num = sum_a + sum_b2 + sum_b1 - rhs_const
                if num % k != 0:
                    continue
                t = num // k
                if not (0 <= t <= s_top):
                    continue
                sp = [0] + list(pA) + list(pB2) + list(pB1)
                sp[t2] -= t
                if sp[wstar] < 1:
                    continue
                sp[wstar] -= 1
                for bkind, bw in bots:
                    r = list(sp)
                    ok = True
                    for w in bw:
                        if r[w] < 1:
                            ok = False
                            break
                        r[w] -= 1
                    if not ok:
                        continue
                    m = t2 + 1 + t
                    zs = {w: [] for w in range(1, t2 + 1)}
                    zs[t2].extend(range(t2 + 1, t2 + 1 + t))
                    zs[wstar].append(m + 2)
                    _emit_bot_tile(zs, m - l + 1, l - 1, l + 2, bkind)
                    if _tile_zero_shift(zs, m + 2, l, r, t2):
                        wA = [(w, zs[w]) for w in range(1, l + 1)]
                        wB2 = [(w, zs[w]) for w in range(l + 1, l + k2 + 1)]
                        wB1 = [(w, zs[w]) for w in range(l + k2 + 1, t2 + 1)]
                        return _zero_to_thresh(n, t2, [(n, wA), (m, wB1), (m + 1, wB2)])
    return None


# ---------------------------------------------------------------------------
# Family 5: Proved constant-size threshold alpha-caps (infinite via T_0 + q!)
# ---------------------------------------------------------------------------

def _canon_arm(arm: Sequence[int]) -> ArmProfile:
    return tuple(sorted(arm, reverse=True))


_FIXED_CAPS: tuple[tuple[tuple[ArmProfile, ...], AlphaCap], ...] = (
    # Ordered by descending arm count so larger caps match before sub-caps (e.g. U2_cap before V_cap).
    # U2_cap (24 edges): ([1,1,1,1,0,0], [1,1,0,0], [0,0], [0,0]), fc = 14 (hub 24 = n allows +q 0s)
    (
        ((1, 1, 1, 1, 0, 0), (1, 1, 0, 0), (0, 0), (0, 0)),
        (
            24,
            14,
            [
                (18, [(2, [22]), (3, [20]), (4, [17]), (10, [16]), (9, []), (11, [])]),
                (24, [(0, [21]), (1, [23]), (5, []), (6, [])]),
                (15, [(12, []), (13, [])]),
                (19, [(7, []), (8, [])]),
            ],
        ),
    ),
    # U2_3cap (13 edges): ([1,1,0,0], [0,0], [0,0]), fc = 8 (hub 13 = n allows +q 0s)
    (
        ((1, 1, 0, 0), (0, 0), (0, 0)),
        (
            13,
            8,
            [
                (13, [(0, [12]), (2, [11]), (3, []), (6, [])]),
                (9, [(1, []), (5, [])]),
                (10, [(4, []), (7, [])]),
            ],
        ),
    ),
    # V_cap (18 edges): ([1,1,1,1,0,0], [1,1,0,0]), fc = 10
    (
        ((1, 1, 1, 1, 0, 0), (1, 1, 0, 0)),
        (
            18,
            10,
            [
                (17, [(0, [18]), (1, [13]), (2, [12]), (6, [15]), (3, []), (4, [])]),
                (11, [(8, [16]), (9, [14]), (5, []), (7, [])]),
            ],
        ),
    ),
    # V_cap_eq4 (16 edges): ([1,1,1,1], [1,1,0,0]), fc = 8 (hub 16 = n allows +q 0s)
    (
        ((1, 1, 1, 1), (1, 1, 0, 0)),
        (
            16,
            8,
            [
                (9, [(2, [12]), (4, [10]), (6, [15]), (7, [11])]),
                (16, [(0, [14]), (1, [13]), (3, []), (5, [])]),
            ],
        ),
    ),
)


# ---------------------------------------------------------------------------
# Unified cap builders (with +q L2-leaf inflation on n-labeled hub)
# ---------------------------------------------------------------------------

def _build_2arm_cap_raw(a1: ArmProfile, a2: ArmProfile, prefer_t0_idx: int = -1) -> AlphaCap | None:
    if prefer_t0_idx == -1:
        if len(a1) == 2 and len(a2) == 2:
            res = cap_22(a1, a2)
            if res is not None:
                return res
        if len(a1) == len(a2):
            res = cap_near_twin(a1, a2)
            if res is not None:
                return res
    else:
        if len(a1) == 2 and len(a2) == 2:
            res = cap_22(a1, a2)
            if res is not None and res[2][prefer_t0_idx][0] == res[0]:
                return res
        if len(a1) == len(a2):
            res = cap_near_twin(a1, a2)
            if res is not None and res[2][prefer_t0_idx][0] == res[0]:
                return res
    return cap_lk(a1, a2, prefer_t0_idx=prefer_t0_idx)


def build_2arm_cap(a1: ArmProfile, a2: ArmProfile) -> AlphaCap | None:
    """Build a threshold alpha-cap for (a1, a2), allowing +q L2-leaf stripping on one arm."""
    res = _build_2arm_cap_raw(a1, a2)
    if res is not None:
        return res
    for strip_idx in (0, 1):
        arr = [a1, a2]
        z_cnt = arr[strip_idx].count(0)
        for q in range(1, z_cnt + 1):
            base_arm = tuple(sorted(arr[strip_idx], reverse=True)[:-q])
            if len(base_arm) < 2:
                break
            other = arr[1 - strip_idx]
            pair = (base_arm, other) if strip_idx == 0 else (other, base_arm)
            base_cap = _build_2arm_cap_raw(*pair, prefer_t0_idx=strip_idx)
            if base_cap is not None:
                inf = _inflate_max_hub(base_cap, strip_idx, q)
                if inf is not None:
                    return inf
    return None


def build_3arm_cap(a1: ArmProfile, a2: ArmProfile, a3: ArmProfile) -> AlphaCap | None:
    arms = (a1, a2, a3)
    for hi in (0, 1, 2):
        rem = [i for i in (0, 1, 2) if i != hi]
        for b1i, b2i in ((rem[0], rem[1]), (rem[1], rem[0])):
            if len(arms[b1i]) < 2:
                continue
            res = cap_split_1_vs_2_gen(arms[hi], arms[b1i], arms[b2i])
            if res is not None:
                ordered: LabeledArms = [(0, []), (0, []), (0, [])]
                ordered[hi] = res[2][0]
                ordered[b1i] = res[2][1]
                ordered[b2i] = res[2][2]
                return res[0], res[1], ordered
    return None



# ---------------------------------------------------------------------------
# Import-time first-principles verification of all 4 constant-size caps
# ---------------------------------------------------------------------------

def _verify_fixed_caps() -> None:
    """Verify every `_FIXED_CAPS` entry is a valid threshold alpha-labeling (`fc = t_2`)."""
    for cap_idx, (req_profiles, (n_cap, fc, cap_arms)) in enumerate(_FIXED_CAPS):
        if len(req_profiles) != len(cap_arms):
            raise ValueError(f"_FIXED_CAPS[{cap_idx}]: arm count mismatch")
        t2 = sum(len(p) for p in req_profiles)
        if fc != t2:
            raise ValueError(f"_FIXED_CAPS[{cap_idx}]: fc={fc} != t2={t2}")
        verts: list[int] = [fc]
        diffs: list[int] = []
        for req_p, (a_lab, w_labs) in zip(req_profiles, cap_arms):
            got_p = tuple(sorted((len(zs) for _, zs in w_labs), reverse=True))
            if got_p != req_p:
                raise ValueError(f"_FIXED_CAPS[{cap_idx}]: profile {got_p} != {req_p}")
            if not (fc < a_lab <= n_cap):
                raise ValueError(f"_FIXED_CAPS[{cap_idx}]: hub {a_lab} not in ({fc}..{n_cap}]")
            verts.append(a_lab)
            diffs.append(a_lab - fc)
            for w_lab, z_labs in w_labs:
                if not (0 <= w_lab < fc):
                    raise ValueError(f"_FIXED_CAPS[{cap_idx}]: w {w_lab} not in [0..{fc})")
                verts.append(w_lab)
                diffs.append(a_lab - w_lab)
                for z_lab in z_labs:
                    if not (fc < z_lab <= n_cap):
                        raise ValueError(f"_FIXED_CAPS[{cap_idx}]: z {z_lab} not in ({fc}..{n_cap}]")
                    verts.append(z_lab)
                    diffs.append(z_lab - w_lab)
        if len(verts) != n_cap + 1 or set(verts) != set(range(n_cap + 1)):
            raise ValueError(f"_FIXED_CAPS[{cap_idx}]: vertex labels do not biject [0..{n_cap}]")
        if len(diffs) != n_cap or set(diffs) != set(range(1, n_cap + 1)):
            raise ValueError(f"_FIXED_CAPS[{cap_idx}]: edge diffs do not biject [1..{n_cap}]")


_verify_fixed_caps()

_FIXED_CAP_NAMES: tuple[str, ...] = ("U2_cap", "U2_3cap", "V_cap", "V_cap_eq4")


# ---------------------------------------------------------------------------
# Labeled-edge helpers & Master Theorem: Alpha-Inversion Center-Gluing
# ---------------------------------------------------------------------------

def _cap_to_labeled_edges(cap: AlphaCap) -> list[LabeledEdge]:
    _, fc, cap_arms = cap
    edges: list[LabeledEdge] = []
    for a_lab, w_labs in cap_arms:
        edges.append((fc, a_lab))
        for w_lab, z_labs in w_labs:
            edges.append((a_lab, w_lab))
            for z_lab in z_labs:
                edges.append((w_lab, z_lab))
    return edges


def _adj_to_edges(adj: dict[int, set[int]]) -> list[LabeledEdge]:
    out: list[LabeledEdge] = []
    for u, nbrs in adj.items():
        for v in nbrs:
            if u < v:
                out.append((u, v))
    return out


def _normalize_zero_center(
    n0: int, center_lbl: int, edges: Iterable[LabeledEdge]
) -> tuple[int, tuple[LabeledEdge, ...]] | None:
    if center_lbl == 0:
        return n0, tuple((int(u), int(v)) for u, v in edges)
    if center_lbl == n0:
        return n0, tuple((n0 - int(u), n0 - int(v)) for u, v in edges)
    return None


def _glue_plan(
    tag: str,
    tk: kc.CanonKey,
    cap: AlphaCap,
    n0: int,
    core_edges_c0: Sequence[LabeledEdge],
    r: int,
) -> Plan | None:
    """Glue threshold alpha-cap `cap` onto 0-centered core + `r` center leaves, and verify."""
    n1, fc1, cap_arms = cap
    n0_p = n0 + r
    n_tot = n1 + n0_p
    edges: list[LabeledEdge] = [(fc1 + u, fc1 + v) for u, v in core_edges_c0]
    for idx in range(r):
        edges.append((fc1, fc1 + n0 + 1 + idx))
    for a_lab, w_labs in cap_arms:
        edges.append((fc1, a_lab + n0_p))
        for w_lab, z_labs in w_labs:
            edges.append((a_lab + n0_p, w_lab))
            for z_lab in z_labs:
                edges.append((w_lab, z_lab + n0_p))
    return _verify_plan(tag, tk, n_tot, fc1, edges)


def _verify_plan(
    tag: str,
    tk: kc.CanonKey,
    n: int,
    center_lbl: int,
    edges: Sequence[LabeledEdge],
) -> Plan | None:
    """Verify exact gracefulness (`{0..n}` vertices, `{1..n}` diffs) and `CanonKey` match."""
    if len(edges) != n:
        return None
    diffs = {abs(u - v) for u, v in edges}
    if len(diffs) != n or min(diffs, default=0) != 1 or max(diffs, default=0) != n:
        return None
    chk = kc.adj_to_canon_d6_center(n, list(edges))
    if chk is None or chk[0] != tk or chk[1] != center_lbl:
        return None
    return (tag, n, center_lbl, tuple(edges))


def _solve_core_zero_centered(
    rem_profiles: Sequence[ArmProfile],
    cache: dict[tuple[ArmProfile, ...], tuple[str, int, tuple[LabeledEdge, ...]] | None],
    *,
    allow_v6_core: bool = True,
) -> tuple[str, int, tuple[LabeledEdge, ...]] | None:
    """Solve strictly smaller core `T_0` (`r = 0`) with `f(c) in {0, n_0}`.

    Strictly non-recursive: never calls `alpha_glue` or
    `extended_labeling._select_with_skiptape`, and skips `doubled_forest` and
    `two_cursor`.
    """
    key = tuple(sorted(rem_profiles, key=lambda p: (len(p), p)))

    # 1. Pure Alpha U Alpha via our own 2/3-arm 0-centered alpha-caps
    if len(key) == 2:
        th = build_2arm_cap(key[0], key[1])
        if th is not None:
            zcap = _thresh_to_zero(th)
            return "alpha2", zcap[0], tuple(_cap_to_labeled_edges(zcap))
    elif len(key) == 3:
        th = build_3arm_cap(key[0], key[1], key[2])
        if th is not None:
            zcap = _thresh_to_zero(th)
            return "alpha3", zcap[0], tuple(_cap_to_labeled_edges(zcap))

    if not allow_v6_core:
        return None
    if sum(1 for p in key if p and p[0] >= 1) < 2:
        return None
    if key in cache:
        return cache[key]

    n0 = sum(1 + len(p) + sum(p) for p in key)

    # 2a. ShiftReflect fast-path (O(n), Lean-4-proved; runs before base/ext)
    sr_plan = _sr_select(key, 0)
    if sr_plan is not None:
        norm = _normalize_zero_center(sr_plan[1], sr_plan[2], sr_plan[3])
        if norm is not None:
            res = (f"sr_{sr_plan[0]}", norm[0], norm[1])
            cache[key] = res
            return res

    # 2b. Fast non-doubled v6.0.0 core dispatch (mirrors extended_labeling minus DF/TC)
    canon_edges = kc.build_canonical_edges(0, key)
    if _base_in_scope(canon_edges):
        flab = _base_construct(canon_edges)
        le = [(int(flab[u]), int(flab[v])) for u, v in canon_edges]
        norm = _normalize_zero_center(n0, int(flab[0]), le)
        res = ("base", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext

    orig, pbs = ext._parse(canon_edges)
    pbs_t = tuple(pbs)

    rt = ext._select(pbs, 0)
    if rt is not None:
        flab = ext._construct_from_route(canon_edges, orig, pbs, 0, rt)
        le = [(int(flab[u]), int(flab[v])) for u, v in canon_edges]
        norm = _normalize_zero_center(n0, int(flab[0]), le)
        res = (f"ext_{rt[0]}", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    s62 = _s62_select(pbs_t, 0)
    if s62 is not None:
        adj, cl = _s62_build(s62)
        norm = _normalize_zero_center(n0, int(cl), _adj_to_edges(adj))
        res = ("s62", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    st = _st_select(pbs_t, 0)
    if st is not None:
        adj, cl = _st_build(st)
        norm = _normalize_zero_center(n0, int(cl), _adj_to_edges(adj))
        res = ("st", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    kc_plan = _kc_select(pbs_t, 0)
    if kc_plan is not None:
        norm = _normalize_zero_center(kc_plan[1], kc_plan[2], kc_plan[3])
        res = (f"kc_{kc_plan[0]}", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    kc_sr = _kc_select_sr(pbs_t, 0)
    if kc_sr is not None:
        norm = _normalize_zero_center(kc_sr[1], kc_sr[2], kc_sr[3])
        res = (f"kcsr_{kc_sr[0]}", norm[0], norm[1]) if norm is not None else None
        cache[key] = res
        return res

    cache[key] = None
    return None


def _try_fixed_caps(
    tk: kc.CanonKey,
    r: int,
    arms: Sequence[ArmProfile],
    cache: dict[tuple[ArmProfile, ...], tuple[str, int, tuple[LabeledEdge, ...]] | None],
    *,
    allow_v6_core: bool = True,
) -> Plan | None:
    D = len(arms)
    for cap_name, (req_profiles, base_cap) in zip(_FIXED_CAP_NAMES, _FIXED_CAPS):
        r_len = len(req_profiles)
        if D < r_len + 2:
            continue
        n_base, _, base_arms = base_cap
        max_hub_idx = -1
        for si, (a_lab, _) in enumerate(base_arms):
            if a_lab == n_base:
                max_hub_idx = si
                break
        avail = list(range(D))
        ok = True
        for si, rp in enumerate(req_profiles):
            if si == max_hub_idx:
                continue
            found = -1
            for idx in avail:
                if arms[idx] == rp:
                    found = idx
                    break
            if found == -1:
                ok = False
                break
            avail.remove(found)
        if not ok:
            continue
        q_inflate = 0
        if max_hub_idx != -1:
            rp = req_profiles[max_hub_idx]
            rp_pos = tuple(x for x in rp if x > 0)
            rp_z = rp.count(0)
            found = -1
            best_q = -1
            for idx in avail:
                ap = arms[idx]
                if tuple(x for x in ap if x > 0) == rp_pos and ap.count(0) >= rp_z:
                    q_cur = ap.count(0) - rp_z
                    if best_q == -1 or q_cur < best_q:
                        best_q = q_cur
                        found = idx
            if found == -1:
                continue
            q_inflate = best_q
            avail.remove(found)
        cap = _inflate_max_hub(base_cap, max_hub_idx, q_inflate) if q_inflate > 0 else base_cap
        if cap is None:
            continue
        rem_arms = [arms[i] for i in avail]
        core = _solve_core_zero_centered(rem_arms, cache, allow_v6_core=allow_v6_core)
        if core is not None:
            ctag, n0, cedges = core
            tag = f"fixed_{cap_name}{'_q' if q_inflate > 0 else ''}_{ctag}"
            plan = _glue_plan(tag, tk, cap, n0, cedges, r)
            if plan is not None:
                return plan
    return None


def _select_plan(
    bs: Sequence[Sequence[int]],
    r: int,
    *,
    allow_fixed_caps: bool = True,
    allow_v6_core: bool = True,
) -> Plan | None:
    if r < 0:
        return None
    tk = kc.canon_key(r, bs)
    if not kc.is_diam6_key(tk):
        return None
    arms = sorted((_canon_arm(b) for b in tk[1]), key=lambda p: (len(p), p))
    D = len(arms)
    if D < 2:
        return None

    # Direct 0-centered alpha-cap for D in {2, 3} (plus free r center leaves)
    if D == 2:
        th = build_2arm_cap(arms[0], arms[1])
        if th is not None:
            zcap = _thresh_to_zero(th)
            edges = _cap_to_labeled_edges(zcap)
            for idx in range(r):
                edges.append((0, zcap[0] + 1 + idx))
            return _verify_plan("direct_alpha2", tk, zcap[0] + r, 0, edges)
        return None
    if D == 3:
        th = build_3arm_cap(arms[0], arms[1], arms[2])
        if th is not None:
            zcap = _thresh_to_zero(th)
            edges = _cap_to_labeled_edges(zcap)
            for idx in range(r):
                edges.append((0, zcap[0] + 1 + idx))
            return _verify_plan("direct_alpha3", tk, zcap[0] + r, 0, edges)
        return None

    cache: dict[tuple[ArmProfile, ...], tuple[str, int, tuple[LabeledEdge, ...]] | None] = {}

    # 1. Fixed constant-size threshold alpha-caps (+q L2-leaf inflation on n-hub)
    if allow_fixed_caps:
        plan = _try_fixed_caps(tk, r, arms, cache, allow_v6_core=allow_v6_core)
        if plan is not None:
            return plan

    # 2. 2-arm closed-form threshold alpha-caps (Cap22, NearTwin, CapLK + 0-inflation)
    seen2: set[tuple[ArmProfile, ArmProfile]] = set()
    pairs2: list[tuple[int, int, ArmProfile, ArmProfile, int, int]] = []
    for i in range(D):
        for j in range(i + 1, D):
            p1, p2 = arms[i], arms[j]
            if (p1, p2) in seen2:
                continue
            seen2.add((p1, p2))
            pairs2.append((abs(len(p1) - len(p2)), len(p1) + len(p2), p1, p2, i, j))
    pairs2.sort()
    for _, _, p1, p2, i, j in pairs2:
        cap = build_2arm_cap(p1, p2)
        if cap is None:
            continue
        rem_arms = [arms[k] for k in range(D) if k != i and k != j]
        core = _solve_core_zero_centered(rem_arms, cache, allow_v6_core=allow_v6_core)
        if core is not None:
            ctag, n0, cedges = core
            plan = _glue_plan(f"cap2_{ctag}", tk, cap, n0, cedges, r)
            if plan is not None:
                return plan

    # 3. 3-arm closed-form Split1v2 caps (when D >= 5, balanced triples)
    if D >= 5:
        seen3: set[tuple[ArmProfile, ArmProfile, ArmProfile]] = set()
        triples3: list[tuple[int, ArmProfile, ArmProfile, ArmProfile, int, int, int]] = []
        for i in range(D):
            for j in range(i + 1, D):
                for l_idx in range(j + 1, D):
                    p1, p2, p3 = arms[i], arms[j], arms[l_idx]
                    if max(len(p1), len(p2), len(p3)) < 2:
                        continue
                    tkey = (p1, p2, p3)
                    if tkey in seen3:
                        continue
                    seen3.add(tkey)
                    triples3.append((len(p1) + len(p2) + len(p3), p1, p2, p3, i, j, l_idx))
        triples3.sort()
        for _, p1, p2, p3, i, j, l_idx in triples3:
            ls = sorted((len(p1), len(p2), len(p3)))
            if ls[2] - (ls[0] + ls[1]) > 4:
                continue
            cap = build_3arm_cap(p1, p2, p3)
            if cap is None:
                continue
            rem_arms = [arms[k] for k in range(D) if k not in (i, j, l_idx)]
            core = _solve_core_zero_centered(rem_arms, cache, allow_v6_core=allow_v6_core)
            if core is not None:
                ctag, n0, cedges = core
                plan = _glue_plan(f"cap3_{ctag}", tk, cap, n0, cedges, r)
                if plan is not None:
                    return plan

    return None


@lru_cache(maxsize=256)
def select(bs: tuple[tuple[int, ...], ...], r: int) -> Plan | None:
    """Return `(route_tag, n, center_label, labeled_edges)` or `None` outside scope."""
    return _select_plan(bs, r, allow_fixed_caps=True, allow_v6_core=True)


def build(plan: Plan) -> tuple[dict[int, set[int]], int]:
    """Build labeled adjacency and center label from a `select` plan."""
    _, n, center_lbl, edges_tuple = plan
    adj: dict[int, set[int]] = {i: set() for i in range(n + 1)}
    for u, v in edges_tuple:
        adj[u].add(v)
        adj[v].add(u)
    return adj, center_lbl


def construct_graceful_labeling(edges: Iterable[Edge]) -> dict[Hashable, int]:
    """Construct a graceful labeling of a diameter-6 tree via `AlphaGlue` or raise `ValueError`."""
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    es = list(edges)
    orig, bs = ext._parse(es)
    r = len(orig[-1])
    plan = select(tuple(bs), r)
    if plan is None:
        raise ValueError(f"Outside AlphaGlue scope: {bs!r}, r={r}")
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def construct_alpha_glue_labeling(
    edges: Iterable[Edge],
    *,
    allow_fixed_caps: bool = True,
    allow_v6_core: bool = True,
) -> dict[Hashable, int] | None:
    """Return a graceful labeling via `AlphaGlue`, or `None` outside scope (supports ablations)."""
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    es = list(edges)
    if not es:
        return None
    orig, bs = ext._parse(es)
    r = len(orig[-1])
    if allow_fixed_caps and allow_v6_core:
        plan = select(tuple(bs), r)
    else:
        plan = _select_plan(
            bs, r, allow_fixed_caps=allow_fixed_caps, allow_v6_core=allow_v6_core
        )
    if plan is None:
        return None
    return base._map_labeled_adj_to_original(*orig, *build(plan))


def _build_diam6_edges(r: int, branches: Sequence[Sequence[int]]) -> list[tuple[int, int]] | None:
    """Build edge list matching `audit.adversarial_generator.build_diameter6_edges` ordering."""
    if r < 0:
        return None
    shallows = sorted(len(b) for b in branches if not any(s > 0 for s in b))
    arms = [
        (list(b).count(0), tuple(sorted(s for s in b if s > 0)))
        for b in branches
        if any(s > 0 for s in b)
    ]
    if len(arms) < 2 or any(k < 1 for k in shallows):
        return None
    edges: list[tuple[int, int]] = []
    nxt = 1
    for _ in range(r):
        edges.append((0, nxt))
        nxt += 1
    for k in shallows:
        v1 = nxt
        nxt += 1
        edges.append((0, v1))
        for _ in range(k):
            edges.append((v1, nxt))
            nxt += 1
    for p_cnt, stars in arms:
        v1 = nxt
        nxt += 1
        edges.append((0, v1))
        for _ in range(p_cnt):
            edges.append((v1, nxt))
            nxt += 1
        for s_cnt in stars:
            v2 = nxt
            nxt += 1
            edges.append((v1, v2))
            for _ in range(s_cnt):
                edges.append((v2, nxt))
                nxt += 1
    return edges


def solve_tree(r: int, branches: Sequence[Sequence[int]]) -> dict[Hashable, int] | None:
    """Convenience entry point matching `(r, branches)` -> labeling (center = vertex 0)."""
    edges = _build_diam6_edges(r, branches)
    if edges is None:
        return None
    return construct_alpha_glue_labeling(edges)
