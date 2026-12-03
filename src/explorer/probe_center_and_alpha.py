"""Probe f(c)=0, center-label spectrum, alpha-labeling, and almost-alpha labeling
across exhaustive diameter-6 trees and adversarial extremal families.
"""

from __future__ import annotations

import time
from collections import Counter
from diam6 import (
    TreeSig,
    build_tree,
    canonicalize_tree,
    format_tree,
    generate_diameter6_trees,
    is_alpha_labeling,
    alpha_violations,
    tree_stats,
)
from solver import find_alpha_labeling, find_center_label_spectrum, find_graceful


def probe_exhaustive(max_n: int = 14) -> None:
    print(f"=== Exhaustive Diameter-6 Probe (n=6..{max_n}) ===")
    for n in range(6, max_n + 1):
        t0 = time.perf_counter()
        total = 0
        ok_c0 = 0
        timeout_c0 = 0
        fail_c0: list[TreeSig] = []
        ok_alpha = 0
        fail_alpha_cnt = 0
        for sig in generate_diameter6_trees(n):
            total += 1
            tr = build_tree(sig)
            r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
            if r0.found:
                ok_c0 += 1
            elif r0.timed_out:
                timeout_c0 += 1
                fail_c0.append(sig)
            else:
                fail_c0.append(sig)
            if n <= 12:
                ra = find_alpha_labeling(tr, max_nodes=100_000)
                if ra.found:
                    ok_alpha += 1
                else:
                    fail_alpha_cnt += 1
        dt = time.perf_counter() - t0
        alpha_str = f" | alpha={ok_alpha}/{total} (no={fail_alpha_cnt})" if n <= 12 else ""
        print(
            f"n={n:2d}: total={total:5d} | f(c)=0: {ok_c0:5d}/{total:5d} "
            f"(fails={len(fail_c0)}, timeouts={timeout_c0}){alpha_str} [{dt:.2f}s]"
        )
        for s in fail_c0[:10]:
            tr = build_tree(s)
            # Re-verify with huge budget
            r0_big = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=2_000_000)
            if r0_big.found:
                print(f"   (RECOVERED with 2M nodes) {format_tree(s)}")
            else:
                spec = find_center_label_spectrum(tr, max_nodes_per_val=200_000)
                allowed_c = [k for k, v in spec.items() if v]
                st = tree_stats(s)
                print(
                    f"   NO f(c)=0 (timed_out={r0_big.timed_out}): {format_tree(s)} "
                    f"| |A|={st.even_size}, |B|={st.odd_size}, allowed f(c)={allowed_c}"
                )


def build_adversarial_families() -> list[tuple[str, TreeSig]]:
    fams: list[tuple[str, TreeSig]] = []

    # 1. Symmetric depth-3 spiders: k copies of D3(1) (i.e. k paths of length 3 from c)
    for k in range(2, 9):
        fams.append((f"spider_3^{k}", canonicalize_tree([(1,)] * k)))

    # 2. Symmetric k copies of D3(t) for various t
    for t in (2, 3, 4, 5):
        for k in (2, 3, 4):
            fams.append((f"sym_D3({t})^{k}", canonicalize_tree([(t,)] * k)))

    # 3. All-odd L2 stars: D3(1,1), D3(1,1,1), D3(3,3) repeated
    for k in (2, 3, 4):
        fams.append((f"D3(1,1)^{k}", canonicalize_tree([(1, 1)] * k)))
    for k in (2, 3):
        fams.append((f"D3(1,1,1)^{k}", canonicalize_tree([(1, 1, 1)] * k)))
        fams.append((f"D3(3,3)^{k}", canonicalize_tree([(3, 3)] * k)))

    # 4. Many odd depth-2 stars S(1) + 2 copies of D3(1) (classic diameter-4/5 odd-star obstruction!)
    for m in range(1, 9):
        fams.append((f"S(1)^{m}+D3(1)^2", canonicalize_tree([(0,)] * m + [(1,), (1,)])))
    for m in range(1, 7):
        fams.append((f"S(2)^{m}+D3(1)^2", canonicalize_tree([(0, 0)] * m + [(1,), (1,)])))
    for m in range(1, 7):
        fams.append((f"S(3)^{m}+D3(1)^2", canonicalize_tree([(0, 0, 0)] * m + [(1,), (1,)])))

    # 5. Heavily skewed bipartitions:
    #    - huge |A| (many L2 leaves): D3(0,0,0,0,0,1)^2
    fams.append(("skew_high_A_1", canonicalize_tree([(0, 0, 0, 0, 1), (0, 0, 0, 0, 1)])))
    fams.append(("skew_high_A_2", canonicalize_tree([(0, 0, 0, 1)] * 3)))
    #    - huge |B| (many L1 leaves + L3 leaves): L1^6 + D3(5)^2
    fams.append(("skew_high_B_1", canonicalize_tree([()] * 6 + [(5,), (5,)])))
    fams.append(("skew_high_B_2", canonicalize_tree([(4,)] * 4)))

    # 6. Mixed parity nightmare: S(1), S(2), S(3), D3(1), D3(2), D3(1,1), D3(0,1)
    fams.append(("mixed_1", canonicalize_tree([(0,), (0, 0), (1,), (1, 1)])))
    fams.append(("mixed_2", canonicalize_tree([(), (0,), (0, 0), (1,), (2,), (1, 1)])))
    fams.append(("mixed_3", canonicalize_tree([(0,), (0,), (0,), (1, 1), (1, 1)])))

    # 7. Diameter-4 known non-f(c)=0 analog lifted to diameter-6:
    # Recall in diam 4: K_{1,3} subdivided = S(1)^3 (n=6) has f(c)=0? Wait, let's check!
    # What about S(1)^k + D3(1,1)^2?
    for m in range(1, 6):
        fams.append((f"S(1)^{m}+D3(1,1)^2", canonicalize_tree([(0,)] * m + [(1, 1), (1, 1)])))
    for m in range(1, 6):
        fams.append((f"S(1)^{m}+D3(2)^2", canonicalize_tree([(0,)] * m + [(2,), (2,)])))

    return fams


def probe_adversarial() -> None:
    print("\n=== Adversarial Extremal Family Probe ===")
    for name, sig in build_adversarial_families():
        tr = build_tree(sig)
        st = tree_stats(sig)
        r0 = find_graceful(tr, fixed={0: 0}, break_complement_symmetry=False, max_nodes=300_000)
        ra = find_alpha_labeling(tr, max_nodes=150_000) if st.n_edges <= 22 else None
        alpha_s = "N/A" if ra is None else ("YES" if ra.found else ("T/O" if ra.timed_out else "NO"))
        c0_s = "YES" if r0.found else ("T/O" if r0.timed_out else "NO")
        extra = ""
        if not r0.found:
            rg = find_graceful(tr, max_nodes=300_000)
            if rg.found and rg.labels is not None:
                extra = f" -> general graceful YES with f(c)={rg.labels[0]}"
            else:
                extra = f" -> general graceful {'T/O' if rg.timed_out else 'NO!'}"
        elif r0.labels is not None:
            v, orient = alpha_violations(tr, r0.labels)
            extra = f" (alpha_viol={v}, orient={orient})"
        print(
            f"{name:22s} n={st.n_edges:2d} |A|={st.even_size:2d} |B|={st.odd_size:2d} "
            f"d3={st.n_depth3} | f(c)=0:{c0_s:3s} | alpha:{alpha_s:3s}{extra}"
        )


if __name__ == "__main__":
    probe_exhaustive(13)
    probe_adversarial()
