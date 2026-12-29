"""Reproduce the finite z=3 two-column enumeration reported in the revision.

This checks only the stated templates for a in {1, 2}, k_low in 3..8,
and the two column orientations. A completion search is exhaustive over the
remaining label bijections for each surviving owner word. It is not a proof
that the corresponding trees have no graceful labeling.
"""

from __future__ import annotations

import collections
import itertools


def enumerate_candidates(a: int, vertical: bool, k_low: int):
    d, h, z = 7, 3, 3
    n = 21 - a
    roots = [n - j // 2 if j % 2 == 0 else (j + 1) // 2 for j in range(d)]
    slots = [
        h + 1 + j // 2 if (j % 2 != vertical) else n - h - 1 - j // 2
        for j in range(5)
    ]
    target = set(range(1, k_low + 1)) | set(range(n - (12 - k_low) + 1, n + 1))
    candidates = []

    for owners in itertools.product(range(d), repeat=5):
        multiplicities = collections.Counter(owners)
        if sorted(multiplicities.values()) != [1, 1, 1, 2]:
            continue
        fixed_edges = [(0, root) for root in roots]
        fixed_edges += [(roots[j], slot) for j, slot in zip(owners, slots)]
        fixed_weights = [abs(u - v) for u, v in fixed_edges]
        if len(set(fixed_weights)) != 12 or set(fixed_weights) != target:
            continue

        sizes = [a if multiplicities[j] == 2 else 3 - a for j in owners]
        parent_labels = [slot for slot, size in zip(slots, sizes) for _ in range(size)]
        free_labels = set(range(1, n + 1)) - {v for _, v in fixed_edges}
        due_weights = set(range(1, n + 1)) - set(fixed_weights)
        assert len(parent_labels) == len(free_labels) == len(due_weights)

        completion = None
        for leaf_labels in itertools.permutations(free_labels):
            weights = [abs(parent - leaf) for parent, leaf in zip(parent_labels, leaf_labels)]
            if len(set(weights)) == len(weights) and set(weights) == due_weights:
                completion = tuple(zip(parent_labels, leaf_labels, weights))
                break
        candidates.append((owners, tuple(slots), tuple(sizes), completion))

    return candidates


def main() -> None:
    totals = {1: collections.Counter(), 2: collections.Counter()}
    candidates_by_a = {1: [], 2: []}

    for a in (1, 2):
        for k_low in range(3, 9):
            for vertical in (False, True):
                candidates = enumerate_candidates(a, vertical, k_low)
                totals[a][k_low] += len(candidates)
                candidates_by_a[a].extend((k_low, vertical, item) for item in candidates)
                print(
                    f"a={a} k_low={k_low} vertical={vertical} "
                    f"candidates={len(candidates)} "
                    f"completed={sum(item[3] is not None for item in candidates)}"
                )

    for a in (1, 2):
        assert totals[a] == {3: 11, 4: 6, 5: 3, 6: 0, 7: 0, 8: 0}
        assert len(candidates_by_a[a]) == 20
        assert all(item[2][3] is None for item in candidates_by_a[a])
        print(f"a={a} totals_by_k={dict(sorted(totals[a].items()))} total=20 completed=0")

    print("PASS: finite template enumeration matches the reported counts for both a values.")


if __name__ == "__main__":
    main()
