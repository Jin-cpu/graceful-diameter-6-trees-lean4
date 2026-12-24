"""Exact test of the fixed balanced columns on the two smallest obstructions.

This is independent of the pathway search. In particular, the second
enumerator permits any bijection of the remaining labels to the leaves.
"""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs.superdock62_return import small_core_edges


def layouts(n, keep):
    """Fix all root labels and the two strings of five slots.

    The remaining weights start at 3 in either orientation. Rank zero
    carries n, rank one carries 1, rank two carries n−1, and so on.
    """
    d = 4 + keep
    h = d // 2
    roots = [n - j//2 if j % 2 == 0 else (j+1)//2 for j in range(d)]
    need = {1, 2} | set(range(n-(d+5-2)+1, n+1))
    for vertical in (False, True):
        slots = [h+1+j//2 if (j % 2 != vertical) else n-h-1-j//2 for j in range(5)]
        for owners in product(range(d), repeat=5):
            counts = Counter(owners)
            if sorted(counts.values()) != [1, 1, 1, 2]:
                continue
            fixed = [(0, u) for u in roots] + [(roots[j], v) for j, v in zip(owners, slots)]
            if {abs(x-y) for x, y in fixed} == need:
                yield vertical, owners, counts, slots, fixed


def completions(n, fixed, parents, ends):
    labels = set(range(1, n+1)) - {v for _, v in fixed}
    weights = set(range(1, n+1)) - {abs(u-v) for u, v in fixed}
    assert len(labels) == len(weights) == len(parents)

    def fill(cost, free, due, acc):
        if not cost:
            yield fixed + acc
            return
        for i, u in enumerate(cost):
            if i and cost[i-1] == u:
                continue
            for v in ({min(free), max(free)} if ends else {min(free)}):
                w = abs(u-v)
                if w not in due or (ends and w not in (min(due), max(due))):
                    continue
                yield from fill(cost[:i] + cost[i+1:], free - {v}, due - {w}, acc + [(u, v)])

    yield from fill(tuple(parents), labels, weights, [])


def audit(a):
    branches = [(a, a)] + [(3-a,)] * 3
    tree = [()] * 3 + branches
    check(tree, small_core_edges(tree))
    report = {}
    for keep in (1, 3):
        rows = [()] * keep + branches
        n = sum(1 + len(r) + sum(r) for r in rows)
        for vertical, owners, counts, slots, fixed in layouts(n, keep):
            sizes = [a if counts[j] == 2 else 3-a for j in owners]
            parents = [v for v, s in zip(slots, sizes) for _ in range(s)]
            totals = []
            for ends in (True, False):
                seen = set()
                for edges in completions(n, fixed, parents, ends):
                    check(rows, edges)
                    seen.add(tuple(sorted(edges)))
                totals.append(len(seen))
            report[keep, vertical, ''.join(map(str, owners))] = (
                ''.join(map(str, sizes)), *totals)
    print(a, report)
    return report


if __name__ == "__main__":
    assert audit(1) == {
        (1, False, "10143"): ("12122", 0, 0),
        (1, False, "10323"): ("22121", 0, 0),
    }
    assert audit(2) == {
        (1, False, "10143"): ("21211", 0, 0),
        (1, False, "10323"): ("11212", 0, 0),
    }

