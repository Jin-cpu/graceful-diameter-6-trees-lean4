"""Verify the four-row construction and the new layers in both families."""

from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from audit.check_superdock62_seam import rows
from proofs import superdock62_seam as seam
from proofs import superdock62_uniform as sd


def verify_plan(plan, profile, need_right, need_left):
    order, (kind, alpha, beta) = plan
    assert sorted(order) == [0, 1, 2, 3]
    expected = [profile[j] for j in order]
    point = (0, 0)
    for idx, word in enumerate((alpha, beta)):
        x, y = point
        hits = {point}
        costs = [0]*4
        for c in word:
            k = 2*y if c in "RL" else 2*x-1
            assert 0 <= k < 4
            costs[k] += 1
            x += (c == "R") - (c == "L")
            y += (c == "U") - (c == "D")
            assert 0 <= x <= 2 and 0 <= y <= 2
            hits.add((x, y))
        assert costs == [e[idx] for e in expected]
        point = x, y
        if idx == 0:
            assert x-y in (0, 1)
            if kind == "R":
                assert point == (2, 2)
            elif kind == "L":
                assert point == (0, 0)
            else:
                assert kind == "RL" and (not need_right or (2, 2) in hits)
        else:
            assert point == (2, 2)
            assert kind != "RL" or not need_left or (0, 0) in hits


def fill(a, z, parity, step):
    a += 2*step if a >= 2 else 0
    z += 2*step if z >= 2 else 0
    return [0]*z + [parity+2*(i % 4) for i in range(a)]


def run():
    profiles = [(a, z) for a, z in product(range(4), repeat=2) if (a+z) % 2 == 0]
    counts = Counter()
    checked = maximum = 0

    def verify(branches, edges):
        nonlocal checked, maximum
        check(branches, edges)
        checked += 1
        maximum = max(maximum, len(edges))

    for case in combinations_with_replacement(profiles, 4):
        for right, left in product((False, True), repeat=2):
            plan = sd._plan(case, right, left)
            empty = not any(a or z for a, z in case)
            if not empty and plan is None:
                continue
            counts[int(right), int(left)] += 1
            if plan is not None:
                verify_plan(plan, case, right, left)
            for par, size, orientation in product((1, 2), range(2), range(2)):
                special = [fill(a, z, par, size*(k+1)) for k, (a, z) in enumerate(case)]
                other = [fill(1, 0, par, 0)]*orientation
                if right:
                    other += [fill(2, 1, par, 0), fill(4, 3, par, size)]
                if left:
                    other += [fill(3, 2, par, size), fill(1, 2, par, size)]
                if len(other) % 2 == 0:
                    other.append([0])
                if size:
                    other += [[0]*9, [0]]
                bs = other + special[::-1]
                verify(bs, sd.uniform_edges(bs))

    for k in (*range(32), 99, 512):
        folded = [[1, 1, 0]]*k
        varied = [fill(2+2*(j % 5), 1+2*(j % 3), 1, 0) for j in range(k)]
        for ordinary in (folded, varied):
            for pad in ([], [[1]], [[1, 0, 0]], [[1], [1, 0, 0], [0]*3]):
                extra = ordinary + pad
                odd = extra + [[0]]*(1-len(extra) % 2)
                for t in (1, 2):
                    v = [[t*x for x in row] for row in odd]
                    verify(v+[[]]*4, seam.four_leaf_edges(v))
                    base = rows(1, 3, t)
                    even = extra + [[0]]*(len(extra) % 2)
                    verify([*base, [], [], [], *even], seam.seam_edges(*base, tail=even))
    print("profiles per (right, left)", dict(sorted(counts.items())))
    print("graph checks", checked, "maximum", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
