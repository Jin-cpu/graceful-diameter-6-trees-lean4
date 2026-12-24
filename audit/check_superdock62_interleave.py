"""Independent replay of the expandable two-phase row connectors.

Run from the repository root.  This is a sufficient-family audit and does not
assert that every Superdock 6.2 input has a connector.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs import superdock62_interleave as sd


def replay(word, n):
    """Recompute charges and the endpoint without the constructor's helpers."""
    x = y = 0
    cost = [0] * n
    for c in word:
        if c == "R":
            rank, dx, dy = 2*y, 1, 0
        elif c == "L":
            rank, dx, dy = 2*y, -1, 0
        elif c == "U":
            rank, dx, dy = 2*x-1, 0, 1
        elif c == "D":
            rank, dx, dy = 2*x-1, 0, -1
        else:
            raise AssertionError(c)
        assert 0 <= rank < n, (word, n, x, y, rank)
        cost[rank] += 1
        x, y = x+dx, y+dy
    return cost, (x, y)


def verify(result, core, p, q, o, s):
    ranks, a, b = sd.expand(result)
    assert Counter(ranks) == Counter(core + "I"*p + "J"*q + "O"*o + "S"*s)
    n = len(ranks)
    active, meet = replay(a, n)
    # expand() returns a backwards path in the reflected coordinate system.
    raw = b.translate(str.maketrans("UDRL", "RLUD")) if (n+1) % 2 else b
    raw = raw.translate(str.maketrans("UDRL", "DULR"))
    zeros, back_meet = replay(raw, n)
    assert active == [sd.QUOTA[c][0] for c in ranks]
    assert zeros[::-1] == [sd.QUOTA[c][1] for c in ranks]
    assert meet[0]-meet[1] in (0, 1)
    corner = ((n+1)//2, n//2)
    other = ((back_meet[1], back_meet[0]) if n % 2 == 0 else back_meet)
    assert tuple(corner[i]-other[i] for i in range(2)) == meet


def graph_case(core, p, q, o, s, parity, lift):
    def row(c, i):
        a, z = sd.QUOTA[c]
        if a:
            a += 2 * lift * (1+i % 3)
        if z:
            z += 2 * lift * (1+i % 2)
        return [parity + 2*lift*(j % 4) for j in range(a)] + [0]*z

    even = []
    ordinary = []
    for i, c in enumerate(core + "I"*p + "J"*q + "O"*o + "S"*s):
        r = row(c, i)
        if c in "BCDXY":
            even.append(([v for v in r if v], r.count(0)))
        else:
            ordinary.append(r)
    edges = sd.interleave(even, ordinary, parity == 2)
    if edges is not None:
        check([a + [0]*z for a, z in even] + ordinary, edges)
    return edges


def run(limit=6):
    cores = ["".join(c) for c in combinations_with_replacement("BCDXY", 4)]
    plans = graphs = missing = 0
    by_outer = Counter()
    for p, q, o, s in product(range(limit), range(limit), range(2), range(2)):
        if (p+q+o+s) % 2 != 1:
            continue
        for core in cores:
            result = sd.plan(core, p, q, o, s)
            if result is None:
                missing += 1
                continue
            verify(result, core, p, q, o, s)
            plans += 1
            by_outer[o, s] += 1
            for parity, lift in product((1, 2), (0, 1)):
                edges = graph_case(core, p, q, o, s, parity, lift)
                assert edges is not None
                graphs += 1
    for p, q in ((19, 20), (20, 19), (40, 41), (101, 100)):
        for core in cores:
            result = sd.plan(core, p, q)
            if result is not None:
                verify(result, core, p, q, 0, 0)
                plans += 1
                for parity in (1, 2):
                    assert graph_case(core, p, q, 0, 0, parity, 1) is not None
                    graphs += 1
    print("successful plans", plans, "missing bounded tests", missing)
    print("bounded plans by exterior rows", dict(sorted(by_outer.items())))
    print("independent graph checks", graphs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=6)
    run(parser.parse_args().limit)
