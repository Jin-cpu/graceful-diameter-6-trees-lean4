"""Check the complete two-branch positive case with an independent tree decoder."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import inflate, require, validate_plan
from check_odd_degree_tails import read
from check_superdock62_return import check
from proofs.odd_degree import Plan, Row
from proofs.odd_degree_tails import finish, rules
from proofs.superdock62_duo import CERTIFICATE, build, construct


def cover(table):
    evens = {(o, e, 3) for o, e in product(range(2), range(4)) if (o+e)%2 == 0 and o+e}
    evens.update(((0, 4, 3), (2, 0, 3)))
    odds = {(o, e, 3) for o, e in product(range(2), range(4)) if (o+e)%2}
    expected = set(product(evens, odds))
    x, y, z = (0, 2, 3), (0, 4, 3), (2, 0, 3)
    u, v, w = (0, 1, 3), (0, 3, 3), (1, 0, 3)
    for e in (x, y):
        expected.remove((e, w))
        expected.update((((2, e[1], 3), w), (e, (1, 4, 3))))
    for o in (u, v):
        expected.remove((z, o))
        expected.update((((2, 4, 3), o), (z, (2, o[1], 3))))
    for a, b in ((x, u), ((1, 1, 3), (1, 2, 3))):
        expected.remove((a, b))
        i, j, _ = a
        expected.update(((p, b) for p in ((i, j, 0), (i+2, j, 3), (i, j+4, 3))))
    seen = Counter()
    for (entry, qs), action in table.items():
        require(not entry and action is None and len(qs) in (3, 5), qs)
        require(qs[:-2] == ((0, 0, 0),)*(len(qs)-2), qs)
        seen[qs[-2:]] += 1
    require(seen == Counter(expected) and len(seen) == 28, seen)
    print("20 root classes, 28 balanced rules, two explicit families")


def samples():
    tiles, table = rules(CERTIFICATE)
    n = 0
    for rule in table.values():
        for t in (0, 1, 11):
            p = Plan(restore=5-len(rule.rows))
            rows = [Row.make(inflate(o+2*t*(f&1), e+2*t*(f&2), i+t))
                    for i, (o, e, f) in enumerate(rule.rows)]
            finish(p, rows, rule, tiles=tiles)
            validate_plan(p)
            n += 1
    print("forced endings", n)

    selected = Counter()
    for a, b in product(range(2, 20, 2), range(1, 24, 2)):
        for i, j in product(range(a+1), range(b+1)):
            x, y = inflate(i, a-i, j), inflate(j, b-j, i)
            rows = [(), y, (), (), x] if (i+j) % 2 else [x, y, (), (), (), ()]
            tag, edges = build(iter(rows))
            check(rows, edges)
            selected[tag] += 1
    require(set(selected) == {"eo", "oe", "lane1", "lane3"}, selected)
    print("all small parity counts", selected.total(), dict(selected))


def stress():
    n = largest = 0
    for a, b in product((2, 4, 6, 8, 30, 96, 602), (1, 3, 5, 7, 9, 11, 13, 15, 509)):
        for t in (1, 2):
            for rows in ([(), (), (), (t,)*a, (3-t,)*b],
                         [(), (), (2+t,)*a, (), (3-t,)*(b-1)+(60003-t,), (), ()]):
                edges = construct(rows)
                check(rows, edges)
                n += 1
                largest = max(largest, len(edges))
    print("opposite parity cuts", n, "largest", largest)
    for rows in ([(), (), (1, 1), (2,)], [()]*3+[(1, 1), (1, 1)],
                 [()]*3+[(1,), (2,)], [()]*3+[(1, 0), (2,)], [()]*3+[(True, 2), (1,)],
                 [()]*3+[(1, 1), (1,), (2,)], [()]*3+[(1,), (1, 1), (2, 2)]):
        require(construct(rows) is None, rows)


if __name__ == "__main__":
    table, tiles = read(CERTIFICATE)
    require(tiles == 10, tiles)
    cover(table)
    samples()
    stress()
    print("PASS")

