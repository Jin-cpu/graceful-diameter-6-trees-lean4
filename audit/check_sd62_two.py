"""Independent symbolic and concrete checks for the two-leaf theorem."""

from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import inflate, require, validate_plan
from check_odd_degree_tails import order, read
from check_superdock62_return import check
from proofs.odd_degree import Plan, Row
from proofs.odd_degree_tails import finish, rules
from proofs.superdock62_two import CERTIFICATE, build, construct


def cover(table):
    expected = set()
    x, y = (2, 0, 1), (0, 2, 2)
    odds = ((1, 0, 3), (0, 1, 3), (1, 2, 3), (0, 3, 3))
    for es in multisets((x, y, (0, 4, 2), (1, 1, 0)), 2):
        for o in odds:
            if es == (x, y) and o in odds[:2]:
                continue
            expected.add(tuple(sorted(es+(o,), key=order)))
    require(len(expected) == 38, expected)
    expected.update(((y, x, (1, 4, 3)), (y, x, (2, 1, 3)),
                     (y, x, (0, 5, 2)), ((0, 6, 2), x, (0, 1, 3))))
    seen = set()
    for (i, rows), rule in table.items():
        require(not i and len(rows) in (3, 5) and rule is None, (i, rows))
        key = tuple(s for s in rows if s != (0, 0, 0))
        require(key in expected and key not in seen, rows)
        seen.add(key)
    require(expected == seen, expected-seen)
    print("ordinary classes 38, refinements 4, two nonconsecutive cuts")


def samples():
    tiles, table = rules(CERTIFICATE)
    count = 0
    for action in table.values():
        for t in (0, 1, 6):
            p = Plan(restore=5-len(action.rows))
            rows = [Row.make(inflate(o+2*t*(f&1), e+2*t*(f&2), i+t))
                    for i, (o, e, f) in enumerate(action.rows)]
            finish(p, rows, action, tiles=tiles)
            validate_plan(p)
            count += 1
    print("forced endings", count)
    even = [(o, e) for o, e in product(range(7), repeat=2) if o+e and (o+e)%2 == 0]
    odd = [(o, e) for o, e in product(range(6), repeat=2) if (o+e)%2 == 1]
    selected = Counter()
    for j, ((x, y), z) in enumerate(product(multisets(even, 2), odd)):
        rows = [inflate(*x, j), (), inflate(*z, j+1), inflate(*y, j+2), ()]
        tag, edges = build(iter(rows))
        check(rows, edges)
        selected[tag] += 1
    require(set(selected) == {"wide", "pin", "twin", "lane0", "lane2"}, selected)
    print("three branches", selected.total(), dict(selected))
    many = 0
    for n, e, o in product((3, 5, 9, 15), even, odd):
        rows = [(), inflate(*e), inflate(*even[-1-e[0]]), ()]+[inflate(*o, j) for j in range(n)]
        check(rows, construct(rows))
        many += 1
    print("more branches", many)


def cuts():
    n, largest = 0, 0
    for a, b, h in product((0, 1, 4, 12, 300), (0, 1, 2, 21), (0, 1, 9, 113)):
        x, y, e = inflate(2*a+2, 0, b), inflate(2*b+1, 0, h), inflate(0, 4*h+2, a)
        profiles = [("twin", [x, y, e]), ("pin", [x, (2+2*b, 2+2*h), (2+2*a,)])]
        for tag, rows in profiles:
            rows.extend([()]*(2+n%7))
            rows.reverse()
            kind, edges = build(rows)
            require(kind == tag, (tag, rows))
            check(rows, edges)
            n += 1
            largest = max(largest, len(edges))
    for x, y, z in (((1,)*8, (2, 2), (1,)), ((1,)*8, (2, 2), (2,)),
                    ((1,)*2, (2, 2), (2,)), ((1,)*1600, (2, 2), (60000,))):
        rows = [x, y, z, (), ()]
        edges = construct(rows)
        check(rows, edges)
        largest = max(largest, len(edges))
        n += 1
    print("explicit cuts", n, "largest", largest)
    base = [(1, 1), (2, 2), (1,)]
    for rows in (base, base+[()], base+[(), (), (1,)], base+[(), (), (2, 2)],
                 base+[(), (), (0,), (1,)], base+[(), (), (True,), (1,)]):
        require(construct(rows) is None, rows)


if __name__ == "__main__":
    data, ntiles = read(CERTIFICATE)
    require(ntiles == 11, ntiles)
    cover(data)
    samples()
    cuts()
    print("PASS")

