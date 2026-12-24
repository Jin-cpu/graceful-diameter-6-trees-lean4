"""Symbolic coverage and independent concrete edge audits of the four-row ending."""

from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import inflate, require, validate_plan
from check_odd_degree_tails import order, read
from check_superdock62_return import check
from proofs.odd_degree import Row, Plan
from proofs.odd_degree_tails import finish, rules
from proofs.superdock62_four import CERTIFICATE, build, construct


def cover(table):
    evens = [(o, e, 3) for o in range(2) for e in range(4) if o+e and (o+e)%2 == 0]
    evens += [(2, 0, 3), (0, 4, 3)]
    odds = [(o, e, 3) for o in range(2) for e in range(4) if (o+e)%2]
    expected = set()
    for es in multisets(evens, 3):
        for odd in odds:
            expected.add(tuple(sorted(es+(odd,), key=order)))
    require(len(expected) == 140, expected)
    empty = (0, 0, 0)
    seen = set()
    for (entry, shape), action in table.items():
        require(entry == 0 and shape.count(empty) == 1 and len(shape) == 5 and action is None, shape)
        seen.add(shape[1:])
    require(len(seen) == len(table) == 153, len(table))
    x, y, p = (0, 2, 3), (0, 4, 3), (2, 0, 3)
    u, v = (0, 1, 3), (1, 0, 3)
    gaps = {(x, p, p, u), (x, x, p, v), (y, y, p, v), (x, y, p, v)}
    require(expected-seen == gaps, expected-seen)
    more = set()
    for key in gaps:
        def increase(index, dx, dy, flag=3):
            a, b, _ = key[index]
            q = (a+dx, b+dy, flag)
            more.add(tuple(sorted(key[:index]+(q,)+key[index+1:], key=order)))
        if key == (x, y, p, v):
            increase(2, 0, 0, 0)
            increase(2, 2, 0)
        else:
            increase(0, 2, 0)
            increase(3, 2, 0)
            increase(3, 0, 4)
            if key[-1] == v:
                increase(2, 2, 0)
        increase(2, 0, 4)
    require(more == seen-expected, more ^ (seen-expected))
    print("four branches, 136 direct classes, 17 refinements and two symbolic cuts")


def cases():
    tiles, table = rules(CERTIFICATE)
    n = 0
    for action in table.values():
        for t in (0, 1, 7):
            rows = [Row.make(inflate(o+2*t*(f&1), e+2*t*(f&2), i+t))
                    for i, (o, e, f) in enumerate(action.rows)]
            p = Plan(restore=t)
            finish(p, rows, action, tiles=tiles)
            validate_plan(p)
            n += 1
    print("forced endings", n)
    even = [(2, 0), (0, 2), (0, 4), (1, 1), (1, 3), (2, 4), (2, 2), (4, 0),
            (0, 6), (0, 8), (6, 0), (2, 8), (4, 6)]
    odd = [(1, 0), (0, 1), (0, 3), (1, 2), (1, 4), (3, 0), (2, 1), (0, 5)]
    count = Counter()
    for i, (es, o) in enumerate(product(multisets(even, 3), odd)):
        rows = [inflate(*q, i+j) for j, q in enumerate(es+(o,))]
        if i % 2:
            rows.reverse()
        rows.insert(i%5, ())
        tag, edges = build(iter(rows))
        check(rows, edges)
        count[tag] += 1
        if i % 7 == 0:
            rows += [(), (1,), (2,), inflate(*o, i), (2, 1, 1)]
            check(rows, construct(rows))
            count["many"] += 1
    require(set(count) == {"arch", "merge", "lane", "many"}, count)
    print("actual profiles", count.total(), dict(count))


def special():
    total = largest = 0
    for a, b, h in product((0, 1, 3, 19, 801), (0, 1, 2, 7, 51), (0, 1, 8, 251)):
        tests = [("arch", [inflate(2*a+2, 0, h), inflate(2*b+2, 0, a),
                           inflate(0, 4*h+2, b), (2+2*b,)]),
                 ("merge", [inflate(0, 4*a+2, b), inflate(0, 4*h+2, a),
                            (2*b+1, 2*a+1), (2*h+1,)]),
                 ("merge", [inflate(0, 4*b+4, h), inflate(0, 4*a+4, b),
                            (1, 2*h+1), (2*a+1,)])]
        for target, rows in tests:
            rows.extend([()]*(1+total%5))
            rows.reverse()
            tag, edges = build(rows)
            require(tag == target, (target, rows))
            check(rows, edges)
            total += 1
            largest = max(largest, len(edges))
    print("cuts", total, "largest", largest)
    base = [(2, 2), (1, 1), (1, 1), (2,)]
    for rows in (base, base+[(), (1,)], base+[(), (2, 2)], base+[(), (0,), (1,)],
                 base+[(), (True,), (1,)], base[:-1]+[()]):
        require(construct(rows) is None, rows)


if __name__ == "__main__":
    table, ntiles = read(CERTIFICATE)
    require(ntiles == 17, ntiles)
    cover(table)
    cases()
    special()
    print("PASS")

