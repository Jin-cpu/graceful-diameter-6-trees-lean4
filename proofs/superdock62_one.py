"""One retained direct leaf, three positive even rows, at least three odd rows.

All nonempty rows must be positive. The odd row count is odd. Further direct
leaves are restored at the end. The certificate is indexed by counts, with
no search over labelings or arrangements on the input.
"""

from __future__ import annotations

from pathlib import Path

if __package__:
    from .odd_degree import Row, Plan
    from .odd_degree_tails import finish, lookup, peel_pairs, rules
else:
    from odd_degree import Row, Plan
    from odd_degree_tails import finish, lookup, peel_pairs, rules


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "sd62_one.txt"


def shape(row):
    o, e = len(row.odds), len(row.evens)
    if not o + e:
        return 0, 0, 0
    if (o+e) % 2 or o % 2:
        return o % 2, e % 4, 3
    if e % 4 == 2:
        return 0, 2, 3
    return (2, 0, 3) if o else (0, 4, 3)


def plan(rows):
    leaves = 0
    even, odd = [], [[], []]
    for source in rows:
        values = tuple(source)
        if not values:
            leaves += 1
            continue
        if any(type(x) is not int or x <= 0 for x in values):
            return None
        row = Row.make(values)
        if len(values) % 2:
            odd[len(row.odds) % 2].append(row)
        else:
            even.append(row)
    count = len(odd[0]) + len(odd[1])
    if not leaves or len(even) != 3 or count < 3 or count % 2 == 0:
        return None

    p = Plan(restore=leaves-1)
    tail = [Row.make(())] + even + peel_pairs(p, odd, count)
    shapes = [shape(row) for row in tail]
    if p.shifted and all(not e for _, e, _ in shapes):
        # Allowed guarantees an actual even star. It occurs in a block of four.
        j = next(j for j, row in enumerate(tail) if row.evens)
        shapes[j] = shapes[j][0], 4, 3
    tiles, table = rules(CERTIFICATE)
    finish(p, *lookup(tail, shapes, p.shifted, table), tiles=tiles)
    return p


def construct(rows):
    """Return edges with the center labeled zero, or None outside this theorem."""
    p = plan(rows)
    return p.edges() if p else None

