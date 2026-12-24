"""One or more direct leaves, three even positive rows and odd many odd ones.

For exactly four nonempty rows we use explicit cuts and a 153-rule table.
See SDFourRoutes, SDFourComplete and Superdock62Four in the Lean project.
"""

from __future__ import annotations

from pathlib import Path

if __package__:
    from .odd_degree import Row, Plan
    from .odd_degree_tails import finish, lookup, rules
    from .superdock62_one import construct as many, shape
    from .superdock62_two import cut
else:
    from odd_degree import Row, Plan
    from odd_degree_tails import finish, lookup, rules
    from superdock62_one import construct as many, shape
    from superdock62_two import cut


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "sd62_four.txt"
X, Y, P = (0, 2, 3), (0, 4, 3), (2, 0, 3)
U, V = (0, 1, 3), (1, 0, 3)


def strips(m, lo, hi, length):
    return [*range(lo, lo+length), *range(m-hi, m-hi-length, -1)]


def arch(xs, ys, es, single, leaves):
    """Two even-length odd-star rows and 4h+2 even stars beside the singleton."""
    a, b, h = len(xs)//2-1, len(ys)//2-1, len(es)//4
    t = 6+a+b+2*h
    m = 2*t
    groups = [
        (m-2, (), ()),
        (1, [m-3, m-5-a-b, *strips(m, 6, 5, a)], xs),
        (m, [3, 5, *strips(m, 6+a, 5+a, b)], ys),
        (m-1, [m-4, t, *strips(m, 6+a+b, 6+a+b, 2*h)], es),
        (4, (2,), single),
    ]
    path = "UURURRU"+"RU"*(a+b)+"R"+"URLURUDR"*h+"UU"
    return cut(m, t, t-2, groups, path, leaves-1)


def merge(xs, ys, pair, single, leaves):
    """Join the two inner even-star strips before paying the four-star runs."""
    a, b = len(xs)//2-1, len(ys)//2-1
    t = 4+a+b
    m = 2*t+3
    groups = [
        (1, [m-5, m-6-a-b, *strips(m, 5, 6, a)], xs),
        (m-2, [3, m-4, *strips(m, 5+a, 6+a, b)], ys),
        (m, (4, m-3), pair),
        (m-1, (2,), single),
    ]
    path = "LURRURUDRU"+"RUDRURLU"*((a+b)//2)+"RR"
    return cut(m, t, t-1, groups, path, leaves-1, deferred=1)


def short(even, odd, leaves):
    x, y, z = sorted(even, key=shape)
    a, b, c, d = map(shape, (x, y, z, odd))
    if (a, b, c, d) == (X, P, P, U):
        if y.evens:
            b = 2, 4, 3
        elif z.evens:
            c = 2, 4, 3
        elif x.odds:
            a = 2, 2, 3
        elif odd.odds:
            d = 2, 1, 3
        elif len(odd.evens) > 1:
            d = 0, 5, 3
        else:
            return "arch", arch(y.stars, z.stars, x.stars, odd.stars, leaves)
    elif a in (X, Y) and b in (X, Y) and (c, d) == (P, V):
        if a == b and x.odds:
            a = 2, a[1], 3
        elif a == b and y.odds:
            b = 2, b[1], 3
        elif z.evens:
            c = 2, 4, 3
        elif len(z.odds) > 2:
            c = 4, 0, 3
        elif a != b:
            c = 2, 0, 0
        elif len(odd.odds) > 1:
            d = 3, 0, 3
        elif odd.evens:
            d = 1, 4, 3
        else:
            return "merge", merge(x.stars, y.stars, z.stars, odd.stars, leaves)
    tiles, table = rules(CERTIFICATE)
    p = Plan(restore=leaves-1)
    tail = [Row.make(()), x, y, z, odd]
    finish(p, *lookup(tail, [(0, 0, 0), a, b, c, d], False, table), tiles=tiles)
    return "lane", p.edges()


def build(rows):
    even, odd, leaves = [], [], 0
    for source in rows:
        values = tuple(source)
        if not values:
            leaves += 1
        elif any(type(x) is not int or x <= 0 for x in values):
            return "outside", None
        else:
            (odd if len(values) % 2 else even).append(Row.make(values))
    if not leaves or len(even) != 3 or len(odd) % 2 == 0:
        return "outside", None
    if len(odd) == 1:
        return short(even, odd[0], leaves)
    return "many", many([r.stars for r in even+odd]+[()]*leaves)


def construct(rows):
    """Return center-zero graceful edges, or None outside the theorem."""
    return build(rows)[1]

