"""Two positive rows of opposite length parity with at least three center leaves."""

from __future__ import annotations

from pathlib import Path

if __package__:
    from .odd_degree import Plan, Row
    from .odd_degree_tails import finish, lookup, rules
    from .superdock62_four import strips
    from .superdock62_one import shape
    from .superdock62_return import two_deep_edges
    from .superdock62_two import cut
else:
    from odd_degree import Plan, Row
    from odd_degree_tails import finish, lookup, rules
    from superdock62_four import strips
    from superdock62_one import shape
    from superdock62_return import two_deep_edges
    from superdock62_two import cut


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "sd62_duo.txt"


def even_odd(es, os, leaves):
    """Flex.Duo.e2 and e4. One or three internal center leaves."""
    a, b = (len(es)-2)//4, len(os)//2
    d = int(len(es) % 4 == 0)
    j = 2+2*a
    t = j+1+b+2*d
    m = 2*t
    u = [1, m-j, *strips(m, 2, 2, 2*a)]
    v = [t, *strips(m, j+1, j+1, b)]
    groups = [(j, (), ())]
    if d:
        u += [j+1+b, m-(j+2+b)]
        groups += [(j+2+b, (), ()), (m-(j+1+b), (), ())]
    groups += [(m-1, u, es), (m, v, os)]
    path = "UU"+"RUDRURLU"*a+"RR"+"UR"*b+"UURR"*d+"U"
    return cut(m, t, t-1, groups, path, leaves-1-2*d)


def odd_even(os, es, leaves):
    """Flex.Duo.o1, o3 and o5. One actual third-level leaf receives label 1 for o3/o5."""
    if len(es) == 1:
        edges = two_deep_edges([os, es, (), (), ()])
        n = len(edges)
        return edges+[(0, n+j) for j in range(1, leaves-2)]
    b, a = len(os)//2-1, (len(es)-3)//4
    d = int(len(es) % 4 == 1)
    k = 4+2*a
    t = k+b+d
    m = 2*t+2
    u = [2, 3, *strips(m, k+1, k+1, b)]
    v = [m-2, m-3, m-k, *strips(m, 4, 4, 2*a)]
    if d:
        v += [k+1+b, m-(k+2+b)]
    groups = [(k, (), ()), (m-(k+1+b), (), ()), (m, u, os),
              (m-1, v, [es[0], es[1]-1, *es[2:]])]
    path = "URRURU"+"RUDRURLU"*a+"RR"+"UR"*b+"UURR"*d
    return cut(m, t, t, groups, path, leaves-3, [(m-3, 1)], deferred=1)


def short(x, y, leaves):
    a, b = shape(x), shape(y)
    if a == (2, 0, 3) and b in ((0, 1, 3), (0, 3, 3)):
        if x.evens:
            a = 2, 4, 3
        elif y.odds:
            b = 2, b[1], 3
        else:
            return "oe", odd_even(x.stars, y.stars, leaves)
    elif a in ((0, 2, 3), (0, 4, 3)) and b == (1, 0, 3):
        if x.odds:
            a = 2, a[1], 3
        elif y.evens:
            b = 1, 4, 3
        else:
            return "eo", even_odd(x.stars, y.stars, leaves)
    elif (a, b) in (((0, 2, 3), (0, 1, 3)), ((1, 1, 3), (1, 2, 3))):
        o, e, _ = a
        if len(x.odds) > o:
            a = o+2, e, 3
        elif len(x.evens) > e:
            a = o, e+4, 3
        else:
            a = o, e, 0
    tiles, table = rules(CERTIFICATE)
    empty = (0, 0, 0)
    r = 1 if (0, (empty, a, b)) in table else 3
    p = Plan(restore=leaves-r)
    rows = [Row.make(())]*r+[x, y]
    finish(p, *lookup(rows, [empty]*r+[a, b], False, table), tiles=tiles)
    return f"lane{r}", p.edges()


def build(rows):
    x = y = None
    leaves = 0
    for source in rows:
        values = tuple(source)
        if not values:
            leaves += 1
        elif any(type(v) is not int or v <= 0 for v in values):
            return "outside", None
        elif len(values) % 2 and y is None:
            y = Row.make(values)
        elif len(values) % 2 == 0 and x is None:
            x = Row.make(values)
        else:
            return "outside", None
    if leaves < 3 or x is None or y is None:
        return "outside", None
    return short(x, y, leaves)


def construct(rows):
    """Return center-zero graceful edges, or None outside the theorem."""
    return build(rows)[1]

