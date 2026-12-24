"""Two direct leaves, two positive even-length rows, odd many positive odd rows.

The only new size is degree five. A symbolic two-lane rule or one of
two explicit cuts is selected from the counts, independently of all labels.
"""

from __future__ import annotations

from pathlib import Path

if __package__:
    from . import odd_degree
    from .odd_degree import Row, Plan
    from .odd_degree_tails import canonical, finish, lookup, representative, rules
    from .superdock62_return import _realize
else:
    import odd_degree
    from odd_degree import Row, Plan
    from odd_degree_tails import canonical, finish, lookup, representative, rules
    from superdock62_return import _realize


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "sd62_two.txt"
EMPTY = (0, 0, 0)


def cut(m, t, k, groups, path, restore, pinned=(), *, deferred=0):
    """Place the skeleton, then fill the gap on its assigned vertical/horizontal lines.

    Each group records the root label, its slot labels and their remaining
    quotas. Pinned edges are already included in m. A deferred center leaf
    is charged on the vertical line for vertex zero.
    """
    edges = [(0, root) for root, _, _ in groups]
    hosts, costs = [], []
    for root, slots, sizes in groups:
        for slot, size in zip(slots, sizes, strict=True):
            hosts.append(slot)
            costs.append(size)
            edges.append((root, slot))
    if deferred:
        hosts.append(0)
        costs.append(deferred)
    edges.extend(pinned)
    if len(edges) != m or set(v for u, v in edges) != set(range(1, m+1)):
        raise ValueError("outside labels")
    if {abs(u-v) for u, v in edges} != set(range(1, m+1)):
        raise ValueError("outside weights")
    if not all((abs(u-v) <= k) == ((u <= t) == (v <= t)) for u, v in edges):
        raise ValueError("cut")
    axes = tuple((0, u-t+k) if u <= t else (1, t+k+1-u) for u in hosts)
    return _realize((t, k, axes, hosts, edges), costs, path, restore)


def twin(xs, ys, es, leaves):
    """Flex.Twin.free. Two internal direct leaves separate the three runs."""
    a, b, h = len(xs)//2-1, len(ys)//2, len(es)//4
    j = b+2*h+3
    m = len(xs) + len(ys) + len(es) + 5
    t = j+a+1
    first = [m-b-2, *range(j+2, t+1), *range(m-j-2, t, -1)]
    second = [*range(2, b+3), *range(m-2, m-b-2, -1)]
    third = [*range(b+3, j), *range(m-b-3, m-j, -1), j+1, m-j]
    groups = [(1, first, xs), (m, second, ys), (m-1, third, es),
              (j, (), ()), (m-1-j, (), ())]
    path = "RU"*(b+1) + "RUDRURLU"*h + "RRUU" + "RU"*a + "R"
    return cut(m, t, t-1, groups, path, leaves-2)


def pin(xs, es, single, leaves):
    """Flex.Pin.free. Pay one leaf of the first even star in advance."""
    s = len(xs)//2
    m = 2*s + 7
    slots = [m-4, m-5, *range(4, s+3), *range(m-6, s+2, -1)]
    groups = [(1, slots, xs), (m, (2, 3), (es[0]-1, es[1])), (m-1, (m-3,), single)]
    return cut(m, s+2, s+1, groups, "RRULU"+"RU"*s, leaves, [(2, m-2)])


def short(even, last, leaves):
    if any(row.wide for row in even):
        trees = [r.stars for r in even]+[last.stars]+[()]*leaves
        return "wide", odd_degree.construct(trees)
    y, x = sorted(even, key=representative)
    cy, cx, cz = representative(y), representative(x), representative(last)
    if (cy, cx) == ((0, 2, 2), (2, 0, 1)):
        if cz == (1, 0, 3):
            if not last.evens:
                return "twin", twin(x.stars, last.stars, y.stars, leaves)
            cz = (1, 4, 3)
        if cz == (0, 1, 3):
            if last.odds:
                cz = (2, 1, 3)
            elif len(last.evens) > 1:
                cz = (0, 5, 2)
            elif len(y.evens) > 2:
                cy = (0, 6, 2)
            else:
                return "pin", pin(x.stars, y.stars, last.stars, leaves)
    tiles, table = rules(CERTIFICATE)
    shapes = [cy, cx, cz]
    rows = [y, x, last]
    retain = 0 if (0, tuple(sorted(shapes, key=canonical))) in table else 2
    p = Plan(restore=leaves-retain)
    finish(p, *lookup(rows+[Row.make(())]*retain, shapes+[EMPTY]*retain, False, table), tiles=tiles)
    return f"lane{retain}", p.edges()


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
    if leaves < 2 or len(even) != 2 or len(odd) % 2 == 0:
        return "outside", None
    if len(odd) == 1:
        return short(even, odd[0], leaves)
    return "many", odd_degree.even_rows([r.stars for r in even+odd]+[()]*leaves)


def construct(rows):
    """Edges of a center-zero labeling, or None outside the stated conditions."""
    return build(rows)[1]

