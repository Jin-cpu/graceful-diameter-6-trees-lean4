"""Exactly one even-length positive row, odd many odd-length positive rows,
and at least three leaves at the center. See Superdock62Three.lean.

The selected triple determines the cut or a three/five odd-row ending.
The number of even stars in the prefix modulo four determines the inlet.
"""

from functools import lru_cache
from pathlib import Path

if __package__:
    from .odd_degree import Plan, Row
    from .odd_degree_tails import canonical, finish, lookup, rules
    from .superdock62_one import shape
    from .superdock62_two import cut
    from .superdock62_duo import short
else:
    from odd_degree import Plan, Row
    from odd_degree_tails import canonical, finish, lookup, rules
    from superdock62_one import shape
    from superdock62_two import cut
    from superdock62_duo import short


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "sd62_recall.txt"
EMPTY = 0, 0, 0


@lru_cache(maxsize=1)
def decisions():
    steps = {}
    for line in CERTIFICATE.with_suffix(".plan").read_text(encoding="ascii").splitlines():
        code, action = line.split()
        key = tuple(tuple(map(int, code[i:i+3])) for i in range(0, len(code), 3))
        if key in steps:
            raise ValueError("duplicate decision")
        steps[key] = action
    return steps


def strips(m, x, y, k):
    return [*range(x, x+k), *range(m-y, m-y-k, -1)]


def eo(es, odds, leaves=3):
    q = (len(odds)-3)//2
    a = len(es)//2-1
    m, t, k = 9+4*q+2*a, 4+2*q+a, 2+q+a
    front = [q+2, q+4, *strips(m, q+5, q+5, a)]
    groups = [(m-2, front, es)]
    singles = [(m, q+3), (m-1, m-q-3), (1, m-q-4)]
    j = q+5+a
    singles += [(i+2, m-j-i) for i in range(q)]
    singles += [(m-3-i, j+i) for i in range(q)]
    groups += [(r, [v], [x]) for (r,v),x in zip(singles, odds, strict=True)]
    path = 'UURDRUU' + 'RUDRURLU'*(a//2) + 'RUDR'*(a%2)
    path += ('UR' if a%2 else 'RU')*q
    return cut(m, t, k, groups, path, leaves)


def crossed(os, evens, leaves=3):
    h = (len(evens)-3)//4
    q = 2*h
    a = len(os)//2-1
    m, t, k = 11+4*q+2*a, 4+2*q+a, 3+q+a
    groups = [(m-1, (), ()), (m-q-4, (), ()),
              (m-q-2, strips(m, 2*q+4, 2*q+5, a+1), os)]
    v = q+3
    singles = [(m, v), (q+1, m-2*q-6-a)]
    singles += [(m-2-i, v+1+i) for i in range(q)]
    singles += [(2*i+2, m-v-2*i) for i in range(h+1)]
    singles += [(2*i+1, m-v-2*i-3) for i in range(h)]
    groups += [(r, [b], [x]) for (r,b),x in zip(singles, evens, strict=True)]
    path = 'RRUU' + 'RUDRURLU'*h + 'RU'*(a+1) + 'RR'
    return cut(m, t, k, groups, path, leaves-2)


def pinned(os, evens, leaves=3):
    h = (len(evens)-5)//4
    q = 2*h+1
    a = len(os)//2-1
    m, t, k = 10+4*q+2*a, 4+2*q+a, 2+q+a
    front = [m-2*q-4, m-2*q-5, *strips(m, 2*q+5, 2*q+6, a)]
    groups = [(q+2, front, os), (m-q-2, [m-2*q-3], [evens[0]-1])]
    singles = [(m-q-1, 2*q+4), (m-q, 2*q+3)]
    singles += [(m-i, q+3+i) for i in range(q)]
    singles += [(i+1, m-q-3-i) for i in range(q)]
    groups += [(r, [v], [x]) for (r,v),x in zip(singles, evens[1:], strict=True)]
    path = 'RUDRURLU'*h + 'RRULUURDRUU' + 'RU'*a
    return cut(m, t, k, groups, path, leaves, [(m-2*q-3,q+1)])


def triple(os, evens, leaves=3):
    a = len(os)//2-1
    m, t, k = 11+2*a, 5+a, 3+a
    groups = [(1, [6+a], evens[:1]), (m-3, [4+a], evens[1:2]),
              (m-1, strips(m, 3, 4, a+1), os),
              (m, [2,5+a,m-2], evens[2:])]
    path = 'RLUU' + 'RU'*a + 'RURUDRUU'
    return cut(m, t, k, groups, path, leaves)


def keep(odd):
    """Reserve two rows, then choose the pivot of the third."""
    pool = list(odd)

    def take(pred):
        i = next((j for j, row in enumerate(pool) if pred(row)), 0)
        return pool.pop(i)

    if any(r.odds for r in pool):
        a = take(lambda r: r.odds)
        b = take(lambda r: len(r.stars) != 1 or r.evens)
    else:
        a = take(lambda r: len(r.stars) != 1)
        b = take(lambda r: len(r.stars) != 1)
    parity = sum(len(r.evens) for r in pool) % 2
    c = take(lambda r: len(r.evens) % 2 == parity)
    return [a, b, c], pool


def refine(rows):
    tagged = [(shape(row), row) for row in rows]
    while True:
        tagged.sort(key=lambda t: canonical(t[0]))
        step = decisions()[tuple(item[0] for item in tagged)]
        if step not in ("dry", "pure") and not step.startswith("split"):
            return step, tagged
        i = 0 if step in ("dry", "pure") else int(step[-1])
        (o, e, flag), r = tagged[i]
        if flag != 3:
            raise ValueError("invalid frequency split")
        if step == "dry":
            tag = (2, 4, 3) if r.evens else (2, 0, 1)
        elif step == "pure":
            tag = (2, e, 3) if r.odds else (0, e, 2)
        elif len(r.odds) > o:
            tag = o+2, e, 3
        elif len(r.evens) > e:
            tag = o, e+4, 2
        else:
            tag = o, e, 0
        tagged[i] = tag, r


def lane(leaves, tagged, pool, step):
    """Peel same-pivot pairs. A phase-changing pair can be put back."""
    if step in ("triple", "wide") and pool:
        tagged.extend(((0, 1, 0), pool.pop()) for _ in range(2))
    groups = [[], []]
    for row in pool:
        groups[len(row.odds) % 2].append(row)
    pairs = []
    for g in groups:
        if len(g) % 2:
            raise ValueError("unpaired prefix")
        pairs.extend(zip(g[::2], g[1::2]))
    charge = sum(len(row.evens) for row in pool)
    if step == "recall" and charge % 4 == 2:
        i = next(i for i, (a, b) in enumerate(pairs) if (len(a.evens)+len(b.evens)) % 4 == 2)
        tagged.extend((shape(row), row) for row in pairs.pop(i))
        step = "returned"
    p = Plan()
    for pair in pairs:
        p.odd_pair(*pair)
    tiles, table = rules(CERTIFICATE)
    key = tuple(sorted((s for s, _ in tagged), key=canonical))
    r = 1 if (int(p.shifted), (EMPTY,)+key) in table else 3
    p.restore = leaves-r
    rows = [Row.make(())]*r + [row for _, row in tagged]
    codes = [EMPTY]*r + [s for s, _ in tagged]
    finish(p, *lookup(rows, codes, p.shifted, table), tiles=tiles)
    return step, p.edges()


def build(rows):
    leaves = 0
    even, odd = [], []
    for source in rows:
        values = tuple(source)
        if not values:
            leaves += 1
        elif any(type(v) is not int or v <= 0 for v in values):
            return "outside", None
        else:
            (odd if len(values) % 2 else even).append(Row.make(values))
    if len(even) != 1 or not len(odd) % 2 or leaves < 3:
        return "outside", None
    x = even[0]
    if len(odd) == 1:
        tag, edges = short(x, odd[0], leaves)
        return "duo_"+tag, edges
    three, pool = keep(odd)
    action, tagged = refine([x]+three)
    if action in ("eo", "oe"):
        if any(len(row.stars) != 1 for row in odd):
            raise ValueError("singleton guard failed")
        singles = [row.stars[0] for row in odd]
        if action == "eo":
            return "eo", eo(x.stars, singles, leaves)
        if len(singles) % 4 == 3:
            return "crossed", crossed(x.stars, singles, leaves)
        return "pinned", pinned(x.stars, singles, leaves)
    if action == "triple" and not pool:
        values = [v for _, r in tagged[1:] for v in r.stars]
        return "tripleCut", triple(x.stars, values, leaves)
    return lane(leaves, tagged, pool, action)


def construct(rows):
    """Return a center-zero graceful edge list, or None outside the theorem."""
    return build(rows)[1]
