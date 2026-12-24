"""Three nonempty rows with four direct centre leaves.

The finite part is only needed when the analytic constructors leave a gap.
See superdock62_five_zh.md for the partition and the lifting argument.
"""
from functools import lru_cache
from itertools import combinations, permutations, product

from .superdock62_return import _signature, _inflate, _realize, _walk


def profile(row):
    o = sum(v % 2 for v in row)
    z = row.count(0)
    return o, len(row)-o-z, z


def in_range(counts):
    return (len(counts) == 3 and sum(o+e > 0 for o,e,z in counts) >= 2
            and (sum(o+e for o,e,z in counts) <= 12
                 or all(max(o,e) <= 3 for o,e,z in counts)))


def route(counts):
    """Only the zero/nonzero distinction on z is needed for this split.

    In 'five', even e and positive z on an odd-o row force z >= 2.
    In 'one', deleting the only even pivot leaves no early even pivot.
    """
    even = [(o,e,z) for o,e,z in counts if not o % 2 and e]
    if len(even) % 2 == 0:
        return "pivots"
    if not any(z for o,e,z in counts):
        return "complete"
    if len(even) == 3:
        return "one"
    r,g,k = even[0]
    pure = sum(o > 0 and not o % 2 and not e for o,e,z in counts)
    if k and (r or pure % 2 == 0):
        return "one"
    odds = [(o,e,z) for o,e,z in counts if o % 2]
    if k:
        if not odds or not (odds[0][1] or odds[0][2]):
            return "shell"
        return "cut"
    if not odds:
        return "donation" if g % 4 == 1 else "cut"
    if len(odds) == 1:
        _, f, w = odds[0]
        if w and (f or g % 4 == 1):
            return "open"
        return "split" if w and pure else "cut"
    if not all(z for o,e,z in odds):
        return "partner"
    wide = any(o >= 3 or (e >= 2 and e % 2 == 0) for o,e,z in odds)
    if wide and sum(e > 0 for o,e,z in odds) >= 1 + (g % 4 == 3):
        return "five"
    if g % 4 == 3 and not any(e for o,e,z in odds):
        return "split"
    return "cut"


@lru_cache(maxsize=13)
def _frames(m):
    """All cuts of all three-root skeletons with m edges, by slot counts.

    The m-edge is incident with the centre. Two other root labels remain.
    The mask records used slot weights. Keep the owner sequence as different
    assignments with the same weight mask can support different star sizes.
    """
    groups_by_shape = {}
    for i, j in combinations(range(1, m), 2):
        roots = (i, j, m)
        slots = [w for w in range(1, m) if w not in roots]
        choices = [(w, [(p, 1 << abs(w-p)) for p in roots if abs(w-p) in slots])
                   for w in slots]
        layer = [(0, ())]
        for w, options in sorted(choices, key=lambda t: len(t[1])):
            layer = [(mask | bit, es+((p,w),)) for mask,es in layer
                     for p,bit in options if not mask & bit]
            if not layer:
                break
        for _, es in layer:
            edges = tuple((0,r) for r in roots)+es
            groups = sorted(((r, tuple(sorted(w for p,w in es if p == r))) for r in roots),
                            key=lambda x: (-len(x[1]), -x[0]))
            shape = tuple(len(ws) for _,ws in groups)
            hosts = sum((ws for _,ws in groups), ()) + tuple(r for r,_ in groups) + (0,)
            for t in range(m+1):
                k = sum((u <= t) == (v <= t) for u,v in edges)
                if all((abs(u-v) <= k) == ((u <= t) == (v <= t)) for u,v in edges):
                    axes = tuple((0,u-t+k) if u <= t else (1,t+k+1-u) for u in hosts)
                    groups_by_shape.setdefault(shape, []).append((t,k,axes,hosts,edges))

    def key(frame):
        t,k = frame[:2]
        return max(t-k, m-t-k, k), abs(2*t-m), k

    return {s: sorted(fs, key=key) for s,fs in groups_by_shape.items()}


def _placements(slot):
    for pos in combinations(range(len(slot)), slot.count(1)):
        yield tuple(1 if i in pos else 2 for i in range(len(slot)))


def _orders(rows):
    """Permute only the two parity classes, even at a high-degree vertex."""
    shape = tuple(len(s) for s,z in rows)
    for p in sorted(set(permutations(rows))):
        if tuple(len(s) for s,z in p) != shape:
            continue
        for ss in product(*(_placements(s) for s,z in p)):
            yield sum(ss, ()) + tuple(z for s,z in p)


def cut_edges(tail):
    """Use 0, 1 or 2 centre leaves in the walk. Restore all others at the end."""
    if len(tail) != 3 or any(not len(row) % 2 or any(type(v) is not int or v < 0
                                                    for v in row) for row in tail):
        raise ValueError("expected three odd rows of nonnegative integers")
    if not in_range([profile(row) for row in tail]):
        return None
    data = tuple(sorted(((tuple(v for v in row if v), row.count(0)) for row in tail),
                        key=lambda item: -len(item[0])))
    shape = tuple(len(s) for s,z in data)
    orders = tuple(_orders(tuple(_signature(s,z) for s,z in data)))
    for frame in _frames(3+sum(shape)).get(shape, ()):
        for order in orders:
            for u in (2, 1, 0):
                q = order + (u,)
                path = _walk(frame[2], q)
                if path is not None:
                    return _realize(frame, _inflate(data, q), path, 4-u)
    return None


def three_edges(tail):
    """The computer-assisted theorem, with no dependence on the sizes of stars."""
    from . import superdock62_seam as sd

    if len(tail) != 3:
        return None
    sd._uniform(tail)
    counts = [profile(row) for row in tail]
    if not in_range(counts):
        return None
    methods = {"pivots": sd.even_pivot_edges, "complete": sd.four_leaf_structural_edges,
               "one": sd.one_return_edges, "shell": sd.even_zero_edges,
               "donation": sd.donation_edges, "open": sd.open_shell_edges,
               "split": sd.split_tail_edges, "partner": sd.bridge_edges,
               "five": sd.five_bridge_edges, "cut": cut_edges}
    return methods[route(counts)](tail)
