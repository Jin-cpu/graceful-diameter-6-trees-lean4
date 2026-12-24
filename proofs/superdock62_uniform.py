"""A two-phase walk on the four even rows, with uniform star parity."""
from functools import lru_cache
from itertools import permutations

from .superdock62_seam import (
    _layers, _neg, _realize, _split_uniform, _stair, _step, _turn,
    _uniform_four, _walk,
)


def _cap(v):
    return v if v < 2 else 2+v % 2


@lru_cache(None)
def _paths(cost, start):
    """End positions with a flag for a visit to the opposite corner."""
    other = (2-start, 2-start)
    states = {(start, start, cost, False): ""}
    for _ in range(sum(cost)):
        layer = {}
        for (x, y, w, seen), path in states.items():
            for c, a, b, k in (("R", x+1, y, 2*y), ("L", x-1, y, 2*y),
                               ("U", x, y+1, 2*x-1), ("D", x, y-1, 2*x-1)):
                if not (0 <= a <= 2 and 0 <= b <= 2 and 0 <= k < 4 and w[k]):
                    continue
                v = w[:k] + (w[k]-1,) + w[k+1:]
                layer.setdefault((a, b, v, seen or (a, b) == other), path+c)
        states = layer
    return {(x, y, seen): path for (x, y, _, seen), path in states.items()}


@lru_cache(None)
def _join(active, zeros, need_right, need_left):
    """A zero path traced backwards charges the same lines."""
    for (x, y, right), p in _paths(active, 0).items():
        for (a, b, left), q in _paths(zeros, 2).items():
            if (x, y) != (a, b):
                continue
            if (x, y) == (2, 2):
                return "R", p, _neg(q[::-1])
            if (x, y) == (0, 0):
                return "L", p, _neg(q[::-1])
            if ((right or not need_right) and (left or not need_left)
                    and x-y in (0, 1)):
                return "RL", p, _neg(q[::-1])
    return None


@lru_cache(None)
def _plan(profile, need_right=True, need_left=True):
    for order in permutations(range(4)):
        a, z = zip(*(profile[k] for k in order))
        pair = _join(a, z, need_right, need_left)
        if pair is not None:
            return order, pair
    return None


def _root_walk(word, counts):
    """Expand active quotas before computing the owners of the slots."""
    rem = [a-_cap(a) for a in counts]
    parts = []
    x = y = 0
    for c in word:
        k = 2*y if c in "RL" else 2*x-1
        parts.append(("RL" if c in "RL" else "UD")*(rem[k]//2) + c)
        rem[k] = 0
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")
    assert not any(rem)
    return "".join(parts)


def _insert_at(word, target, extra):
    if not extra:
        return word
    x = y = 2-target
    for k, c in enumerate(word, 1):
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")
        if (x, y) == (target, target):
            return word[:k]+extra+word[k:]
    raise AssertionError("missing corner")


def _slots(rows, first):
    x = y = 0
    values = [iter(s) for s, _ in rows]
    low, high = [], []
    for c in first:
        k = 2*y if c in "RL" else 2*x-1
        (low if c in "RD" else high).append(next(values[k]))
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")
    assert all(next(it, None) is None for it in values)
    assert len(low)-len(high) in (0, 1)
    return (x, y), [(low if h % 2 == 0 else high)[h//2] for h in range(len(first))]


def uniform_edges(branches):
    """All positive sizes have one parity. Return None if the core test fails."""
    even, ordinary, parity = [], [], set()
    for row in branches:
        if any(type(v) is not int or v < 0 for v in row):
            raise ValueError("nonnegative entries required")
        s = [v for v in row if v]
        parity.update(v % 2 for v in s)
        if len(row) % 2:
            ordinary.append(row)
        else:
            even.append((s, len(row)-len(s)))
    if len(even) != 4 or len(ordinary) % 2 != 1 or len(parity) > 1:
        raise ValueError("expected four even rows, odd degree and uniform positive parity")
    if not any(s or z for s, z in even):
        return _uniform_four(ordinary, parity)
    pre, post, folded = _split_uniform(ordinary)
    profile = tuple((_cap(len(s)), _cap(z)) for s, z in even)
    plan = _plan(profile, any(s for s, _ in folded), bool(post))
    if plan is None and all(pair == (1, 1) for pair in profile):
        from .superdock62_odd_odd import minimal_edges
        return minimal_edges(even, ordinary, parity == {0})
    if plan is None:
        from .superdock62_interleave import interleave
        return interleave(even, ordinary, parity == {0})
    order, (kind, alpha, beta) = plan
    core = [even[k] for k in order]
    alpha = _root_walk(alpha, [len(s) for s, _ in core])
    shallow = [item for item in folded if not item[0]]
    folded = [item for item in folded if item[0]]
    early = [(s, 0) for _, s in pre]
    late = [(s, len(ordinary[k])-len(s)) for k, s in post]
    folded.sort(key=lambda item: -len(item[0]))
    p, h, w = len(pre), len(post), len(folded)
    a = "".join(_step(s, k) for k, (_, s) in enumerate(pre+post))
    prelen = sum(len(s) for _, s in pre)
    back = _turn(_neg(_stair(h)[::-1]), p)
    undo = back+_turn(_stair(h), p)
    if kind == "R":
        rows = early+core+late+folded+shallow
        layers = _layers(folded, p+h)[0]
        first = a[:prelen]+_turn(alpha, p)+a[prelen:]+layers
        residual = back+_turn(beta, p)+_turn(_stair(h+w+len(shallow)), p)
    elif kind == "L":
        rows = early+late+folded+core+shallow
        forward = "".join(_step(s[:-1], p+h+k) for k, (s, _) in enumerate(folded))
        first = a+forward+_turn(alpha, p+h+w)+_turn(_neg(_stair(w)[::-1]), p+h)
        residual = undo+_turn(_stair(w), p+h)+_turn(beta, p+h+w)+_turn(_stair(len(shallow)), p+h+w)
    else:
        rows = early+late+core+folded+shallow
        first = a+_insert_at(_turn(alpha, p+h), 2, _layers(folded, p+h)[0])
        rev = _neg(_turn(beta, p+h)[::-1])
        residual = (_neg(_insert_at(rev, 0, undo)[::-1])
                    + _turn(_stair(w+len(shallow)), p+h))
    (x, y), slots = _slots(rows, first)
    if parity == {0}:
        q, r = divmod(len(slots), 4)
        positive = "UURR"*q + _walk((2,)*r, False)
    else:
        positive = _turn(_stair(len(slots)), 1)
    n = sum(1+len(row)+sum(row) for row in branches)
    return _realize(n, [z for _, z in rows], slots, first, residual+positive,
                    0, (x, y))
