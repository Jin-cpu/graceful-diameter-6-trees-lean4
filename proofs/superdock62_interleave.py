"""Expandable two-phase connectors, with no table of paths or instance labels.

Only four even-length rows are exceptional. Active and terminal counts,
respectively, define the letters below. Each positive count can be increased
by any even amount. See superdock62_interleave.md for the translation proof.
"""
from collections import defaultdict
from functools import lru_cache

from .superdock62_seam import _neg, _turn, _stair, _realize
from .superdock62_odd_odd import _expand, _tail

QUOTA = {"B": (0, 0), "X": (2, 0), "Y": (0, 2), "D": (2, 2), "C": (1, 1),
         "O": (1, 0), "I": (1, 2), "J": (2, 1), "S": (0, 1)}
LETTER = {v: k for k, v in QUOTA.items()}


def _rep(v):
    return 0 if not v else 2-v % 2


@lru_cache(None)
def _walks(n, length):
    """One forward witness per position and vector of charges."""
    states = {(0, 0, (0,)*n): ""}
    for _ in range(length):
        layer = {}
        for (x, y, v), s in states.items():
            for i, dx, dy, c in ((2*y, 1, 0, "R"), (2*y, -1, 0, "L"),
                                  (2*x-1, 0, 1, "U"), (2*x-1, 0, -1, "D")):
                if 0 <= i < n and v[i] < 2 and x+dx >= 0 and y+dy >= 0:
                    cost = v[:i]+(v[i]+1,)+v[i+1:]
                    layer[x+dx, y+dy, cost] = s+c
        states = layer
    result = defaultdict(dict)
    for (x, y, v), s in states.items():
        if x-y in (0, 1):
            result[v.count(1), x+y][v] = s
    return result


@lru_cache(None)
def _alternatives(n, length):
    """All bounded paths, including different insertion sites at equal states.

    Each layer extends every prefix once.  Charge quotas are at most two and
    the caller uses at most eleven ranks.  Exhaustiveness here concerns only
    this bounded path model, not arbitrary graceful labelings or insertions.
    """
    result = defaultdict(lambda: defaultdict(dict))
    states = {(0, 0, (0,)*n): ("",)}
    for _ in range(length):
        layer = defaultdict(list)
        for (x, y, v), words in states.items():
            for c in "RLUD":
                horizontal = c in "RL"
                i = 2*y if horizontal else 2*x-1
                dx = (c == "R")-(c == "L")
                dy = (c == "U")-(c == "D")
                if 0 <= i < n and v[i] < 2 and x+dx >= 0 and y+dy >= 0:
                    cost = v[:i]+(v[i]+1,)+v[i+1:]
                    layer[x+dx, y+dy, cost].extend(word+c for word in words)
        states = layer
    for (x, y, v), words in states.items():
        if x-y in (0, 1):
            for word in words:
                result[v.count(1), x+y][v][word] = None
    return {key: {v: tuple(words) for v, words in values.items()}
            for key, values in result.items()}


@lru_cache(None)
def _gaps(word, n):
    """First single crossing and last excursion available at each rank gap.

    Store the coefficient of X^r at digit r+1 in base 16. No digit exceeds
    eight in a one-pair comparison. A shift of two ranks multiplies by 256.
    """
    def unit(r):
        return 1 << (4*(r+1))

    prefix, pair = [0], []
    x = y = 0
    for c in word+" ":
        h, v = 2*y, 2*x-1
        pair.append((unit(h)+unit(v+2), unit(h+2)+unit(v)))
        if c == " ":
            break
        prefix.append(prefix[-1]+unit(h if c in "RL" else v))
        x += (c == "R")-(c == "L")
        y += (c == "U")-(c == "D")
    cost = prefix[-1]
    targets = defaultdict(list)
    for r in range(n+1):
        d = unit(r)
        shifted = cost % d + (cost//d)*d*256
        for count in (1, 2):
            targets[shifted+count*(unit(r)+unit(r+1))].append(r)
    single, double = {}, {}
    for i, u in enumerate(pair):
        for out, a in zip(("RU", "UR"), u):
            value = prefix[i]+a+(cost-prefix[i])*256
            for r in targets.get(value, ()):
                single.setdefault(r, (i, out))
            for j in range(len(word), i-1, -1):
                for back, b in zip(("DL", "LD"), pair[j]):
                    value = cost+255*(prefix[j]-prefix[i])+a+b
                    for r in targets.get(value, ()):
                        double[r] = i, out, j, back
    return single, double


def _connect(a, b, n, grow_i, grow_j):
    if not (grow_i or grow_j):
        return None, None
    u, v = _gaps(a, n)
    x, y = _gaps(b, n)
    if grow_i and grow_j:
        for i in u:
            if n-i not in y:
                continue
            for j in v:
                if (n-j in x and i <= j and u[i][0] <= v[j][0]
                        and x[n-j][0] <= y[n-i][0]):
                    return i, j
    elif grow_i:
        for i in u:
            if n-i in y:
                return i, None
    else:
        for j in v:
            if n-j in x:
                return None, j
    return None


@lru_cache(None)
def _matches(n, m, l, singles_a, singles_b, ordinary, grow_i, grow_j,
             alternatives=False):
    answers = {}
    source = _alternatives if alternatives else _walks
    reverse = source(n, l)
    for (ones, end), left in source(n, m).items():
        if ones != singles_a:
            continue
        right = reverse.get((singles_b, n-end), {})
        for v, paths_a in left.items():
            for w, paths_b in right.items():
                ranks = "".join(LETTER[pair] for pair in zip(v, reversed(w)))
                if any(ranks.count(c) != num for c, num in zip("IJOS", ordinary)):
                    continue
                core = "".join(sorted(c for c in ranks if c in "BXYDC"))
                if core in answers:
                    continue
                for a in paths_a if alternatives else (paths_a,):
                    for b in paths_b if alternatives else (paths_b,):
                        gaps = _connect(a, b, n, grow_i, grow_j)
                        if gaps is not None:
                            answers[core] = ranks, a, b, gaps
                            break
                    if core in answers:
                        break
    return answers


def _seeds(num):
    if num < 4:
        yield num
    else:
        yield 2+num % 2
        yield num % 2
        if num % 2 == 0:
            yield 4


def plan(core, p, q, o=0, s=0):
    """Only a bounded number of ranks are used to find a repeatable connector."""
    core = "".join(sorted(core))
    for alternatives in (False, True):
        for i in _seeds(p):
            for j in _seeds(q):
                ranks = core+"I"*i+"J"*j+"O"*o+"S"*s
                if len(ranks) > 11:
                    continue
                a, b = zip(*(QUOTA[r] for r in ranks))
                options = _matches(len(ranks), sum(a), sum(b), a.count(1), b.count(1),
                                   (i, j, o, s), p != i, q != j, alternatives)
                if core in options:
                    return options[core], (p-i)//2, (q-j)//2
    return None


def _insert(word, n, gap1, gap2, g, h):
    if not g and not h:
        return word
    singles, doubles = _gaps(word, n)
    s, forward = singles[gap1] if g else (0, "")
    t, out, u, back = doubles[gap2] if h else (len(word), "", len(word), "")
    assert s <= t <= u
    return word[:s]+forward*g+word[s:t]+out*h+word[t:u]+back*h+word[u:]


def expand(result):
    (ranks, a, b, (i, j)), g, h = result
    n = len(ranks)
    a = _insert(a, n, i, j, g, h)
    b = _insert(b, n, n-j if h else None, n-i if g else None, h, g)
    if h:
        ranks = ranks[:j]+"JJ"*h+ranks[j:]
    if g:
        ranks = ranks[:i]+"II"*g+ranks[i:]
    return ranks, a, _turn(_neg(b), len(ranks)+1)


def interleave(even, ordinary, all_even):
    """Return None if this sufficient family does not include the given rows."""
    from .superdock62_uniform import _slots

    pool = defaultdict(list)
    for stars, z in even:
        pool[LETTER[_rep(len(stars)), _rep(z)]].append((stars, z))
    core = "".join(c*len(roots) for c, roots in pool.items())
    for row in ordinary:
        stars = [v for v in row if v]
        z = len(row)-len(stars)
        pool[LETTER[_rep(len(stars)), _rep(z)]].append((stars, z))
    result = plan(core, len(pool["I"]), len(pool["J"]))
    if result is None and pool["O"]:
        result = plan(core, len(pool["I"]), len(pool["J"]), o=1)
    if result is None and pool["S"]:
        result = plan(core, len(pool["I"]), len(pool["J"]), s=1)
    if result is None and pool["O"] and pool["S"]:
        result = plan(core, len(pool["I"]), len(pool["J"]), o=1, s=1)
    if result is None:
        return None
    rank, a, b = expand(result)
    block = [pool[c].pop() for c in rank]
    r = len(pool["O"])
    rows = pool["O"]+block+pool["S"]
    first = _expand(_stair(r)+_turn(a, r), [len(s) for s, _ in rows])
    second = _turn(_neg(b[::-1]), r)+_turn(_stair(len(pool["S"])), r+len(rank))
    point, slots = _slots(rows, first)
    size = sum(1+len(s)+z+sum(s) for s, z in rows)
    return _realize(size, [z for _, z in rows], slots, first, second+_tail(len(slots), all_even),
                    0, point)
