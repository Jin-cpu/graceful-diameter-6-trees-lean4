"""Grid constructions for two unbounded subfamilies of Superdock 6.2."""

from functools import lru_cache
from itertools import permutations, product

from .superdock62 import closed_form_nice_walk, reduce_odd_branches_lemma21


def _turn(word, offset):
    return word.translate(str.maketrans("UDRL", "RLUD")) if offset % 2 else word


def _neg(word):
    return word.translate(str.maketrans("UDRL", "DULR"))


def _stair(n):
    return "RU" * (n // 2) + "R" * (n % 2)


def _owners(path):
    lo, hi = [], []
    x = y = 0
    for step in path:
        j = 2*y if step in "RL" else 2*x-1
        (lo if step in "RD" else hi).append(j)
        x += (step == "R") - (step == "L")
        y += (step == "U") - (step == "D")
    assert (x, y) in ((4, 3), (3, 3)) and len(lo)-len(hi) == x-y
    return [z for pair in zip(lo, hi) for z in pair] + lo[len(hi):]


def _step(row, j):
    return _turn("RL" * (len(row)//2) + "R", j)


def _realize(n, residual, slots, first, second, restore, rank, *, owners=None):
    """Labels and weights are removed from opposite or matching interval ends."""
    d = len(residual)
    q = d//2
    assert d == 2*q+1
    if owners is None:
        assert len(slots) == len(first)

    def label(i):
        return n-i//2 if i % 2 == 0 else 1+i//2

    edges = [(0, label(i)) for i in range(d)]
    a, b, c = q+1, n-q-1, q+1

    def emit(s):
        nonlocal a, b, c
        x, high = a-c, b+c
        host = x if s in "UD" else high
        v = a if s in "RD" else b
        weight = c if s in "DL" else c + b-a
        assert a <= b and abs(host-v) == weight
        assert 0 < host < a or b < host <= n
        edges.append((host, v))
        a += s in "RD"
        b -= s in "LU"
        c += s in "DL"

    if owners is None:
        for s in first:
            emit(s)
    else:
        # A whole block may use a permutation of endpoint weights internally.
        assert not first and not any(residual) and rank == d
        count = len(owners)
        assert count >= d and (count-d) % 2 == 0
        stage = [(label(i), label(d+j)) for j, i in enumerate(owners)]
        a += (count+1)//2
        b -= count//2
        c += (count-d)//2
        used = set(range(q+1, c)) | set(range(c+b-a+1, n-q))
        assert len(used) == count and {abs(u-v) for u, v in stage} == used
        edges.extend(stage)
    x, high = a-c, b+c
    corner = rank if isinstance(rank, tuple) else ((rank+1)//2, rank//2)
    assert (x, n-high) == corner
    rem = {label(i): v for i, v in enumerate(residual + slots)}
    assert len(rem) == d+len(slots)
    stops = []
    for s in second:
        stops.append((x, high, s))
        rem[x if s in "UD" else high] -= 1
        x += (s == "R") - (s == "L")
        high += (s == "D") - (s == "U")
    assert all(z >= 0 and z % 2 == 0 for z in rem.values()), rem
    for x, high, s in stops:
        assert (a-c, b+c) == (x, high)
        for z in "UD" * (rem.pop(x, 0)//2) + "RL" * (rem.pop(high, 0)//2):
            emit(z)
        emit(s)
    assert not any(rem.values()) and a == b+1 and len(edges) == n
    edges.extend((0, n+i) for i in range(1, restore+1))
    return edges


def _possible(axis, start, budget, end):
    active = [i for i, a in enumerate(axis) if a]
    if end is not None:
        if (budget+start-end) % 2:
            return False
        active.append(end)
    if not active:
        return True
    lo, hi = min(active), max(active)
    left, right = abs(start-lo), abs(start-hi)
    if end is not None:
        left += abs(end-hi)
        right += abs(end-lo)
    return hi-lo + min(left, right) <= budget


@lru_cache(None)
def _walk(word, strict):
    """Layered DP on a bounded word, with no traversal of predecessor states."""
    n = len(word)
    X, Y = word[::2] + (0,), (0,) + word[1::2] + (0,)
    ex, ey = (n//2, (n+1)//2) if strict else (None, None)
    area = sum(i*v for w in (X, Y) for i, v in enumerate(w))
    if strict and (area - ex*ey) % 2:
        return None
    states = {(0, 0, X, Y): ""}
    for k in range(sum(word), 0, -1):
        layer = {}
        for (x, y, u, v), path in states.items():
            if not strict and (u[x] == k or v[y] == k):
                return path + ("U" if u[x] else "R") * k
            if not _possible(u, x, sum(v), ex) or not _possible(v, y, sum(u), ey):
                continue
            if u[x]:
                U = u[:x] + (u[x]-1,) + u[x+1:]
                if y+1 < len(v):
                    layer.setdefault((x, y+1, U, v), path+"U")
                if y:
                    layer.setdefault((x, y-1, U, v), path+"D")
            if v[y]:
                V = v[:y] + (v[y]-1,) + v[y+1:]
                if x+1 < len(u):
                    layer.setdefault((x+1, y, u, V), path+"R")
                if x:
                    layer.setdefault((x-1, y, u, V), path+"L")
        if not layer:
            return None
        states = layer
    return next((v for (x, y, _, _), v in states.items()
                 if not strict or (x, y) == (ex, ey)), None)


def _chain(atoms, pos, reverse=False):
    parts = []
    for atom in (reversed(atoms) if reverse else atoms):
        if isinstance(atom, tuple):
            word = atom[::-1] if reverse else atom
            parts.append(_turn(_walk(word, True), pos))
            pos += len(word)
            continue
        route = closed_form_nice_walk(atom)
        if reverse:
            route = tuple(len(atom)+1-i for i in reversed(route))
        visit = (0,) + tuple(route) + (len(atom)+1,)
        for a, i, b in zip(visit, visit[1:], visit[2:]):
            assert (a-b) % 2 == 0
            direction = "U" if i % 2 else "R"
            parts.append(_turn(direction if b >= a else _neg(direction), pos)
                         * (abs(b-a)//2))
        pos += len(atom)
    return "".join(parts), pos

# Core ranks are read from left to right, starting with rank zero.
_CIRCUIT = ("ADZBCEF", "RRRLUULURDRUR", "RURUURDDLLDL")
_ALT = ("AZBDEFC", "RRRLRULRULURR", "RUURRLDRLDLL")


@lru_cache(None)
def _middle(config, t, before, after, strict):
    ranks, first, _ = config
    owners = "".join(ranks[i] for i in _owners(first))
    names = sorted(set(owners))
    base = dict(zip("ABCDEF", ((1, 3, 2, 2), (1, 1), (1, 1), (1,), (t,), (1, 1))))
    words = [sorted(set(permutations(seq + (0,)*(owners.count(z)-len(seq)))))
             for z in names for seq in (base[z],)]
    for pattern in product(*words):
        src = dict(zip(names, map(iter, pattern)))
        core = tuple(next(src[z]) for z in owners)
        path = _walk((2,)*before + core + (2,)*after, strict)
        if path:
            return core, path
    return None


def _layout(t, before, after, a, b):
    """Choose the central block, and whether to reverse the inner factors."""
    if t % 2 == before % 2:
        if t == 1:
            return _CIRCUIT, False
        if a == 1:
            return _ALT, False
        return ("FBDCZEA", "RRRULUULDURRR", "RUURURDUDLDDLL"), False
    if after == 3:
        if t == 2:
            return _CIRCUIT, True
        if a == 1:
            return ("AZBEDFC", "RRRLRULRLURURLR", "RURURLDLDL"), True
        return ("BDZCAEF", "RRUURLULDRRUR", "RURUURLRDDLLDL"), True
    # C now finishes the positive walk with two odd stars and one zero.
    if a == 1:
        return ("AZBEDF", "RRRLRULRLURU", "RURUDLDL"), False
    if b == 3:
        word = "RRUDRULDRLUURU" if t == 1 else "RRRULUDDRLUURU"
        return ("BZDAEF", word, "RURUDLDL"), False
    return ("AZDBEF", "RRRULDRLUURU", "RURUDRUDLLDL"), False


def _free_even_slots(atoms):
    """Positions with zero mandatory motion, counted before any reflection."""
    free = set()
    pos = 0
    for atom in atoms:
        if atom == "eeee" or (atom.startswith("ee") and atom.endswith("ee")):
            free.update((pos+1, pos+len(atom)-2))
        pos += len(atom)
    return free


class _OutsideBundles(ValueError):
    """The sufficient small-row grouping is unavailable on this side."""


def _bundles(rows):
    """Strict groups, entirely before the ordinary reduction on this side."""
    ordinary, buckets = [], {}
    for idx, s in rows:
        if 0 not in s or sum(v % 2 == 0 and v > 0 for v in s) >= 3:
            ordinary.append((idx, s))
            continue
        odds = [v for v in s if v % 2]
        evens = [v for v in s if v and v % 2 == 0]
        kind = len(evens)
        if kind == 0 and (len(odds) != 2 or max(odds) < 3):
            raise _OutsideBundles("expected two odd stars with at least one of size three or more")
        if kind == 2 and not odds:
            kind = 3
        buckets.setdefault(kind, []).append((idx, odds, evens))

    prefix, factors = [], []
    for kind, group in buckets.items():
        if kind == 1:
            forms = ("120", "021")
        elif kind == 2:
            forms = ("12012", "12102")
        elif kind == 3:
            forms = ("202", "220", "022", "022")
        else:
            forms = ("130", "013", "310", "031")
        m = len(forms)
        if len(group) % m:
            raise _OutsideBundles("incomplete group of small rows on one side")
        for start in range(0, len(group), m):
            for j, form in enumerate(forms):
                idx, odds, evens = group[start+j]
                if kind == 0:
                    odds.sort()
                o = form.count("1") + form.count("3")
                pad, odds = odds[:len(odds)-o], odds[len(odds)-o:]
                values = {"0": [0], "1": odds, "2": evens, "3": odds[1:]}
                block = [values[z].pop(0) for z in form]
                assert not pad or j == 0 or j == m-1
                prefix.append((idx, pad+block if j == 0 else block+pad))
                if j == m-1:
                    factors.append(tuple(map(int, "".join(forms))))
                factors.extend(["o"] * len(pad))
    return ordinary, prefix, factors


def _reduce(rows):
    """Put a real zero in place of each temporary even star."""
    ordinary, prefix, groups = _bundles(rows)
    ordered, factors, rest = reduce_odd_branches_lemma21(ordinary)
    free = _free_even_slots(factors)
    pos = 0
    for _, s in ordered:
        if 0 in s:
            u = s.index(0)
            v = next(k for k in range(len(s)) if pos+k in free)
            s[u], s[v] = s[v], s[u]
        pos += len(s)
    return prefix + ordered, groups + factors, rest


def _partition(tail):
    outer, inner, shallow = [], [], []
    for i, row in enumerate(tail):
        if any(type(v) is not int or v < 0 for v in row) or len(row) % 2 != 1:
            raise ValueError("expected odd rows of nonnegative integers")
        s = [v for v in row if v]
        if not s:
            shallow.append(len(row))
            continue
        if len(s) % 2 == 0:
            s.append(0)
        (outer if len(s) == len(row) else inner).append((i, s))
    return _reduce(outer), _reduce(inner), shallow


def _inputs(base):
    fields = "AFBCDE"
    stars, zeros = {}, {}
    low = ((1, 3, 2, 2), (1, 1), (1, 1), (1, 1), (1,), (1,))
    for row in base:
        if any(type(v) is not int or v < 0 for v in row):
            raise ValueError("expected nonnegative integers")
    for k, row, need, m in zip(fields, base, low, (1, 2, 3, 3, 2, 2)):
        s = [v for v in row if v]
        z = len(row)-len(s)
        if (z < m or (z-m) % 2 or len(s) != len(need)
                or (k != "E" and sum(v % 2 for v in s) != sum(v % 2 for v in need))
                or (k == "A" and not any(v >= 3 and v % 2 for v in s))):
            raise ValueError("invalid base row " + k)
        stars[k], zeros[k] = s, z
    return stars, zeros


def _uniform(tail):
    """All positive star sizes have a common parity. Empty support is allowed."""
    seen = set()
    for row in tail:
        if len(row) % 2 != 1 or any(type(v) is not int or v < 0 for v in row):
            raise ValueError("expected odd rows of nonnegative integers")
        seen.update(v % 2 for v in row if v)
    return seen


def _split_uniform(tail):
    pre, post, folded = [], [], []
    for k, row in enumerate(tail):
        s = [a for a in row if a]
        if len(s) % 2 == 0:
            folded.append((s, len(row)-len(s)))
        elif len(s) == len(row):
            pre.append((k, s))
        else:
            post.append((k, s))
    return pre, post, folded


def _layers(folded, rank):
    """Give two active slots each to every root in a shrinking prefix."""
    rows = sorted(folded, key=lambda item: -len(item[0]))
    remaining = [p for s, p in rows]
    slots, walks = [], []
    width = len(rows)
    depth = 0
    while width:
        while width and len(rows[width-1][0]) <= depth:
            width -= 1
        if not width:
            break
        out = _turn(_stair(width), rank)
        walks.append(out + _neg(out[::-1]))
        slots.extend(rows[i][0][depth] for i in range(width))
        slots.extend(rows[i][0][depth+1] for i in reversed(range(width)))
        depth += 2
    return "".join(walks), slots, remaining


def _terminal_evens(count):
    groups, rem = divmod(count, 4)
    last = "URUDLU" if rem == 3 else "URLU" if rem == 2 else "UU" if rem else ""
    return "UURR"*groups + last


def _uniform_four(tail, parity):
    pre, post, folded = _split_uniform(tail)
    active = pre+post
    rank = len(active)
    extra, more, zeros = _layers(folded, rank)
    first = "".join(_step(s, k) for k, (_, s) in enumerate(active)) + extra
    slots = [a for _, s in active for a in s]+more
    residual = [len(tail[k])-len(s) for k, s in active] + zeros
    out = _stair(len(post))
    excursion = _turn(_neg(out)+out[::-1], rank+1)
    if parity == {0}:
        positive = _terminal_evens(len(slots))
    else:
        positive = _turn(_stair(len(slots)), 1)
    second = excursion + _turn(_stair(len(zeros)), rank) + positive
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, rank)


def seam_edges(A, F, B, C, D, E, r=3, *, tail=()):
    """Return edges on labels 0,...,n with the center at 0. See the companion note."""
    base = (A, F, B, C, D, E)
    if type(r) is not int or r < 1 or len(tail) % 2:
        raise ValueError("expected at least one direct leaf and even tail length")
    stars, zeros = _inputs(base)
    folded = []
    uniform_odd = 0 not in _uniform(tail)
    if uniform_odd:
        pre, post, folded = _split_uniform(tail)
        left = ["o"]*sum(len(s) for _, s in pre)
        right = ["o"]*sum(len(s) for _, s in post)
        i, j, shallow = 0, 0, []
    else:
        (pre, left, i), (post, right, j), shallow = _partition(tail)
    t = 2 - stars["E"][0] % 2
    config, reverse = _layout(t, i, j, zeros["A"], zeros["B"])
    ranks, first, circuit = config
    finish = "C" not in ranks
    if reverse:
        post = [(k, s[::-1]) for k, s in reversed(post)]
    if finish and uniform_odd:
        folded.append((stars["C"], zeros["C"]))
        finish = False
    if finish:
        c = stars["C"]
        post.append(("C", [0]+c if j == 1 else c+[0]))
    middle, connector = _middle(config, t, i, j if reverse else 0, True)
    owners = "".join(ranks[k] for k in _owners(first))
    core = []
    for k, v in zip(owners, middle):
        if v:
            values = stars[k]
            idx = min((h for h, a in enumerate(values) if a >= v and (a-v) % 2 == 0),
                      key=values.__getitem__)
            core.append(values.pop(idx))
        else:
            core.append(0)

    # Stage one. Shallow roots wait until the closed excursion is complete.
    p, h = len(pre), len(post)
    rank = p+len(ranks)+h
    first = ("".join(_step(s, k) for k, (_, s) in enumerate(pre))
             + _turn(first, p)
             + "".join(_step(s, p+len(ranks)+k) for k, (_, s) in enumerate(post)))
    slots = [a for _, s in pre for a in s] + core + [a for _, s in post for a in s]
    extra, more, deferred = _layers(folded, rank)
    first += extra
    slots += more
    shallow += deferred
    sizes = dict(zip("AFBCDEZ", [len(row) for row in base]+[0]))
    residual = ([0]*p + [sizes[k]-owners.count(k) for k in ranks]
                + [(len(C) if k == "C" else len(tail[k]))-len(s) for k, s in post]
                + shallow)

    # Stage two, first return to old roots, then serve the active stars.
    out = _stair(h)
    excursion = _turn(_neg(out + _turn(circuit, h) + _neg(out[::-1])), rank+1)
    shallow_path = _turn(_stair(len(shallow)), rank)
    prefix, pos = _chain(left, 0)
    assert pos+i == sum(len(s) for _, s in pre)
    bridge = _turn(connector, pos)
    pos += i + len(core) + (j if reverse else 0)
    suffix, pos = _chain(right, pos, reverse)
    end = ()
    if not reverse:
        end = (2,)*j
        if finish:
            end += (0, 1, 1) if j == 1 else (1, 1, 0)
    last = _turn(_walk(end, False), pos) + _turn(_stair(len(more)), pos+1)
    second = excursion + shallow_path + prefix + bridge + suffix + last
    n = 1 + sum(1+len(row)+sum(row) for row in (*base, *tail))
    return _realize(n, residual, slots, first, second, r-1, rank)


def _hook_layers(tail):
    """Normalize O and I independently; only their boundary may join factors."""
    outer, inner, folded = _split_uniform(tail)
    early, left, rem = reduce_odd_branches_lemma21(outer)
    returning, right, end = reduce_odd_branches_lemma21(inner)
    rank = len(early)+len(returning)
    extra, more, zeros = _layers(folded, rank)
    parity = {value % 2 for value in more}
    if len(parity) > 1:
        return None
    suffix = 0
    if not rem:
        left += right
        rem = end
    elif not right:
        blocks, rem = divmod(rem+end, 4)
        left += ['eeee']*blocks
    elif rem+end == 4:
        returning = [(idx, stars[::-1]) for idx, stars in reversed(returning)]
        left += ['eeee'] + [atom[::-1] for atom in reversed(right)]
        rem = 0
    elif rem == end == 1 and right == ['o']*3:
        left.append('eoooe')
        rem = 0
    elif not end and all(atom == 'o' for atom in right):
        suffix = len(right)
    else:
        return None
    trailing = suffix+len(more)
    if rem == 1 and parity != {0} and trailing in (1, 2) and early:
        idx, stars = early[-1]
        move = 3-trailing
        if (left[-move:] == ['o']*move and len(stars) > move
                and stars[-1] % 2 == 0 and all(val % 2 for val in stars[-move-1:-1])):
            early[-1] = idx, stars[:-move-1] + [stars[-1]] + stars[-move-1:-1]
            del left[-move:]
            suffix += move
            trailing += move
    if not suffix and parity != {1}:
        terminal = _terminal_evens(rem+trailing)
    elif parity == {0}:
        return None
    elif not rem:
        terminal = _turn(_stair(trailing), 1)
    elif rem == 2 and not trailing % 2:
        terminal = 'URLU' + 'RU'*(trailing//2)
    elif rem == 1 and trailing in (3, 4):
        terminal = 'UURDR' + 'U'*(trailing-3)
    else:
        return None
    active = early+returning
    first = ''.join(_step(stars, idx) for idx, (_, stars) in enumerate(active)) + extra
    slots = [value for _, stars in active for value in stars] + more
    residual = [len(tail[idx])-len(stars) for idx, stars in active] + zeros
    out = _stair(len(returning))
    excursion = _turn(_neg(out)+out[::-1], rank+1)
    prefix, pos = _chain(left, 0)
    assert pos+rem+trailing == len(slots)
    second = excursion + _turn(_stair(len(zeros)), rank) + prefix + _turn(terminal, pos)
    total = sum(1+len(row)+sum(row) for row in tail)
    return _realize(total, residual, slots, first, second, 4, rank)


def mixed_layer_edges(tail, *, hook=False):
    """Four center leaves, complete odd rows and common-parity folded rows.

    A nonempty row is complete with an odd number of active stars, shallow
    with odd length, or has positive even active count, positive odd zero
    count.  Positive sizes of all folded rows share a parity.  Complete rows
    may mix star parities.  When folded sizes are odd, their Lemma 2.1
    reduction must leave zero or two even stars.  Even folded sizes impose
    no condition on the residue. The optional hook admits returning odd-active
    rows before the layers and permits EOOO and EOOOO endings.
    """
    if len(tail) % 2 != 1:
        raise ValueError("expected an odd number of nonempty rows")
    _uniform(tail)
    if hook:
        return _hook_layers(tail)
    complete, folded, shallow, folded_parity = [], [], [], set()
    for i, row in enumerate(tail):
        stars = [v for v in row if v]
        zeros = len(row)-len(stars)
        if not stars:
            shallow.append(([], zeros))
        elif not zeros:
            complete.append((i, stars))
        elif len(stars) % 2 == 0:
            folded.append((stars, zeros))
            folded_parity.update(v % 2 for v in stars)
        else:
            return None
    ordered, factors, end = reduce_odd_branches_lemma21(complete)
    if len(folded_parity) > 1 or (folded_parity == {1} and end not in (0, 2)):
        return None
    folded.sort(key=lambda item: -len(item[0]))
    rank = len(ordered)
    extra, more, _ = _layers(folded, rank)
    first = "".join(_step(stars, k) for k, (_, stars) in enumerate(ordered)) + extra
    slots = [v for _, stars in ordered for v in stars] + more
    residual = [0]*rank + [z for _, z in folded+shallow]
    prefix, pos = _chain(factors, 0)
    assert pos+end == len(slots)-len(more)
    if not more or folded_parity == {0}:
        terminal = _terminal_evens(end+len(more))
    elif end == 0:
        terminal = _turn(_stair(len(more)), 1)
    else:
        assert end == 2 and len(more) % 2 == 0
        terminal = "URLU" + "RU"*(len(more)//2)
    positive = prefix + _turn(terminal, pos)
    second = _turn(_stair(len(folded)+len(shallow)), rank) + positive
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, rank)


def mixed_pair_edges(tail):
    """Construct the four schedules of Superdock62CrossCounts.

    An odd number of odd stars gives an odd pivot. Otherwise reserve
    a positive even pivot if present, or fold the row into the suffix.
    Return None when the four counts fail the sufficient test.
    """
    return _pivot_edges(tail, borrow=False)


def zero_partner_edges(tail):
    """Pair one surplus even pivot with a zero from the same return group.

    This extension is separate from the Lean CrossCounts test. It uses one
    row with e = 0 or 1 mod 4 among the even pivots in the odd-sized group.
    """
    return _pivot_edges(tail, borrow=True)


def _fold_selection(tail):
    """Return the optional rows to fold, or None if no permitted partition works.

    Odd-pivot counts a and c are fixed. Each of b,d ranges over an interval.
    For either common parity it suffices to keep the smallest possible counts.
    """
    a = c = 0
    fixed = [0, 0]
    optional = [[], []]
    for i, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        late = int(z >= 2)
        if o % 2:
            c += late
            a += 1-late
        elif e:
            if o and z:
                optional[late].append(i)
            else:
                fixed[late] += 1
    b, d = fixed
    left, right = optional
    if (b % 2 <= len(left) and d % 2 <= len(right)
            and (c % 2 == 0 or b == 0 or a > 0)):
        return set(left[b % 2:] + right[d % 2:])
    if c % 2 == 0 and 1-b % 2 <= len(left) and 1-d % 2 <= len(right):
        return set(left[1-b % 2:] + right[1-d % 2:])
    return None


def mixed_fold_edges(tail):
    """Allow closed returns on rows with positive even o and positive z."""
    return _pivot_edges(tail, borrow=False, mixed_fold=True)


def _even_pairs(evens):
    if not evens:
        return []
    use_zero = len(evens) % 2
    partner = 0 if use_zero else evens[1]
    rest = evens[2-use_zero:]
    return list(zip(rest[::2], rest[1::2])) + [(evens[0], partner)]


def _turn_selection(tail):
    """Pair the two kinds of crossings separately. Leave at most one turn."""
    odd, even, weak = [], [], []
    for i, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        if o % 2 or not z or not o+e:
            continue
        (even if e >= 2 else odd if o else weak).append(i)
    if sum(len(g) % 2 for g in (odd, even, weak)) > 1:
        return None
    # An odd-sized group must be last. The remaining weak rows are pivots.
    return (even+odd if len(odd) % 2 else odd+even) + weak[:len(weak) % 2]


def turn_edges(tail):
    """Match MixedFold.Test, including the positive-even crossings."""
    return _pivot_edges(tail, borrow=False, turn=True)


def _terminal_selection(tail):
    """Return the index of a terminal row, or -1 when all deep rows fit."""
    count = 0
    bad, tip = [], None
    for i, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        if o+e == 0:
            continue
        if z > e:
            bad.append(i)
        if o % 2 == 0:
            count += 1
            if e != 1:
                tip = i
    if count % 2 == 0:
        return None if bad else -1
    if not bad:
        return tip
    i = bad[0]
    row = tail[i]
    o = sum(v % 2 for v in row)
    return i if len(bad) == 1 and o % 2 == 0 and len(row)-row.count(0)-o != 1 else None


def terminal_edges(tail):
    """Absorb one zero per positive even host and allow one terminal row."""
    return _pivot_edges(tail, borrow=False, terminal=True)


def _bridge_selection(tail):
    """Choose a last deep row by counts. No traversal of possible orders."""
    deep = []
    blocked = even = 0
    for i, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        if o+e:
            deep.append((i, o, e, z))
            blocked += int(z > e)
            even += int(o % 2 == 0)
    for i, o, e, z in deep:
        if z and blocked == int(z > e) and (e or z >= 2 or even % 2 == int(o % 2 == 0)):
            return i
    return None


def _shifted_odd_hosts(odds):
    """After RUU the first low host and the fourth (high) host form a pair."""
    m = len(odds)
    assert m
    if m == 1:
        return list(odds)
    if m == 2:
        return [odds[0], 0, 0, 0, odds[1]]
    if m % 2:
        return odds[:2]+[0]+odds[2:-1]+[0, odds[-1]]
    return odds[:2]+[0]+odds[2:-2]+[0, odds[-2], 0, odds[-1]]


def bridge_edges(tail):
    """Use a spare terminal zero, possibly after one unpaired even host."""
    return _pivot_edges(tail, borrow=False, terminal=True, bridge=True)


def even_pivot_edges(tail):
    """All rows allowed when the number of even pivots is even."""
    return _pivot_edges(tail, borrow=False, late_turn=True)


def donation_edges(tail):
    """Use a zero from a pure odd or shallow row before the closing walk."""
    return _pivot_edges(tail, borrow=False, late_turn=True, donate=True)


def rotation_edges(tail):
    """Place one even pivot inside two opposite returning rows."""
    return _pivot_edges(tail, borrow=False, late_turn=True, rotate=True)


def seam_parity_edges(tail):
    """Match one zero donor using the state at the cut between two rows."""
    return _pivot_edges(tail, borrow=False, late_turn=True, seam_parity=True)


def one_return_edges(tail):
    """Place one even pivot with spare zeros at the innermost turn."""
    return _pivot_edges(tail, borrow=False, one_return=True)


def _one_return(tail):
    a = b = c = p = 0
    candidates = []
    for i, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        if o % 2:
            a += z < 2
            c += z >= 2
        elif e:
            b += z < 2
            if z:
                candidates.append((i, o, z))
        elif o:
            p += 1
    for i, o, z in candidates:
        early = b-int(z < 2)
        if (p % 2 == 0 or o) and (c % 2 == 0 or early == 0 or (early % 2 == 0 and a)):
            return i
    return None


def five_bridge_edges(tail):
    """Reserve a pair from one of the two folded odd rows, as in FiveBridge."""
    return _pivot_edges(tail, borrow=False, five=True)


def _five_select(tail):
    # Both wings must leave a positive, odd number of zeros. Prefer
    # late rows so that an early unpaired pivot can still precede them.
    wings = []
    for j, row in enumerate(tail):
        o = sum(v % 2 for v in row)
        z = row.count(0)
        e = len(row)-o-z
        if o % 2 and z:
            wide = o >= 3 or (e >= 2 and e % 2 == 0 and z >= 2)
            wings.append((z >= 2, e > 0, wide, j))
    if len(wings) < 2:
        return None
    left, right = sorted(wings, reverse=True)[:2]
    if not left[1] and not right[1] or not (left[2] or right[2]):
        return None
    if not right[1]:
        left, right = right, left
    return left[3], right[3], left[2]


def _donor_cut(a, b, d, folded):
    """The j previous even pivots contribute floor(j/2) boundary pairs.
    A zero at even index j must be paid by the next pivot. At odd
    index j the preceding pivot must have paid it. No trial walks.
    """
    if not (len(b)+len(d)) % 2:
        return None
    donors = {}
    for k, (_, _, z, _) in enumerate(folded):
        donors.setdefault(z > 1, k)
    above = sum(len(r[3]) for r in a)
    for j, row in enumerate(b+d+[None]):
        if (above+j//2+j) % 2:
            if j <= len(b) and False in donors:
                return b, j, donors[False]
            if j >= len(b) and True in donors:
                return d, j-len(b), donors[True]
        if row is not None:
            above += len(row[3])
    return None


def _pivot_edges(tail, *, borrow, mixed_fold=False, turn=False, terminal=False, bridge=False,
                 late_turn=False, donate=False, rotate=False, seam_parity=False, five=False,
                 one_return=False):
    if len(tail) % 2 != 1:
        raise ValueError("expected an odd number of nonempty rows")
    _uniform(tail)
    wings = _five_select(tail) if five else ()
    if wings is None:
        return None
    early_odd, early_even, late_odd, late_even = [], [], [], []
    suffix_rows = []
    order = _turn_selection(tail) if turn else []
    if order is None:
        return None
    selected = _fold_selection(tail) if mixed_fold else set(order)
    if one_return:
        last = _one_return(tail)
        if last is None:
            return None
        selected = {last}
    tip = _bridge_selection(tail) if bridge else _terminal_selection(tail) if terminal else -1
    if selected is None or tip is None:
        return None
    for i, row in enumerate(tail):
        odds = [v for v in row if v % 2]
        evens = [v for v in row if v and v % 2 == 0]
        zeros = len(row)-len(odds)-len(evens)
        if i == tip or (five and i in wings[:2]):
            continue
        if len(odds) % 2:
            pivot, odds = odds[0], odds[1:]
            target = early_odd if zeros < 2 else late_odd
        elif evens and i not in selected:
            pivot, evens = evens[0], evens[1:]
            target = early_even if zeros < 2 else late_even
        else:
            residual = zeros-len(evens) % 2
            assert residual > 0 and residual % 2
            suffix_rows.append((i, odds, residual, evens))
            continue
        if terminal:
            assert zeros <= len(evens) and (len(evens)-zeros) % 2 == 0
            pairs = [(v, 0) for v in evens[:zeros]] + _even_pairs(evens[zeros:])
            target = early_odd if pivot % 2 else early_even
        else:
            pairs = _even_pairs(evens)
        target.append((i, pivot, odds, pairs))

    if borrow:
        if (len(early_even)+len(late_even)) % 2 == 0:
            return None
        late = bool(len(late_even) % 2)
        group = late_even if late else early_even
        # The positive row must preserve the state up to its pivot.
        k = next((j for j, r in enumerate(group) if len(r[3]) % 2 == 0), None)
        m = next((j for j, r in enumerate(suffix_rows) if (r[2] >= 2) == late), None)
        if k is None or m is None:
            return None
        partner = group.pop(k)
        i, odds, _, _ = suffix_rows.pop(m)
        group[:0] = [partner, (i, 0, odds, [])]

    if donate:
        if (len(early_even) != 1 or late_even or not suffix_rows or len(late_odd) > 1
                or any(group[3] for group in early_odd)):
            return None
        j, _, _, pairs = early_even[0]
        if 0 in tail[j] or len(pairs) % 2:
            return None
        i, odds, z, _ = suffix_rows.pop(0)
        (late_even if z > 1 else early_even).append((i, 0, odds, []))
    if seam_parity:
        cut = _donor_cut(early_odd, early_even, late_even, suffix_rows)
        if cut is None:
            return None
        group, j, pick = cut
        i, odds, _, _ = suffix_rows.pop(pick)
        group.insert(j, (i, 0, odds, []))
    inner_turn = None
    if rotate:
        if (not len(late_odd) % 2 or not (len(early_even)+len(late_even)) % 2
                or not sum(bool(s) for _, s, _, _ in suffix_rows) % 2):
            return None
        if late_even:
            y, p, so, _ = late_even.pop()
        else:
            pick = next((j for j, (i, *_) in enumerate(early_even) if 0 in tail[i]), None)
            if pick is None:
                return None
            y, p, so, _ = early_even.pop(pick)
        es = [v for v in tail[y] if v and v % 2 == 0]
        inner_turn = (so, tail[y].count(0)-len(es) % 2, es)
    late_tip = None
    if late_turn:
        if (len(early_even)+len(late_even)) % 2:
            return None
        if len(late_odd) % 2:
            late_tip = late_odd.pop()
    detached = None
    if five:
        if (len(early_even)+len(late_even)) % 2 == 0:
            return None
        detached_late = bool(late_even)
        if (late_odd and not detached_late) or any(s or es for _, s, _, es in suffix_rows):
            return None
        detached = (late_even if detached_late else early_even).pop()
    if bridge and len(early_even) % 2:
        # Pack every early zero, then leave the last pivot for the final row.
        detached = early_even.pop()
    active_folds = {i: (s, z, es) for i, s, z, es in suffix_rows if s or es}
    if one_return:
        active_folds[last] = active_folds.pop(last)
    folded = [active_folds[i] for i in order] if turn else list(active_folds.values())
    shallow = [z for _, s, z, es in suffix_rows if not s and not es]
    a, b = len(early_odd), len(early_even)
    c, d = len(late_odd), len(late_even)
    if b == 0 and d % 2 == 0 and not seam_parity:
        active = early_odd + late_odd + late_even
    elif (b+d) % 2 == 0 and c % 2 == 0:
        active = early_odd + early_even + late_even + late_odd
    elif b % 2 == d % 2 == (a+c) % 2 == 0:
        active = early_even + early_odd + late_odd + late_even
    elif b % 2 == d % 2 == a % 2 == 0 and a and c % 2:
        # Leave one A single, then pair B, the remaining A with C, and D.
        active = early_odd[:1] + early_even + early_odd[1:] + late_odd + late_even
    else:
        return None

    ordered, positive = [], []
    pos, skew = 0, False

    def pay(word, width):
        nonlocal pos
        positive.append(_turn(word, pos))
        pos += width

    def body(odds, pairs):
        nonlocal skew
        hosts = list(odds)
        pay(("RU" if skew else "UR") * (len(odds)//2), len(odds))
        for a, b in pairs:
            # The middle corner visits the partner's line. _realize
            # inserts the surplus pairs of charges on their own lines.
            hosts.extend((b, a) if skew else (a, b))
            pay("RR" if skew else "UU", 2)
            skew = not skew
        return hosts

    start = len(active) % 2
    if start:
        i, o, odds, pairs = active[0]
        assert o % 2
        pay("U", 1)
        ordered.append((i, [o]+body(odds, pairs)))
    for k in range(start, len(active), 2):
        left, right = active[k:k+2]
        # Interchange whole rows before allocating roots. Their return
        # status agrees and both bodies preserve the incoming corner.
        if right[1] == 0 and skew and not seam_parity:
            left, right = right, left
        i, o, odds, pairs = left
        ordered.append((i, body(odds, pairs)+[o]))
        j, p, odds, pairs = right
        assert p % 2 == o % 2
        if o % 2:
            pay("RU" if skew else "UR", 2)
        else:
            assert (p if skew else o) > 0
            pay("RR" if skew else "UU", 2)
            skew = not skew
        ordered.append((j, [p]+body(odds, pairs)))

    if five:
        i, pivot, odds, pairs = detached
        ordered.append((i, body(odds, pairs)+[pivot]))
        x, y, left = wings

        def reserve(j, wide):
            os = [v for v in tail[j] if v % 2]
            es = [v for v in tail[j] if v and v % 2 == 0]
            a = os.pop()
            p = es.pop() if es else 0
            middle = []
            if wide:
                middle = [os.pop(), os.pop()] if os else [0, es.pop()]
            pairs = _even_pairs(es)
            residual = len(tail[j])-2-len(os)-2*len(pairs)-len(middle)
            assert residual > 0 and residual % 2
            return a, p, middle, os, pairs, residual

        a0, p0, ds, ox, ex, rx = reserve(x, left)
        b0, q0, cs, oy, ey, ry = reserve(y, not left)
        if not p0 and (active or skew):
            return None
        assert q0 > 0
        pay("RR" if skew else "UU", 2)
        skew = not skew
        us, vs = body(ox, ex), body(oy, ey)
        if (cs+ds)[0]:
            pay("RURDRU" if skew else "URRULU", 5)
        else:
            pay("RURRDR" if skew else "URRURR", 5)

    def pay_evens(size):
        pay("UURR" * (size//4), 4*(size//4))
        rem = size % 4
        pay("URUDLU" if rem == 3 else "UU" if rem else "", rem)

    if bridge:
        odds = [v for v in tail[tip] if v % 2]
        evens = [v for v in tail[tip] if v and v % 2 == 0]
        zeros = tail[tip].count(0)
        hosts = []
        if detached:
            i, pivot, raw, pairs = detached
            ordered.append((i, body(raw, pairs)+[pivot]))
            if evens:
                hosts.append(evens.pop())
                pay("RR" if skew else "UU", 2)
                skew = not skew
            elif skew:
                hosts = _shifted_odd_hosts(odds)
                zeros -= hosts.count(0)
                m = len(odds)
                pay("RUU"+"RU"*((m-1)//2)+"R"*(1-m%2), 1+len(hosts))
                odds = []
                skew = False
            else:
                hosts.append(0)
                zeros -= 1
                pay("UU", 2)
                skew = True
        assert zeros >= 0
        if skew and evens:
            hosts.extend((0, evens.pop()))
            zeros -= 1
            pay("RR", 2)
            skew = False
        if skew:
            hosts.extend(body(odds[:len(odds)//2*2], []))
            if len(odds) % 2:
                hosts.extend((0, odds[-1]))
                zeros -= 1
                pay("R", 2)
        else:
            hosts.extend(odds+evens)
            pay("UR"*(len(odds)//2)+"U"*(len(odds) % 2), len(odds))
            pay_evens(len(evens))
        pos += zeros
        ordered.append((tip, hosts+[0]*zeros))
    elif tip >= 0:
        row = tail[tip]
        odds = [v for v in row if v % 2]
        evens = [v for v in row if v and v % 2 == 0]
        hosts = body(odds, []) + evens + [0]*row.count(0)
        size = len(evens)
        if skew and size:
            assert size >= 2
            pay("RR", 2)
            size -= 2
        pay_evens(size)
        pos += row.count(0)
        ordered.append((tip, hosts))

    rank = len(ordered)
    first = "".join(_step(s, k) for k, (_, s) in enumerate(ordered))
    slots = [v for _, s in ordered for v in s]
    if five:
        first += _step([p0]+us, rank)
        first += _turn("RL"*((len(vs)+2+len(cs))//2), rank+1)
        first += _turn("LR"*(len(ds)//2)+"L", rank)
        slots.extend([p0]+us+vs+[b0, q0]+cs+ds+[a0])
        residual = [len(tail[j])-len(s) for j, s in ordered]+[rx, ry]+shallow
        h = c+d+int(detached_late)
        excursion = _turn(_neg(_stair(h))+_stair(h)[::-1], rank+1)
        assert pos == len(slots)
        second = excursion+_turn(_stair(2+len(shallow)), rank)+"".join(positive)
        n = sum(1+len(row)+sum(row) for row in tail)
        return _realize(n, residual, slots, first, second, 4, rank)
    # Consecutive rows share a crossing parity. A final singleton is
    # handled directly by repeated forward/back steps on its own line.
    def cross(parity):
        nonlocal skew
        if parity:
            pay("RU" if skew else "UR", 2)
        else:
            pay("RR" if skew else "UU", 2)
            skew = not skew

    # Wrap the same folded walk in either order. Each positive even
    # pair toggles the state, so the exit is known before allocating roots.
    rem, close = [], []
    if late_tip:
        i, pivot, odds, pairs = late_tip
        spare = len(tail[i])-len(odds)-2*len(pairs)-2
        assert spare > 0 and spare % 2
        ending = skew != bool(len(pairs) % 2)
        if inner_turn:
            ending ^= bool((len(inner_turn[2])+1)//2 % 2)
        if folded:
            os, z, es = folded.pop(0)
            assert not es
            if ending:
                head = body(os[2:], []) + [os[0]]
                cross(1)
                other = [pivot]+body(odds, pairs)
                rem, close = [z, spare], [0, os[1]]
            else:
                head = body(odds, pairs)+[pivot]
                cross(1)
                other = [os[0]]+body(os[2:], [])
                rem, close = [spare, z], [os[1], 0]
            first += _step(head, rank) + _step(other, rank+1)
            slots.extend(head+other)
        else:
            head = body(odds, pairs)+[0 if ending else pivot]
            first += _step(head, rank)
            slots.extend(head)
            rem, close = [spare], [pivot if ending else 0]
        if inner_turn:
            folded.append(inner_turn)

    returning = []
    outward = []
    base = rank + len(rem)
    pairs_end = len(folded) - len(folded) % 2
    for k, (s, _, es) in enumerate(folded[:pairs_end]):
        if turn and len(es) >= 2:
            a, b = es[:2]
            es = es[2:]
        else:
            a, b = s[:2]
            s = s[2:]
        if k % 2:
            assert a % 2 == returning[-1] % 2
            cross(a % 2)
            hosts = [a] + body(s, _even_pairs(es))
        else:
            hosts = body(s, _even_pairs(es)) + [a]
        outward.append(_step(hosts, base+k))
        slots.extend(hosts)
        returning.append(b)
    if len(folded) % 2:
        s, _, es = folded[-1]
        hosts = body(s, _even_pairs(es))
        outward.append(_turn("RL"*(len(hosts)//2), base+pairs_end))
        slots.extend(hosts)
    first += "".join(outward) + _turn(_neg(_stair(pairs_end+len(rem))[::-1]), rank)
    slots.extend(reversed(returning))
    for host in returning[::-2]:
        cross(host % 2)
    if close:
        assert skew == ending
        slots.extend(close)
        pay("R" if skew else "U", 2)
    residual = [len(tail[i])-len(s) for i, s in ordered] + rem
    residual.extend(z for _, z, _ in folded)
    residual.extend(shallow)
    h = c+d
    excursion = _turn(_neg(_stair(h))+_stair(h)[::-1], rank+1)
    assert pos == len(slots)
    second = excursion + _turn(_stair(len(rem)+len(folded)+len(shallow)), rank) + "".join(positive)
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, rank)


def even_zero_edges(tail):
    """Realize four_even_zero. Each row is all odd or has even o and positive z."""
    return _even_zero_edges(tail, False)


def normal_shell_edges(tail):
    """Mixed initial rows each restore the normal phase before the outer return."""
    return _even_zero_edges(tail, True)


def open_shell_edges(tail):
    """One unpaired even pivot, one odd outer row and a pure odd inner walk."""
    return _even_zero_edges(tail, True, unpaired=True)


def _even_zero_edges(tail, mixed_front, *, unpaired=False):
    if len(tail) % 2 != 1:
        raise ValueError("expected an odd number of nonempty rows")
    _uniform(tail)
    front, outer, rich, weak, shallow = [], [], [], [], []
    if unpaired:
        pivot = wing = None
        candidates = []
        for j, row in enumerate(tail):
            o, z = sum(v % 2 for v in row), row.count(0)
            e = len(row)-o-z
            if o % 2:
                if z:
                    candidates.append((z > e or (e+z) % 4 != 0, e > 0, j))
            elif e:
                if pivot is not None or z > e:
                    return None
                pivot = j
        if pivot is None or not candidates:
            return None
        wing = max(candidates)[2]
    for j, row in enumerate(tail):
        odds = [v for v in row if v % 2]
        evens = [v for v in row if v > 0 and not v % 2]
        zeros = row.count(0)
        if unpaired and j == pivot:
            p = evens.pop()
            absorbed = [(v, 0) for v in evens[:zeros]] + _even_pairs(evens[zeros:])
            anchor = odds, absorbed, p
            continue
        if unpaired and j == wing:
            p = evens.pop() if evens else 0
            shell = [p]+odds, evens, zeros-int(p == 0)-len(evens) % 2
            continue
        if len(odds) % 2 and zeros <= len(evens) and (zeros+len(evens)) % 4 == 0 and (
                mixed_front or not (zeros or evens)):
            pairs = [(v, 0) for v in evens[:zeros]] + _even_pairs(evens[zeros:])
            front.append((odds, pairs))
            continue
        if not zeros or len(odds) % 2:
            return None
        if not odds and not evens:
            shallow.append(zeros)
            continue
        item = odds, evens, zeros-len(evens) % 2
        (outer if odds else rich if len(evens) >= 2 else weak).append(item)

    if not unpaired:
        if mixed_front and (not len(outer) % 2 or not (len(rich)+len(weak)) % 2):
            return None
        # An even number of all-even deep rows is already covered by JoinTest.
        if (len(rich)+len(weak)) % 2 == 0:
            return mixed_fold_edges(tail)
        shell = outer.pop() if len(outer) % 2 else None
    inner = outer + rich + weak
    assert len(inner) % 2 == 1 or unpaired
    residual = [0]*len(front)
    first, slots, positive = [], [], []
    pos, skew = 0, False

    def pay(word, width):
        nonlocal pos
        positive.append(_turn(word, pos))
        pos += width

    def pair(odd):
        nonlocal skew
        if odd:
            pay("RU" if skew else "UR", 2)
        else:
            pay("RR" if skew else "UU", 2)
            skew = not skew

    def body(os, pairs):
        hosts = list(os)
        pay(("RU" if skew else "UR")*(len(os)//2), len(os))
        for a, b in pairs:
            hosts.extend((b, a) if skew else (a, b))
            pair(False)
        return hosts

    for j, (os, pairs) in enumerate(front):
        pay("U", 1)
        row = [os[0]] + body(os[1:], pairs)
        assert not skew
        first.append(_step(row, j))
        slots.extend(row)
    rank = len(front)
    if unpaired:
        os, pairs, p = anchor
        row = body(os, pairs)+[p]
        first.append(_step(row, rank))
        slots.extend(row)
        residual.append(0)
        rank += 1
    if shell:
        os, es, z = shell
        if unpaired:
            if skew and not os[0]:
                return None
            pair(False)
        else:
            pay("U", 1)
        openers = [os[0]]+body(os[2:], _even_pairs(es))
        first.append(_step(openers, rank))
        slots.extend(openers)
        residual.append(z)
    base = len(residual)
    returning = []
    for j, (os, es, z) in enumerate(inner):
        residual.append(z)
        if j == len(inner)-1 and len(inner) % 2:
            hosts = body(os, _even_pairs(es))
            first.append(_turn("RL"*(len(hosts)//2), base+j))
            slots.extend(hosts)
            break
        odd = bool(os)
        if odd:
            a, b = os[:2]
            os = os[2:]
        elif len(es) >= 2:
            a, b = es[:2]
            es = es[2:]
        else:
            # The inside of this pair flips once. A single positive
            # host therefore suffices for its outward and return steps.
            a, b = (es[0], 0) if skew == bool(j % 2) else (0, es[0])
            es = []
        if j % 2:
            assert (a if skew else slots[-1]) > 0
            pair(odd)
            hosts = [a]+body(os, _even_pairs(es))
        else:
            hosts = body(os, _even_pairs(es))+[a]
        first.append(_step(hosts, base+j))
        slots.extend(hosts)
        returning.append(b)
    first.append(_turn(_neg(_stair(len(returning))[::-1]), base))
    returning.reverse()
    slots.extend(returning)
    for j in range(0, len(returning), 2):
        assert returning[j+int(skew)] > 0
        pair(returning[j] % 2)

    # In the displaced state the final odd line is one rank farther on.
    excursion = ""
    if shell:
        end = shell[0][1]
        if skew:
            first.append(_turn("LR", rank))
            slots.extend((0, end))
            pay("R", 2)
            residual[rank] -= 1
            if residual[rank]:
                excursion = _turn("LR", rank)
            rank += 1
        else:
            first.append(_turn("L", rank))
            slots.append(end)
            pay("U", 1)
    residual.extend(shallow)
    assert pos == len(slots)
    second = excursion + _turn(_stair(len(residual)-rank), rank) + "".join(positive)
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, "".join(first), second, 4, rank)


def double_gap_edges(tail):
    """Shift the odd-host staircase two columns using the last root's zeros."""
    if len(tail) != 3:
        return None
    _uniform(tail)
    base, wings = [], []
    for row in tail:
        odds = [v for v in row if v % 2]
        evens = [v for v in row if v and not v % 2]
        z = row.count(0)
        if z == 0 and len(evens) == 1 and not len(odds) % 2:
            base.append((evens[0], odds))
        elif len(odds) % 2 and len(evens) <= 1 and z+len(evens) >= 2:
            wings.append((odds, z+len(evens), evens))
        else:
            return None
    if len(base) != 1:
        return None
    (pivot, extra), = base
    # Only the first wing can use a positive charge at the skipped rank.
    wings.sort(key=lambda item: (not item[2], len(item[0]) == 1, item[1] > 2))
    (a, z, even), (b, w, other) = wings
    if other or (len(a) == 1 and len(b) != 1) or (z > 2 and w == 2):
        return None
    # At rank one each additional pair from the base returns by LR.
    first = "RUD" + "LR"*(len(extra)//2)
    middle = []
    if len(a) >= 3:
        middle = a[1:-1]+b[1:]+[a[-1]]
        first += _step(a[2:], 1)+"RL"*(len(b)//2)+"D"
    first += "UR"
    slots = [pivot, a[0], even[0] if even else 0] + extra + middle + [0, b[0]]
    residual = [0, z-2, w]
    second = ("LR" if z > 2 else "") + "RR" + "UR"*((len(extra)+len(a)+len(b))//2)
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, 3)


def split_tail_edges(tail):
    """Use two or three separated slots after a displaced positive even star."""
    if len(tail) % 2 != 1:
        raise ValueError("expected an odd number of nonempty rows")
    _uniform(tail)
    front, base, wings, shallow = [], [], [], []
    for row in tail:
        odds = [v for v in row if v % 2]
        evens = [v for v in row if v and not v % 2]
        z = row.count(0)
        if not odds and not evens:
            shallow.append(z)
        elif not z and not evens:
            front.append(odds)
        elif not z and len(evens) % 4 == 3:
            base.append(odds+evens)
        else:
            wings.append((odds, evens, z))
    if len(base) != 1 or len(wings) != 2:
        return None
    # Only the final pure-odd wing can give the last empty slot.
    wings.sort(key=lambda w: (not w[1] and w[2] > 0 and len(w[0]) % 2, len(w[0]) == 1))
    (a, es, z), (b, other, w) = wings
    k = 1+len(a) % 2
    if (not a or not len(b) % 2 or not w or other or len(es) > k or z+len(es) < k
            or (len(a) == 1 and len(b) != 1)):
        return None
    full = front+base
    m = len(full)
    rank = m+1
    first = "".join(_step(s, j) for j, s in enumerate(full))
    d = es + [0]*(k-len(es))
    if len(a) == 1:
        ending = a+d
        path = "RLR"
    else:
        head = a[:2]+d[:1]+a[2:len(a)-len(a) % 2]
        ending = head+b[1:]+(d[1:]+a[-1:] if k == 2 else [])
        path = _step(head, 0)+"UD"*(len(b)//2)+("LR" if k == 2 else "")
    first += _turn(path+"UD", m)
    slots = [v for s in full for v in s]+ending+[0, b[0]]
    leftover = z+len(es)-k
    residual = [0]*m + [leftover, w-1]+shallow
    second = _turn("LR", m) if leftover else ""
    second += _turn(_stair(1+len(shallow)), rank)
    start = sum(map(len, front))
    size = len(base[0])
    o = sum(v % 2 for v in base[0])
    n_odd = len(a)+len(b)
    second += _turn(_stair(start+o), 1)
    second += _turn("UURR"*((size-o)//4)+"UU", start+o)
    # The second even line is first reached at the endpoint. Visit it
    # explicitly so _realize can insert the other pairs on that line.
    endpoint = k == 2 and (d[0] if len(a) == 1 else d[1]) > 0
    second += _turn("RUU"+"RU"*((n_odd-1)//2)+"R"*(1-n_odd % 2)
                    + ("UD" if endpoint else ""), start+size-1)
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, rank)


def quad_cut_edges(tail, direct=4):
    """Use an explicit frame and inflate only the surplus pairs at each host."""
    if any(type(value) is not int or value < 0 for row in tail for value in row):
        raise ValueError('expected rows of natural numbers')
    if direct == 2 and len(tail) == 3:
        from .superdock62_return import _realize as open_cut
        shallow = [row for row in tail if len(row) % 2 and not any(row)]
        odd = [row for row in tail if len(row) == 2 and all(value % 2 for value in row)]
        even = [row for row in tail if len(row) == 2 and all(value and not value % 2 for value in row)]
        if shallow and odd and even:
            edges = ((0, 1), (0, 6), (0, 7), (7, 2), (1, 3), (7, 4), (1, 5))
            hosts = (2, 4, 3, 5, 7, 1, 6, 0)
            axes = tuple((0, label-2) if label <= 4 else (1, 7-label) for label in hosts)
            quotas = (*even[0], *odd[0], 0, 0, len(shallow[0]), 0)
            return open_cut((4, 2, axes, hosts, edges), quotas, 'UURDRUU', 2)
    return None


def four_leaf_edges(tail):
    """Try the unbounded rules first and then the separate three-row theorem."""
    graph = four_leaf_structural_edges(tail)
    if graph is None and len(tail) == 3:
        from .superdock62_three import three_edges
        return three_edges(tail)
    return graph


def four_leaf_structural_edges(tail):
    """No distinguished rows. Return None outside the sufficient seam conditions."""
    if len(tail) % 2 != 1:
        raise ValueError("expected an odd number of nonempty rows")
    from .superdock62_universal import mixed_return_edges, normal_layers
    mixed = mixed_return_edges(tail)
    if mixed is not None:
        return mixed
    mixed = normal_layers(tail)
    if mixed is not None:
        return mixed
    paired = even_pivot_edges(tail)
    if paired is not None:
        return paired
    folded = mixed_fold_edges(tail)
    if folded is not None:
        return folded
    turned = turn_edges(tail)
    if turned is not None:
        return turned
    terminal = terminal_edges(tail)
    if terminal is not None:
        return terminal
    bridged = bridge_edges(tail)
    if bridged is not None:
        return bridged
    local = even_zero_edges(tail)
    if local is not None:
        return local
    shifted = double_gap_edges(tail)
    if shifted is not None:
        return shifted
    rotated = rotation_edges(tail)
    if rotated is not None:
        return rotated
    opened = open_shell_edges(tail)
    if opened is not None:
        return opened
    shell = normal_shell_edges(tail)
    if shell is not None:
        return shell
    inner = one_return_edges(tail)
    if inner is not None:
        return inner
    five = five_bridge_edges(tail)
    if five is not None:
        return five
    split = split_tail_edges(tail)
    if split is not None:
        return split
    cross_zero = seam_parity_edges(tail)
    if cross_zero is not None:
        return cross_zero
    donated = donation_edges(tail)
    if donated is not None:
        return donated
    borrowed = zero_partner_edges(tail)
    if borrowed is not None:
        return borrowed
    try:
        (pre, left, i), (post, right, j), shallow = _partition(tail)
    except _OutsideBundles:
        return None
    prefix, pos = _chain(left, 0)
    if not right:
        blocks, end = divmod(i+j, 4)
        suffix, pos = _chain(["eeee"]*blocks, pos)
    elif i == 0:
        suffix, pos = _chain(right, pos)
        end = j
    elif i+j == 4:
        post = [(k, s[::-1]) for k, s in reversed(post)]
        group, pos = _chain(["eeee"], pos)
        suffix, pos = _chain(right, pos, True)
        suffix = group + suffix
        end = 0
    else:
        return None
    active = pre+post
    rank = len(active)
    first = "".join(_step(s, k) for k, (_, s) in enumerate(active))
    slots = [v for _, s in active for v in s]
    residual = [len(tail[k])-len(s) for k, s in active] + shallow
    out = _stair(len(post))
    excursion = _turn(_neg(out) + out[::-1], rank+1)
    second = (excursion + _turn(_stair(len(shallow)), rank)
              + prefix + suffix + _turn(_walk((2,)*end, False), pos))
    n = sum(1+len(row)+sum(row) for row in tail)
    return _realize(n, residual, slots, first, second, 4, rank)
