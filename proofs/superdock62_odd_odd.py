"""Four rows (one active star and one zero each), uniform positive parity.

The two walks are written starting at opposite corners. See superdock62_odd_odd.md.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from .superdock62_return import _walk as cut_walk, _realize as cut_realize
from .superdock62_seam import _turn, _stair, _neg, _realize, _walk


def _mirror(pair, n):
    # For odd n reflect both axes. For even n also interchange them.
    tr = str.maketrans("DLUR", "URDL" if n % 2 else "RULD")
    a, b = pair
    return b.translate(tr), a.translate(tr)


def _both(p, q):
    """p positive I rows, q positive J rows. A and B meet on the staircase."""
    flip = (p % 2 and not q % 2) or (not p % 2 and q == 2 and p > 2)
    if flip:
        p, q = q, p
    g, h = (p-1)//2, (q-1)//2
    if p % 2:
        a = "RU"*(g+h+2) + "RD" + "LD"*h + "L"
        b = "DL"*h + "DLD" + "DL"*g + "DLU" + "RU"*g + "R"
    elif q % 2:
        a = "RU"*(g+2) + "UR"*(h+1) + "D" + "DL"*h + "L"
        b = "LD"*h + "LDDL" + "DL"*(g+1) + "UUR" + "UR"*g
    else:
        a = ("RU"*(g+2) + "UR"*(h+1) + "R" + "DL"*(h+1) + "L"
             if h else "RURRURULLD")
        b = "DL"*h + "DLDDL" + "DL"*(g+1) + "UUR" + "UR"*g
    return _mirror((a, b), p+q+4) if flip else (a, b)


def _hits(word, point=(0, 0)):
    x, y = point
    for c in word:
        yield 2*y if c in "RL" else 2*x-1
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")


def _expand(word, counts):
    extra = [max(0, (k-1)//2) for k in counts]
    out = []
    for i, c in zip(_hits(word), word):
        out.append(("RL" if c in "RL" else "UD") * extra[i] + c)
        extra[i] = 0
    assert not any(extra)
    return "".join(out)


def _tail(m, even):
    if even:
        return "UURR"*(m//4) + _walk((2,)*(m % 4), False)
    return _turn(_stair(m), 1)


def _direct(rows, owners, even):
    values = [iter(s) for s, _ in rows]
    live = sum(len(s) for s, _ in rows)
    slots = [next(values[i]) for i in owners[:live]]
    assert all(next(it, None) is None for it in values)
    assert Counter(owners[live:]) == Counter({i: z for i, (_, z) in enumerate(rows) if z})
    prefix = _tail(len(slots), even)
    size = sum(1+len(s)+z+sum(s) for s, z in rows)
    return _realize(size, [0]*len(rows), slots, "", prefix, 0, len(rows),
                    owners=owners)


def _sweep(rows, offset, zeros=False):
    return [i for i, (s, z) in enumerate(rows, offset) for _ in range(z if zeros else len(s))]


def _anchor(core, before, inner, folded, after, even):
    # Close the active phase over four unit rows with a seven-position permutation.
    if not folded:
        group = inner or before
        pick = next((i for i, (s, _) in enumerate(group) if len(s) >= 3), None)
        if pick is not None:
            group.append(group.pop(pick))
            front = before+inner
            k = len(front)-1
            live = _sweep(front[:-1], 0) + [k]*(len(front[-1][0])-3)
            live += [k+i for i in (0, 1, 4, 2, 0, 0, 3)]
            dead = list(range(k, len(before)-1, -1))
            for i, (_, z) in enumerate(inner, len(before)):
                dead += [i]*(z-1)
            dead += _sweep(core+after, k+1, True)
            return _direct(front+core+after, live+dead, even)
    if not inner:
        group = folded or after
        pick = next((i for i, (_, z) in enumerate(group) if z >= 3), None)
        if pick is not None:
            group.insert(0, group.pop(pick))
            back = folded+after
            k = len(before)
            live = _sweep(before+core, 0)
            for i, (s, _) in enumerate(folded, k+4):
                live += [i]*(len(s)-1)
            live += list(reversed(range(k+4, k+4+len(folded))))
            dead = [k+i for i in (1, 4, 4, 2, 0, 3, 4)]
            dead += [k+4]*(back[0][1]-3) + _sweep(back[1:], k+5, True)
            return _direct(before+core+back, live+dead, even)
    return None


def _extra_pair(core, before, group, after, flip, even):
    """Use three of at least four terminal positions after returning over the group."""
    zeros = (lambda row: len(row[0])) if flip else (lambda row: row[1])
    pick = next((i for i, row in enumerate(group) if zeros(row) >= 4), None)
    if pick is None:
        return None
    group.insert(0, group.pop(pick))
    rows = core+group
    n = len(rows)
    owners = list(range(n))+list(range(n-1, 3, -1))
    owners += [1, 4, 4, 2, 0, 3, 4]+[4]*(zeros(group[0])-4)
    for i, row in enumerate(group[1:], 5):
        owners += [i]*(zeros(row)-1)
    if flip:
        rows.reverse()
        owners = [n-1-i for i in reversed(owners)]
    r = len(before)
    bill = _sweep(before, 0)+[r+i for i in owners]+_sweep(after, r+n, True)
    return _direct(before+rows+after, bill, even)


def _strip(core, before, group, after, flip, even):
    """k >= 4. One slot of each I row, or the reflected J case."""
    k = len(group)
    n = k+4
    g = (k-4)//2
    word = "DLD"+"DL"*g+"ULU"+"RU"*g+"RRURU"
    word = _turn(word, k)
    start = (k//2+1, (k+1)//2)
    hits = list(_hits(word, start))
    mid = 3+2*g
    if k % 2:
        assert word[mid:mid+2] == "RD" and hits[mid:mid+2] == [4, 3]
        # At (1,2) substitute three low deposits and one high deposit.
        hits[mid:mid+2] = [1, 4, 0, 2]
    counts = Counter(hits)
    counts[k-4] += 1
    short = list(core)
    long = list(reversed(group)) if flip else list(group)
    rows = [short.pop() if counts[i] == 1 else long.pop() for i in range(n)]
    assert not short and not long
    assert all((len(s) if flip else z) == counts[i] for i, (s, z) in enumerate(rows))
    owners = list(range(k)) + [k+2, k+3, k+1, k, k-4]
    # Sort the rest by vertex-label rank, even for a backwards step.
    lo, hi = [], []
    directions = word[:mid]+"RRRU"+word[mid+2:] if k % 2 else word
    for i, c in zip(hits, directions):
        (lo if c in "RD" else hi).append(i)
    first, other = (lo, hi) if k % 2 else (hi, lo)
    assert len(first) == len(other)+1
    owners += [r for pair in zip(first, other) for r in pair]+first[-1:]
    if flip:
        rows.reverse()
        owners = [n-1-i for i in reversed(owners)]
    r = len(before)
    bill = _sweep(before, 0)+[r+i for i in owners]+_sweep(after, r+n, True)
    return _direct(before+rows+after, bill, even)


def _unit_outer(core, before, after, even):
    """Use a short exchange on one row of each side, or four on the same side."""
    if before and after:
        rows = [core[0], before[-1], *core[1:3], after[0], core[3]]
        # Rotate three owners and exchange the two transitions across the gap.
        owners = [0, 1, 2, 5, 3, 2, 0, 3, 4, 5]
        before, after = before[:-1], after[1:]
    elif max(len(before), len(after)) >= 4:
        flip = bool(after)
        chosen = after[:4] if flip else before[-4:]
        rows = [core[0], *chosen, *core[1:]]
        owners = list(range(4))+[6, 7, 5, 4, 0]+list(range(5, 8))
        if flip:
            rows.reverse()
            owners = [7-i for i in reversed(owners)]
            after = after[4:]
        else:
            before = before[:-4]
    else:
        return _finish(core, before or after, [], bool(after), even)
    r = len(before)
    bill = _sweep(before, 0)+[r+i for i in owners]+_sweep(after, r+len(rows), True)
    return _direct(before+rows+after, bill, even)


def _assignment(live, dead, small):
    """Finite recurrence. Bits stand for occupied vertex and weight positions."""
    cut = sum(live)
    size = cut+sum(dead)
    jobs = []
    for r, (a, z) in enumerate(zip(live, dead)):
        h = (r+1)//2
        for count, indices in ((a, range(cut)), (z, range(cut, size))):
            options = []
            for j in indices:
                high = (j-r) % 2 == 0
                w = small+j//2+h if high else j//2-h
                if (small <= w < size if high else 0 <= w < small):
                    options.append((1 << j | 1 << (size+w), j))
            jobs.extend([(r, options)]*count)
    frontier = {0: 0}
    for r, options in sorted(jobs, key=lambda job: len(job[1])):
        step = {}
        for mask, word in frontier.items():
            for bits, j in options:
                if not (mask & bits):
                    step[mask | bits] = word | (r << (4*j))
        frontier = step
        if not frontier:
            return None
    word = next(iter(frontier.values()))
    return tuple((word >> (4*j)) & 15 for j in range(size))


def _cut(word, live, small, shallow):
    """Cut each vertex side and both weight sides at compatible thresholds."""
    size = len(word)

    def cost(j, r):
        h = (r+1)//2
        return (True, j//2+h) if (j-r) % 2 == 0 else (False, j//2-h)

    costs = [cost(j, r) for j, r in enumerate(word)]
    for i in range((live+1)//2, (size+1)//2+1):
        for j in range(live//2, size//2+1):
            w = dict((cost(2*i, shallow), cost(2*j+1, shallow)))
            if not (0 <= w[False] <= small and 0 <= w[True] <= size-small):
                continue
            if all((k//2 >= (j if k % 2 else i)) == (v >= w[s])
                   for k, (s, v) in enumerate(costs)):
                return i, j
    return None


@lru_cache(None)
def _end_plan(k):
    """One shallow row, k inner rows and four unit rows, 1 <= k <= 3."""
    n = 5+k
    for inner in combinations(range(n), k):
        for shallow in range(n):
            if shallow in inner:
                continue
            live = [int(r != shallow) for r in range(n)]
            dead = [1+int(r in inner) for r in range(n)]
            word = _assignment(live, dead, k+2)
            if word is not None:
                cuts = _cut(word, n-1, k+2, shallow)
                if cuts is not None:
                    return inner, shallow, word, cuts
    raise AssertionError("missing small connector")


def _small(core, before, group, after, flip, even):
    """Normalize to one to three I rows. Reflection exchanges the two phases."""
    near, far = (after, before) if flip else (before, after)
    active = (lambda row: row[1]) if flip else (lambda row: len(row[0]))
    zeros = (lambda row: len(row[0])) if flip else (lambda row: row[1])
    k = len(group)
    big = next((t for t, row in enumerate(near) if active(row) >= 3), None)
    if big is not None:
        row = near.pop(big)
        block = [row]+group+core
        word = _assignment([3]+[1]*(k+4), [0]*(k+5), 3)
        assert word is not None
        owners = [0]*(active(row)-3)+list(word)
        owners += list(range(k, 0, -1))
        for j, g in enumerate(group, 1):
            owners += [j]*(zeros(g)-1)
        owners += list(range(k+1, k+5))
    elif len(near)+k >= 4:
        block = [core[0]]+near[k-4:]+group+core[1:]
        near = near[:k-4]
        owners = list(range(4))+[6, 7, 5, 4, 0]
        owners += list(range(4, 4-k, -1))
        for j, g in enumerate(group, 5-k):
            owners += [j]*(zeros(g)-1)
        owners += [5, 6, 7]
    elif far:
        inner, shallow, word, cuts = _end_plan(k)
        roots = iter(core)
        mixed = iter(group)
        block = [far[0] if i == shallow else next(mixed) if i in inner else next(roots)
                 for i in range(k+5)]
        far = far[1:]
        lo, hi = list(word[::2]), list(word[1::2])
        i, j = cuts
        pairs = zeros(block[shallow])//2
        lo[i:i] = hi[j:j] = [shallow]*pairs
        owners = [(lo if j % 2 == 0 else hi)[j//2] for j in range(len(lo)+len(hi))]
    else:
        return _finish(core, near, group, flip, even)
    if flip:
        block.reverse()
        owners = [len(block)-1-i for i in reversed(owners)]
        near, far = far, near
    r = len(near)
    bill = _sweep(near, 0)+[r+i for i in owners]+_sweep(far, r+len(block), True)
    return _direct(near+block+far, bill, even)


def _skeleton(m, roots, t, k, twins):
    """Match active slots and edge differences without fixing the rows in advance."""
    slots = set(range(1, m)) - set(roots)
    jobs = []
    for v in sorted(slots):
        options = []
        for r in roots:
            w = abs(v-r)
            if w in slots and (w <= k) == ((v <= t) == (r <= t)):
                options.append((r, w))
        if not options:
            return None
        jobs.append((v, options))
    # The masks record used differences, roots with one slot and roots with two.
    frontier = {(0, 0, 0): ()}
    for v, options in sorted(jobs, key=lambda job: len(job[1])):
        step = {}
        for (mask, one, two), path in frontier.items():
            for r, w in options:
                if mask >> w & 1 or two >> r & 1:
                    continue
                pair = two | (one & (1 << r))
                if pair.bit_count() <= twins:
                    key = (mask | (1 << w), one ^ (1 << r), pair)
                    step[key] = path+((r, v),)
        frontier = step
        if not frontier:
            return None
    return next((p for (_, _, two), p in frontier.items() if two.bit_count() == twins), None)


@lru_cache(None)
def _kernel(flip, h, mixed, bit):
    """The two orientations, h = 1 or 3 and 0 <= mixed <= h give 24 cases."""
    d = h+4
    m = d+(4+2*mixed if flip else d)
    t = m//2
    for k in ([t] if flip else [t-1, t-2]):
        axes = tuple((0, u-t+k) if u <= t else (1, t+k+1-u) for u in range(1, m+1))
        for rr in combinations(range(1, m), d-1):
            roots = rr+(m,)
            if sum(r <= t for r in roots) > k:
                continue
            edges = _skeleton(m, roots, t, k, mixed if flip else 0)
            if edges is None:
                continue
            for ordinary in ([()] if flip else combinations(roots, h)):
                for inner in ([()] if flip else combinations(ordinary, mixed)):
                    bill = tuple((2 if u in inner else 0) if u in ordinary else
                                 1 if u in roots else bit for u in range(1, m+1))
                    word = cut_walk(axes, bill)
                    if word is not None:
                        base = tuple((0, r) for r in roots)+edges
                        return (t, k, axes, tuple(range(1, m+1)), base), bill, word
    raise AssertionError("missing terminal cut")


def _finish(core, near, group, flip, even):
    h = len(near)+len(group)
    assert h in (1, 3)
    frame, bill, path = _kernel(flip, h, len(group), 2 if even else 1)
    pools = {}
    for stars, z in core+near+group:
        pools.setdefault((len(stars), z), []).append(stars)
    children = {}
    for root, v in frame[4]:
        if root == 0:
            children[v] = []
        else:
            children[root].append(v)
    quotas = list(bill)
    for r, vs in children.items():
        stars = pools[len(vs), bill[r-1]].pop()
        for v, count in zip(vs, stars):
            quotas[v-1] = count
    assert not any(pools.values())
    return cut_realize(frame, quotas, path, 0)


def minimal_edges(core, ordinary, even):
    """Input is prevalidated by uniform_edges. Count only I and J in the block."""
    groups = {(1, 1): list(core), (1, 2): [], (2, 1): []}
    before, after = [], []
    for row in ordinary:
        stars = [v for v in row if v]
        zero = len(row)-len(stars)
        if not stars:
            after.append((stars, zero))
        elif not zero:
            before.append((stars, zero))
        else:
            key = (1, 2) if len(stars) % 2 else (2, 1)
            groups[key].append((stars, zero))
    p, q = len(groups[1, 2]), len(groups[2, 1])
    n = p+q+4
    if not (p and q):
        inner, folded = groups[1, 2], groups[2, 1]
        ready = _anchor(core, before, inner, folded, after, even)
        if ready is not None:
            return ready
        if p+q == 0:
            return _unit_outer(core, before, after, even)
        ready = _extra_pair(core, before, inner or folded, after, bool(q), even)
        if ready is not None:
            return ready
        if p+q >= 4:
            return _strip(core, before, inner or folded, after, bool(q), even)
        return _small(core, before, inner or folded, after, bool(q), even)
    a, b = _both(p, q)
    left = Counter(_hits(a))
    right = Counter(_hits(b, ((n+1)//2, n//2)))
    block = [groups[left[i], right[i]].pop() for i in range(n)]
    assert not any(groups.values())
    rows = before+block+after
    offset = len(before)
    first = _expand(_stair(offset)+_turn(a, offset), [len(s) for s, _ in rows])
    second = _turn(_neg(b[::-1]), offset)+_turn(_stair(len(after)), offset+n)
    values = [iter(s) for s, _ in rows]
    x = y = 0
    slots = [0]*len(first)
    for j, (i, c) in enumerate(zip(_hits(first), first)):
        slot = j+x-y if c in "RD" else j-x+y+1
        slots[slot] = next(values[i])
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")
    assert all(next(it, None) is None for it in values)
    assert x-y in (0, 1) and all(slots)
    prefix = _tail(len(slots), even)
    size = sum(1+len(s)+z+sum(s) for s, z in rows)
    return _realize(size, [z for _, z in rows], slots, first, second+prefix, 0, (x, y))
