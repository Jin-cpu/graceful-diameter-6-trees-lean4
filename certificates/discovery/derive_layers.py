"""Offline derivation of the finite I and J certificates. No graph input.

Usage: python certificates/discovery/derive_layers.py NEW_DIRECTORY
This separate program enumerates short local visits, permutations of a bounded
prefix and legal insertion cuts. Neither constructor nor checker imports it.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as C, permutations, product
from pathlib import Path
import functools
import json
import sys
import zlib

# Enumerate local blocks. A word character '1' means O and '2' means E.
types = [(3, 0), (2, 1), (1, 2), (0, 3), (1, 4), (0, 5)]
@functools.cache
def sequences(n):
    pat = {}

    def go(x, p, c, h, b):
        if x == n:
            if p == n - 1 and all((j != 0 for j in c)):
                word = ''.join((str(2 - v % 2) for v in c))
                if word not in pat or len(pat[word]) > len(h):
                    pat[word] = h + [n]
            return
        if c[x] >= 2:
            return
        for y in range(max(p % 2, p - 4), min(n, p + 4) + 1, 2):
            if y < n and c[y] >= 2:
                continue
            cost = abs(p - y) // 2
            if not cost:
                if b:
                    continue
                cost = 2
            if c[x] + cost > 2:
                continue
            c[x] += cost
            go(y, x, c, h + [x], p == y)
            c[x] -= cost
    go(0, -1, [0] * n, [], False)
    return pat

def owners(a, b, c):
    return 'a' * a + 'cb' + 'c' * (c - 3) + 'bc' + 'b' * (b - 2)

@lru_cache(None)
def counts(p):
    names = sorted(set(p))
    d = {}
    for w, s in sequences(len(p)).items():
        e = tuple((sum((x == '2' and y == j for x, y in zip(w, p))) for j in 'abc'))
        d[e] = (w, s[:-1])
    return d

@lru_cache(None)
def base(o, e):
    v = (o % 2, e % 4)
    if sum(v) >= 3:
        return types.index(v)
    if o >= 2:
        return types.index((o % 2 + 2, e % 4))
    return types.index((o % 2, e % 4 + 4))

@lru_cache(None)
def sums(p):
    if not p:
        return {(0, 0, 0): ('', [])}
    out = {}
    for b in range(1, min(len(p), 8) + 1):
        for e, (s, r) in counts(p[:b]).items():
            for f, (w, h) in sums(p[b:]).items():
                key = tuple((i + j for i, j in zip(e, f)))
                if key not in out:
                    out[key] = (s + w, r + [j + b for j in h])
    return out

@lru_cache(None)
def test(x, y, z, fixed):
    a, b, c = [sum(t) for t in (x, y, z)]
    p = owners(a, b, c)
    for q in [0] if fixed else range(a + 2, a + c):
        f, g = (sums(p[:q]), sums(p[q:]))
        for t in range(2):
            for key, (w, s) in f.items():
                if t > z[1] or 1 - t > z[0]:
                    continue
                yy = (x[1] - key[0], y[1] - key[1], z[1] - t - key[2])
                if yy in g:
                    v, r = g[yy]
                    return (t, q, w + v, s + [q + i for i in r])

def groups(oc, ec):
    v = types[base(oc, ec)]
    opts = [v, (v[0] + 2, v[1]), (v[0], v[1] + 4), (v[0] + 2, v[1] + 4)]
    return [z for z in opts if z[0] <= oc and z[1] <= ec]

@lru_cache(None)
def rule(u, v, z, free):
    a, b = (types[u], types[v])
    for p in groups(*z):
        ans = test(a, b, p, not free and p == z)
        if ans:
            return (p, ans)

def which(o, e):
    v = types[base(o, e)]
    return ((v[0] + min(2, o - v[0]), v[1] + min(4, e - v[1])), o - v[0] > 2 or e - v[1] > 4)

ALL = sorted(set(which(o, e) for o in range(13) for e in range(17) if (o+e)%2 and o+e>=3))

@lru_cache(None)
def terms(n):
    pat = {}

    def go(x, p, c, h, b):
        if c[x] >= 2:
            return
        if all((v != 0 or i == x for i, v in enumerate(c))):
            word = ''.join((str(2 - v % 2) if i != x else '2' for i, v in enumerate(c)))
            for w in [word, word[:x] + '1' + word[x + 1:]] if not c[x] else [word]:
                if w not in pat or len(pat[w]) > len(h):
                    pat[w] = h + [x]
        for y in range(max(p % 2, p - 4), min(n, p + 5), 2):
            if c[y] >= 2:
                continue
            cost = abs(p - y) // 2
            if not cost:
                if b:
                    continue
                cost = 2
            if c[x] + cost > 2:
                continue
            c[x] += cost
            go(y, x, c, h + [x], p == y)
            c[x] -= cost
    go(0, -1, [0] * n, [], False)
    return pat

def tp(t):
    p, _ = t
    return types[base(*p)]

@lru_cache(None)
def allwords(n, terminal):
    if terminal:
        if n <= 10:
            return terms(n)
        return {'2' * n: list(range(n)) + list(range(n - 2, -1, -1))}
    return {w: s[:-1] for w, s in sequences(n).items()} if n <= 9 else {}

@lru_cache(None)
def allowed(p, term):
    out = {}
    for w, h in allwords(len(p), term).items():
        e = tuple((sum((x == '2' and y == ch for x, y in zip(w, p))) for ch in sorted(set(p))))
        if e not in out:
            out[e] = (w, tuple(h))
    return out

@lru_cache(maxsize=100000)
def doable(p, ev, bounds, term):
    if not p:
        return ()
    names = sorted(set(p))
    if any((a > p.count(b) or a < 0 for a, b in zip(ev, names))):
        return None
    left = p[0]
    for k in range(1, len(p) + 1):
        if k > 9 and (not term or k < len(p)):
            continue
        if bounds and k > bounds[0][1]:
            break
        rest = tuple(((max(a - k, 0), b - k) for a, b in bounds if a > k))
        first, nxt = (p[:k], p[k:])
        ss = sorted(set(first))
        ix = tuple((names.index(v) for v in ss))
        for t in [False, True] if term and k == len(p) else [False]:
            if t and bounds:
                continue
            for e, (w, h) in allowed(first, t).items():
                rem = list(ev)
                for i, x in zip(ix, e):
                    rem[i] -= x
                if any((x and y not in nxt for x, y in zip(rem, names))):
                    continue
                tail = doable(nxt, tuple((x for x, y in zip(rem, names) if y in nxt)), rest, term)
                if tail is not None:
                    return ((w, h),) + tail
    return None

@lru_cache(None)
def cover(ts, term, loose):
    x, y = ts[:2]
    for z in groups(*ts[2][0]):
        vs = [x, y, z] + [p[0] for p in ts[3:]]
        a, b, c = [sum(v) for v in vs[:3]]
        p = owners(a, b, c)
        marks = []
        if ts[2][1] or ts[2][0] != z:
            marks.append((a + 2, a + c - 1))
        if y != types[base(*y)] or loose:
            marks.append((a + c + 1, len(p)))
        for di, (vv, free) in enumerate(ts[3:]):
            if free:
                marks.append((len(p), len(p) + sum(vv)))
            p += chr(ord('d') + di) * sum(vv)
        for rm in (0, 1):
            if rm > z[1] or 1 - rm > z[0]:
                continue
            e = tuple((f[1] - rm * (i == 2) for i, f in enumerate(vs)))
            sol = doable(p, e, tuple(marks), term)
            if sol:
                return (rm, z, p, sol)

def work(s, term=False):
    for arr in dict.fromkeys(permutations(s)):
        for ts, loose in [((tp(arr[0]), tp(arr[1]), arr[2]) + tuple(((tp(x), True) for x in arr[3:])), True), ((tp(arr[0]), arr[1][0], arr[2]) + arr[3:], arr[1][1])]:
            z = cover(ts, term, loose)
            if z:
                return (arr, ts, loose, z)

# Select a closed prefix for I, using a terminal rule only at D=4.
def emit_odd():
    symbols = '0123456789abcdefghijklmnopqrstuvwxyz'

    def tag(v):
        return v[0][0] == 0 and v[0][1] % 4 == 1
    keys = sorted(ALL, key=lambda t: (tag(t), t))
    ids = range(len(keys))
    catalog = []
    lookup = {}

    def put(form):
        k = repr(form)
        if k not in lookup:
            catalog.append(form)
            lookup[k] = len(catalog)
        return lookup[k]

    def mark(mins, full, blocks):
        cuts = [0]
        for w, r in blocks:
            cuts.append(cuts[-1] + len(w))
        a, b, c = map(sum, mins[:3])
        stop = a + b + c - 1
        slots = [(0, 0), (a + c + 1, stop), (a + 2, a + c - 1), (stop, cuts[-1])]
        return [next((j for j, x in enumerate(cuts) if l <= x <= r)) if mi != mx or free else -1 for (l, r), mi, (mx, free) in zip(slots, mins, full)]

    @lru_cache(None)
    def small(v):
        s = [keys[i] for i in v]
        for perm in permutations(range(3)):
            a, b, c = (s[i] for i in perm)
            z = rule(base(*a[0]), base(*b[0]), *c)
            if z:
                w, (rm, q, p, r) = z
                mins = (tp(a), tp(b), w)
                if not q:
                    blocks = [(p, r)]
                else:
                    pos = r.index(q)
                    blocks = [(p[:q], r[:pos]), (p[q:], [u - q for u in r[pos:]])]
                return (perm, mins, rm, blocks, mark(mins, (a, b, c), blocks))

    @lru_cache(None)
    def four(v, term):
        s = tuple((keys[i] for i in v))
        z = work(s, term)
        if not z:
            return None
        arr, ts, loose, (rm, w, p, blocks) = z
        mins = ts[:2] + (w, ts[3][0])
        available = list(enumerate(s))
        sel = []
        for x in arr:
            j = next((r for r in available if r[1] == x))
            sel.append(j[0])
            available.remove(j)
        return (tuple(sel), mins, rm, blocks, mark(mins, arr, blocks))

    def choose(v):
        for k, f in [(3, small), (4, lambda x: four(x, False))]:
            for use in combinations(range(len(v)), k):
                z = f(tuple((v[i] for i in use)))
                if z:
                    return put((tuple((use[i] for i in z[0])),) + z[1:])
        return 0
    index = {}
    end = {}
    cur = list(C(ids, 4))

    def key(v):
        return ''.join((symbols[i] for i in v))
    for k in (4, 5, 6):
        todo = []
        for v in cur:
            z = choose(v)
            index[key(v)] = z
            if not z:
                todo.append(v)
                if k == 4:
                    f = four(v, True)
                    end[key(v)] = put(f) if f else 0
        if k < 6:
            cur = [v + (t,) for v in todo for t in range(v[-1], len(keys))]
    return dict(keys=keys, forms=catalog, index=index, last=end)

# Generate bounded packet rules for J. X and Y use the finer odd profiles.
ev = [(1,1),(1,5),(3,1),(2,2),(1,3),(2,4)]
od = [(2,1),(1,2),(2,3),(1,4)]
evens = [(2,0),(0,4),(1,1),(0,2),(1,3)]
odds = [(1,0),(0,1),(1,2),(0,3)]
plus = sorted({(x+i,y+j) for x,y in od for i in (0,2) for j in (0,4)})

def emit_mixed():
    def reduced(t, u):
        x, y = t
        x -= int(u == 0)
        y -= int(u == 1)
        return (x, y)
    table = defaultdict(dict)
    missing = defaultdict(list)

    def layout(tag, sz):
        names = 'abcdef'

        def plain(k):
            return [(i, n, True) for i, n in enumerate(k)]

        def quad(j):
            b, c, d, e = sz[j:]
            return [(j, 1, False), (j + 1, c, True), (j, b - 2, True), (j + 2, 1, False), (j, 1, False), (j + 3, e, True), (j + 2, d - 1, True)]

        def cross(j):
            a, b = sz[j:j + 2]
            return [(j, a - 1, True), (j + 1, 1, False), (j, 1, False), (j + 1, b - 1, True)]

        def tri(j):
            a, b, c = sz[j:j + 3]
            return cross(j)[:-1] + [(j + 2, c, True), (j + 1, b - 1, True)]
        if tag == 'q':
            v = quad(0)
        if tag == 't':
            v = tri(0)
        if tag == 'h':
            v = [(0, sz[0], True)] + quad(1)
        if tag == 's':
            v = plain(sz)
        if tag == 'p':
            v = cross(0)
        if tag == 'x':
            v = tri(0) + [(k, sz[k], True) for k in (3, 4)]
        if tag == 'y':
            v = cross(0) + tri(2)
        out = ''
        zones = {}
        for i, n, z in v:
            if z:
                zones[i] = (len(out), len(out) + n)
            out += names[i] * n
        return (out, zones)

    def put(key, t, variants, term=False, car=0, allow=False):
        for ix, rm, tag, w in variants:
            ts = [t[i] for i in ix]
            fixed = [x == (1, 1) for x in ts]
            if key in ['W', 'V']:
                fixed = [False] * len(ix)
            if key == 'X':
                fixed = [sum(x) == 2 or x in od for x in ts]
            if rm >= 0:
                if ts[0][rm] < 1:
                    continue
                ts[0] = reduced(ts[0], rm)
            p, z = layout(tag, tuple(map(sum, ts)))
            if w is None:
                w = (car + sum((x[1] for x in ts))) % 2
            counts = [a[1] for a in ts]
            if w:
                counts[ord(p[-1]) - 97] -= 1
                p = p[:-1]
            if not set(p) == set('abcdef'[:len(ix)]):
                continue
            zones = [(l + car, r + car, i) for i, (l, r) in z.items() if not fixed[i]]
            ans = doable('0' * car + p, ((car,) if car else ()) + tuple(counts), tuple(((l, r) for l, r, i in zones if l)), term)
            if not ans:
                continue
            marks = []
            pos = [0]
            for wrd, seq in ans:
                pos.append(pos[-1] + len(wrd))
            if term and list(ans[-1][1]) + [len(ans[-1][0])] != sequences(len(ans[-1][0])).get(ans[-1][0]):
                pos.pop()
            for l, r, i in zones:
                j = next((j for j, x in enumerate(pos) if l <= x <= r), None)
                if j == None:
                    break
                marks.append((i, j))
            else:
                name = ''.join((str(a) + str(b) for a, b in t))
                assert name not in table[key]
                table[key][name] = (ix, rm, tag, w, ans, marks)
                return
        missing[key].append(t)
        assert allow, (key, t)

    def perms(t, idx):
        seen = set()
        for p in permutations(idx):
            v = tuple((t[i] for i in p))
            if v not in seen:
                seen.add(v)
                yield p

    def run():
        for t in C(sorted(od), 2):
            put('S', t, ((p, -1, 's', None) for p in perms(t, [0, 1])))
            if sum((x[1] for x in t)) % 2 == 0:
                put('P', t, ((p, -1, 'p', 0) for p in perms(t, [0, 1])))
        for t in C(sorted(ev), 4):
            for k in [0, 1]:
                put('Q' + str(k), t, ((p, -1, 'q', None) for p in perms(t, range(4))), car=k)
        for n in [2, 4]:
            for x in od:
                for vs in C(sorted(ev), n):
                    t = (x,) + vs
                    put('T' if n == 2 else 'H', t, (((0,) + p, -1, 't' if n == 2 else 'h', None) for p in perms(t, range(1, n + 1))))
            for t in C(sorted(ev), n + 1):
                if n == 2 and t == ((1, 1),) * 3:
                    continue
                put('D' if n == 2 else 'F', t, ((p, i, 't' if n == 2 else 'h', 0) for p in perms(t, range(n + 1)) for i in (0, 1)))
        for x in ev:
            for y, z in C(sorted(od), 2):
                t = (x, y, z)
                put('L', t, ((p, j, 's', 0) for p in [(0,), (0, 1), (0, 2), (0, 1, 2), (0, 2, 1)] for j in [0, 1]))
        for xy in C(plus, 2):
            t = ((1, 1),) * 3 + xy
            put('X', t, ((p, j, tag, w) for w in ([1] if xy == ((4, 1),) * 2 else [0]) for a, b in [(3, 4), (4, 3)] for j in [0, 1] for p, tag in [((0, 1, 2, a, b), 'x'), ((0, a, b, 1, 2), 'y')]))
        put('Y', ((4, 1),) * 2, [((0, 1), -1, 's', 1)], car=1)
        for x in odds + [(2, 1), (2, 3)]:
            for vs in C(sorted(evens + [(4, 0), (2, 2), (3, 1)]), 4):
                t = (x,) + vs
                put('W', t, (((0,) + p, -1, 'h', 0) for p in perms(t, range(1, 5))), True, allow=True)
        for t in C(sorted(evens), 5):
            put('V', t, ((p, i, 'h', 0) for p in perms(t, range(5)) for i in (0, 1)), True, allow=True)
    run()
    return table


if __name__ == '__main__':
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=False)
    for name, factory in [('odd_arms', emit_odd), ('mixed_arms', emit_mixed)]:
        raw = json.dumps(factory(), separators=(',', ':'), sort_keys=name=='mixed_arms')
        path = dest / (name+'.json.z')
        path.write_bytes(zlib.compress(raw.encode('ascii'), 9))
        print(path, path.stat().st_size, flush=True)
