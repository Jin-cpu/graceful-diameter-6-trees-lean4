"""Constructive subfamilies of Superdock 6.2. See superdock62_return.md.

The small-core method works on parity types and abstract cut skeletons.
The six-row method uses a symbolic sequence of interval transfers.
All outputs are labeled edges at center 0. Neither method uses stored witnesses.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, groupby, permutations, product


def _rep(n):
    return 0 if n == 0 else 2 - n % 2


@lru_cache(maxsize=128)
def _frames(shape):
    """Zero-centered height-two cut skeletons for decreasing slot counts."""
    m = len(shape) + sum(shape)
    items = []
    for rs in combinations(range(1, m), len(shape) - 1):
        # The unique edge of weight m joins the center to m.
        roots = rs + (m,)
        slots = [w for w in range(1, m) if w not in roots]
        active_sets = combinations(roots, len(shape) - shape.count(0))
        options = ([[r for r in active if abs(w - r) in slots] for w in slots]
                   for active in active_sets)
        for parents in (p for opts in options for p in product(*opts)):
            if len({abs(w - r) for w, r in zip(slots, parents)}) < len(slots):
                continue
            groups = tuple(sorted(
                ((r, tuple(w for w, p in zip(slots, parents) if p == r)) for r in roots),
                key=lambda a: (-len(a[1]), -a[0])))
            if tuple(len(z) for _, z in groups) != shape:
                continue
            edges = tuple((0, r) for r in roots) + tuple(zip(parents, slots))
            hosts = sum((ws for _, ws in groups), ()) + tuple(r for r, _ in groups) + (0,)
            for t in range(m + 1):
                k = sum((u <= t) == (v <= t) for u, v in edges)
                if all((abs(u - v) <= k) == ((u <= t) == (v <= t)) for u, v in edges):
                    axes = tuple((0, u - t + k) if u <= t else (1, t + k + 1 - u)
                                 for u in hosts)
                    items.append((t, k, axes, hosts, edges))
    return tuple(sorted(items, key=lambda f: (
        max(f[0] - f[1], m - f[0] - f[1], f[1]), abs(2 * f[0] - m), f[1])))


def _orders(rows):
    """Expand the finite branch and sibling symmetries on reduced quotas."""
    groups = [sorted(set(permutations(g))) for _, g in groupby(rows, lambda z: len(z[0]))]
    for part in product(*groups):
        ordered = sum(part, ())
        for slots in product(*(sorted(set(permutations(a))) for a, _ in ordered)):
            yield sum(slots, ()) + tuple(p for _, p in ordered)


def _signature(a, p):
    return tuple(sorted(map(_rep, a))), _rep(p)


def _inflate(rows, q):
    """Put actual values back on the same slots as their parity representatives."""
    original = defaultdict(list)
    for a, p in rows:
        original[_signature(a, p)].append((a, p))
    offset = 0
    plants, extra = [], []
    for (row, _), z in zip(rows, q[-len(rows)-1:-1]):
        ordered = q[offset:offset + len(row)]
        a, p = original[tuple(sorted(ordered)), z].pop()
        buckets = defaultdict(list)
        for v in a:
            buckets[_rep(v)].append(v)
        plants.extend(buckets[b].pop() for b in ordered)
        extra.append(p)
        offset += len(row)
    return tuple(plants + extra) + (q[-1],)


def _walk(axes, q):
    """A forward recurrence on representatives. One prefix per equal state."""
    if not any(q):
        return ""
    if not any(z and c == 0 for (_, c), z in zip(axes, q)):
        return None
    vertical = sum(z for (a, _), z in zip(axes, q) if a == 0)
    horizontal = sum(q) - vertical
    if (sum(c * z for (_, c), z in zip(axes, q)) - vertical * horizontal) % 2:
        return None
    dp = {(0, 0, q): ""}
    for _ in range(sum(q)):
        nxt = {}
        for (x, y, rem), path in dp.items():
            for host, moves in (
                ((0, x), (("U", x, y + 1), ("D", x, y - 1))),
                ((1, y), (("R", x + 1, y), ("L", x - 1, y))),
            ):
                if host not in axes:
                    continue
                i = axes.index(host)
                if rem[i]:
                    rest = rem[:i] + (rem[i] - 1,) + rem[i+1:]
                    for ch, nx, ny in moves:
                        nxt.setdefault((nx, ny, rest), path + ch)
        if not nxt:
            return None
        dp = nxt
    return next(iter(dp.values()))


def _realize(frame, quotas, path, left):
    t, k, axes, hosts, edges = frame
    total = sum(quotas)
    extra = {(a, c): (z - _rep(z)) // 2 for (a, c), z in zip(axes, quotas) if z > 2}
    out = [(u + total if u > t else u, v + total if v > t else v) for u, v in edges]
    labels = deque(range(t + 1, t + 1 + total))
    weights = deque(range(k + 1, k + 1 + total))
    deltas = {"U": (0, 1), "D": (0, -1), "R": (1, 0), "L": (-1, 0)}
    x = y = 0
    for step in path:
        if step in "UD":
            h, run = x + t - k, "UD" * extra.pop((0, x), 0) + step
        else:
            h, run = t + k + 1 - y + total, "RL" * extra.pop((1, y), 0) + step
        for ch in run:
            v = labels.popleft() if ch in "DR" else labels.pop()
            w = weights.popleft() if ch in "DL" else weights.pop()
            if abs(h - v) != w:
                raise ArithmeticError("cut endpoints disagree")
            out.append((h, v))
            dx, dy = deltas[ch]
            x, y = x + dx, y + dy
    if labels or weights or extra:
        raise ArithmeticError("unspent demand")
    top = len(out)
    out.extend((0, top + i) for i in range(1, left + 1))
    return out


def _insert(rows, r, fixed):
    """Reserve fixed direct leaves inside the skeleton and spend up to two more."""
    data = tuple(sorted(rows + (((), 0),) * fixed, key=lambda z: -len(z[0])))
    shape = tuple(len(a) for a, _ in data)
    frames = _frames(shape)
    if not frames:
        return None
    orders = tuple(_orders(tuple(_signature(a, p) for a, p in data)))
    for frame in frames:
        for z in orders:
            for u in range(min(r - fixed, 2), -1, -1):
                q = z + (u,)
                path = _walk(frame[2], q)
                if path is not None:
                    return _realize(frame, _inflate(data, q), path, r - fixed - u)
    return None


def _promote(rows, j):
    a, p = rows[j]
    return rows[:j] + (((0,) + a, p - 1),) + rows[j+1:]


def _regular(rows, r):
    for cost in range(3):
        if cost <= r:
            out = _insert(rows, r, cost)
            if out is not None:
                return out
        if 1 <= cost <= r + 1:
            for j, (_, p) in enumerate(rows):
                if p and p % 2 == 0:
                    out = _insert(_promote(rows, j), r, cost - 1)
                    if out is not None:
                        return out
    return None


def _split_odd(rows, r):
    # An odd p becomes 0 or a positive even number after fixing one leaf.
    # The covering audit separates p=1 and p>=3 before using this operation.
    for h in range(min(3, r) + 1):
        if h == 3:
            out = _insert(rows, r, h)
            if out is not None:
                return out
        for j, (_, p) in enumerate(rows):
            if p % 2:
                out = _insert(_promote(rows, j), r, h)
                if out is not None:
                    return out
    return None


def two_deep_edges(branches):
    """Three direct leaves, one positive even star and 2s positive odd stars."""
    bs = tuple(tuple(b) for b in branches)
    if any(type(v) is not int or v < 0 for b in bs for v in b):
        raise ValueError("expected nonnegative integer child counts")
    rows = sorted((b for b in bs if b), key=len)
    if len(bs) != 5 or len(rows) != 2 or len(rows[0]) != 1:
        return None
    (even,), odds = rows
    if not even or even % 2 or len(odds) % 2 or not all(v % 2 for v in odds):
        return None
    s = len(odds)//2
    m = 2*s+6
    edges = ([(0, u) for u in (1, m-3, m-1, m)] + [(m, 2), (2, m-2)]
             + [(1, w) for w in range(3, m-3)])
    hosts = tuple(range(2, m-3))
    axes = tuple((0, v-1) if v <= s+1 else (1, 2*s+2-v) for v in hosts)
    frame = s+1, s, axes, hosts, edges
    return _realize(frame, (even-1, *odds), "RU"*s+"R", 1)


def small_core_edges(branches):
    """Superdock 6.2 with at most eleven non-leaves besides the center.

    Each branch lists the numbers of children of its level-two vertices.
    The empty tuple denotes a direct leaf. Return None outside this theorem.
    """
    bs = tuple(tuple(b) for b in branches)
    if any(type(x) is not int or x < 0 for b in bs for x in b):
        raise ValueError("expected nonnegative integer child counts")
    if (len(bs) % 2 == 0 or sum(len(b) % 2 == 0 for b in bs) != 4
            or sum(any(b) for b in bs) < 2):
        return None
    rows = tuple((tuple(x for x in b if x), b.count(0)) for b in bs if b)
    size = len(rows) + sum(len(a) for a, _ in rows)
    if size > 11:
        return None
    if len(rows) == 2:
        paired = two_deep_edges(bs)
        if paired is not None:
            return paired
    r = len(bs) - len(rows)
    return _regular(rows, r) or _split_odd(rows, r)


def _extension(tail):
    """Reorder the deep rows by Lemma 2.1, followed by shallow rows."""
    from .superdock62 import (closed_form_att_walk, closed_form_nice_walk,
                              reduce_odd_branches_lemma21)
    if len(tail) % 2:
        raise ValueError("expected an even number of extra branches")
    deep, shallow = [], []
    for i, row in enumerate(tail):
        if any(type(x) is not int or x < 0 for x in row) or len(row) % 2 != 1:
            raise ValueError("expected odd rows of nonnegative integers")
        active = [s for s in row if s]
        if not active:
            shallow.append((i, [0]))
        elif len(active) % 2:
            deep.append((i, active))
        else:
            raise ValueError("expected an odd number of active stars")
    ordered, factors, e = reduce_odd_branches_lemma21(deep)
    visits, offset = [], 0
    for atom in factors:
        visits.extend(offset + i - 1 for i in closed_form_nice_walk(atom))
        offset += len(atom)
    if e:
        visits.extend(offset + i - 1 for i in closed_form_att_walk("e" * e))
    return ordered + shallow, visits


def _bridge(g, short, L, H):
    """Host sequence. Each pair of inserted turns accounts for one extra crossing."""
    b = g % 2 if short else g
    w = g - b
    if w and w < 4:
        raise ValueError("the bounded-anchor route requires at least four pairs")
    path = [L(g)]
    for y in range(w - 3, 0, -2):
        path.extend((H(y), L(b if y == 1 else y + b + 1)))
    path.extend((H(-3), L(-1), H(-1), L(-2), H(0), L(-3), H(0), L(-2)))
    for x in range(0, w, 2):
        path.extend((H(g if x == w - 2 else x + 2 - b), L(x)))
    path.extend((H(g+2), L(g), H(g+1), L(g+1), H(g+2), L(g+2)))
    for y in range(w - 1, 0, -2):
        path.extend((H(y), L(y + b)))
    path.append(H(-1))
    for y in range(3, w, 2):
        path.extend((L(y - 1 + b), H(y)))
    path.extend((L(g+3), H(g+3), L(g+4), H(g+4), L(g+5), H(g+5), L(g+6)))
    return path


def _add_stops(path, previous, extra_roots):
    """On a monotone segment one can pause at a crossed line for an even return."""
    missing = set(extra_roots).difference(path)
    out = []
    for u, v in zip(path, path[1:]):
        out.append(u)
        if missing:
            for h in range(previous, v, 1 if previous < v else -1):
                if h in missing:
                    out.extend((h, u))
                    missing.remove(h)
        previous = u
    if missing:
        raise ArithmeticError("missed a new root")
    return out + [path[-1]]


def mixed_edges(A, F, B, C, D, E, r=3, *, tail=(), short=False):
    """Mixed branches with any number of extra pairs. See superdock62_return.md.

    Give positive entries of the first six rows in proof order, then the zeros.
    short selects the bounded-anchor variant for g >= 4 pairs.
    """
    tail = tuple(tuple(row) for row in tail)
    ordered, visits = _extension(tail)
    g = len(tail) // 2
    b = g % 2 if short else g
    if isinstance(r, bool) or not isinstance(r, int) or r < 1:
        raise ValueError("r must be an integer >= 1")
    specs = (
        ("A", A, (4+b, 3+b, 3+b, 4+b), 1+b, False), ("F", F, (1, 1), 2, False),
        ("B", B, (1, 1), 3+b, False), ("C", C, (1, 1), 3, False),
        ("D", D, (1,), 2, False), ("E", E, (2 if visits else 1,), 2, not visits),
    )
    for name, row, mins, zmin, free in specs:
        p = len(mins)
        if not isinstance(row, (list, tuple)) or any(isinstance(x, bool) or not isinstance(x, int) for x in row):
            raise ValueError(f"row {name} must be a list/tuple of ints")
        if len(row) < p + zmin or (len(row) - p - zmin) % 2 or any(x != 0 for x in row[p:]):
            raise ValueError(f"row {name} has invalid trailing zeros")
        for i, m in enumerate(mins):
            if row[i] < m or (not (free and i == p - 1) and (row[i] - m) % 2):
                raise ValueError(f"row {name}[{i}]={row[i]} invalid (min {m})")
    n = 7 + 2*g + sum(len(row) + sum(row) for row in (A, F, B, C, D, E) + tail)
    total = n + r - 1
    edges, deg = [], [0] * (total + 1)

    def add_edge(u, x):
        if not (0 <= u <= total and 1 <= x <= total) or deg[x] or (u and not deg[u]):
            raise ValueError(f"invalid edge ({u}, {x})")
        edges.append((u, x))
        deg[u] += 1
        deg[x] += 1

    def transfer(u, v, k, lo, hi):
        delta = u + v - lo - hi
        if k < 0 or (k + delta) & 1 or abs(delta) > k:
            raise ValueError(f"invalid transfer {u}->{v}:{k} on [{lo},{hi}]")
        nlo, nhi = lo + (k + delta) // 2, hi - (k - delta) // 2
        if nlo > nhi or nlo <= v <= nhi:
            raise ValueError(f"invalid interval [{nlo},{nhi}] for dest {v}")
        for x in range(lo, nlo):
            add_edge(u, x)
        for x in range(nhi + 1, hi + 1):
            add_edge(u, x)
        return nlo, nhi

    def L(i):
        return 4 + i

    def H(j):
        return n - 3 - j

    def X(i):
        return L(g + i)

    def Y(j):
        return H(g + j)

    # The initial seven positions retain their roles, with the extra roots inside.
    cur, lo, hi = 0, 1, n
    prefix = ((n, 7 + 2*g), (1, 1), (n, 2), (2, 3), (n - 2, 2),
              (3, 1), (n - 3, 3), (4, 1))
    for v, k in prefix:
        lo, hi = transfer(cur, v, k, lo, hi)
        cur = v
    target = {
        0: 6 + r + 2*g, H(-2): 1, Y(6): 1,
        H(-3): 1 + len(A), L(-3): 1 + len(F), L(-2): 1 + len(B),
        L(-1): 1 + len(C), H(-1): 1 + len(D), H(0): 1 + len(E),
        X(0): 1 + A[0], Y(2): 1 + A[1], X(2): 1 + A[2], X(3): 1 + A[3],
        Y(1): 1 + F[0], X(1): 1 + F[1], Y(3): 1 + B[0], Y(4): 1 + B[1],
        Y(5): 1 + C[0], X(5): 1 + C[1], X(4): 1 + D[0], X(6): 1 + E[0],
    }
    roots, slots = [], []
    for j, (i, active) in enumerate(ordered):
        roots.append(cur)
        target[cur] = 1 + len(tail[i])
        v = H(j//2 + 1) if j % 2 == 0 else L(j//2 + 1)
        lo, hi = transfer(cur, v, len(active), lo, hi)
        cur = v
        for s in active:
            p = len(slots)
            slot = X(7 + p//2) if p % 2 else Y(7 + p//2)
            slots.append(slot)
            target[slot] = 1 + s
    if cur != X(0) or lo + hi != X(0) + Y(0):
        raise ArithmeticError("stage 1 end invariant failed")

    path = _add_stops(_bridge(g, short, L, H), Y(0), roots)
    path.extend(slots[i] for i in visits)
    # Use the minimum at each nonterminal visit and distribute the excess.
    # The last vertex can be repeated earlier in a terminal even atom.
    cost = [abs(v - prev) for prev, v in zip([Y(0)] + path, path[1:])]
    slack = {u: target[u] - deg[u] for u in path}
    if sum(slack.values()) != hi - lo + 1:
        raise ArithmeticError("stage 2 bag size mismatch")
    for u, k in zip(path, cost):
        slack[u] -= k
    last = path[-1]
    final = slack.pop(last)
    if final < 1 or any(z < 0 or z % 2 for z in slack.values()):
        raise ValueError("insufficient leaf counts or wrong parity for this route")
    for u, v, k in zip(path, path[1:], cost):
        lo, hi = transfer(u, v, k + slack.pop(u, 0), lo, hi)
    if slack or lo <= last <= hi or hi - lo + 1 != final:
        raise ArithmeticError("invalid final retention")
    for x in range(lo, hi + 1):
        add_edge(last, x)
    for x in range(n + 1, total + 1):
        add_edge(0, x)
    if len(edges) != total or {abs(u - v) for u, v in edges} != set(range(1, total + 1)):
        raise ValueError("edge weights do not form a permutation of 1..N")
    if any(deg[v] != target.get(v, 1) for v in range(total + 1)):
        raise ValueError("final degrees do not match target tree")
    return edges
