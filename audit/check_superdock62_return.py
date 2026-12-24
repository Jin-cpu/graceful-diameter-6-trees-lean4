"""Reproduce the finite part of the small-core theorem. Standard library only."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proofs import superdock62_return as sd


def check(branches, edges):
    """Recover the tree from the undirected edges, ignoring construction order."""
    def require(ok):
        if not ok:
            raise AssertionError((branches, edges))

    n = sum(1 + len(row) + sum(row) for row in branches)
    require(edges is not None and len(edges) == n)
    require(sorted(abs(u - v) for u, v in edges) == list(range(1, n + 1)))
    adj = [set() for _ in range(n + 1)]
    for u, v in edges:
        require(0 <= u < len(adj) and 0 <= v < len(adj))
        adj[u].add(v)
        adj[v].add(u)
    order = [0]
    seen = {0}
    for u in order:
        for v in adj[u] - seen:
            seen.add(v)
            order.append(v)
    require(len(seen) == n + 1)
    got = []
    for u in adj[0]:
        row = []
        for v in adj[u] - {0}:
            require(all(len(adj[w]) == 1 for w in adj[v] - {u}))
            row.append(len(adj[v]) - 1)
        got.append(sorted(row))
    require(sorted(got) == sorted(sorted(b) for b in branches))


def profiles(size):
    # Partition size into the contributions 1 + number of active stars
    # of the nonempty branches. Equal contributions form unordered blocks.
    for count in range(2, size - 1):
        for shape in combinations_with_replacement(range(1, size - count + 2), count):
            if sum(shape) != size or shape[-2] < 2:
                continue
            blocks = []
            for w, multiplicity in Counter(shape).items():
                types = [((1,) * o + (2,) * (w - 1 - o), z)
                         for o in range(w) for z in range(int(w == 1), 3)]
                blocks.append(combinations_with_replacement(types, multiplicity))
            for parts in product(*blocks):
                rows = sum(parts, ())
                r = 4 - sum((len(a) + p) % 2 == 0 for a, p in rows)
                if r >= 0 and (count + r) % 2 == 1:
                    yield rows, r


def branches(rows, r):
    return [a + (0,) * p for a, p in rows] + [()] * r


def cover(size):
    num = split = witnesses = 0
    for rows, r in profiles(size):
        num += 1
        out = sd._regular(rows, r)
        if out is not None:
            check(branches(rows, r), out)
            witnesses += 1
            continue
        split += 1
        # Reserving one zero on an odd row distinguishes exactly one
        # from at least three. Split every odd p before using that rule.
        for counts in product(*((1, 3) if p == 1 else (p,) for _, p in rows)):
            refined = tuple((a, n) for (a, _), n in zip(rows, counts))
            check(branches(refined, r), sd._split_odd(refined, r))
            witnesses += 1
    print(size, num, split, witnesses, flush=True)
    return num, witnesses


def regression():
    cases = [[(0,), (1, 1), (2, 2), (), ()]]
    for k in range(6):
        # Large inputs with mixed parities and arbitrarily many leaves.
        cases.append([(), (1 + 2*k,) * 7, (), (0,) * (1 + 2*k) + (2 + 2*k,), ()])
        cases.append([(3, 1, 5, 7) + (0,) * (2*k + 1), (),
                      (0, 3), (), (0,) * (2*k + 1) + (5,)])
    for bs in cases:
        check(bs, sd.small_core_edges(bs))
    for k, r in product(range(5), (1, 2, 3, 7)):
        bases = [(4, 3, 3, 4), (1, 1), (1, 1), (1, 1), (1,), (1,)]
        for bit in range(20):
            i = 0
            rows = []
            for a, z in zip(bases, (1, 2, 3, 3, 2, 2)):
                b = []
                for v in a:
                    b.append(v + (2 * k if bit in (i, 19) else 0))
                    i += 1
                rows.append(b + [0] * (z + (2 * k if bit in (i, 19) else 0)))
                i += 1
            if bit == 18:
                rows[-1][0] = 2 + k
            check(rows + [[]] * r, sd.mixed_edges(*rows, r=r))
    print("regressions", len(cases) + 400)


def independent_counts(limit):
    """Truncated multiset product, without shape partitions or row sorting."""
    from math import comb

    counts = Counter({(0, 0, 0, 0): 1})
    for d in range(limit):
        for p in range(int(d == 0), 3):
            nxt = Counter()
            for (size, even, odd, deep), n in counts.items():
                for j in range(1 + (limit - size) // (d + 1)):
                    e = even + j * ((d + p) % 2 == 0)
                    if e <= 4:
                        key = (size + j*(d+1), e, (odd + j*(d+p)) % 2,
                               min(deep + j*(d > 0), 2))
                        nxt[key] += n * comb(d + j, j)
            counts = nxt
    return [sum(counts[k, e, 1, 2] for e in range(5)) for k in range(4, limit+1)]


def crossing_costs():
    for g in range(4, 251):
        def L(i):
            return 4 + i

        def H(j):
            return 8*g + 50 - j

        path = sd._bridge(g, True, L, H)
        cost = Counter()
        for prev, u, v in zip([H(g)] + path, path, path[1:]):
            cost[u] += abs(prev - v)
        xs = [cost[L(i)] for i in range(g)]
        ys = [cost[H(i+1)] for i in range(g)]
        if any(n % 2 for n in xs + ys) or max(xs) > 6 or max(ys) != 8:
            raise AssertionError((g, xs, ys))
    print("short route costs checked for 4..250 pairs")


def eight_slot_check():
    # Three nonempty rows with 2,2,1 fixed slots and even numbers of extra zeros.
    pair = list(product(combinations_with_replacement((0, 1, 2), 2), (0, 2)))
    count = 0
    for a, b in combinations_with_replacement(pair, 2):
        for s, z in product(range(3), (0, 2)):
            rows = (a, b, ((s,), z))
            check(branches(rows, 2), sd._insert(rows, 2, 0))
            count += 1
    print("three-row profiles", count)


def paired_rows():
    patterns = ((1,), (2, 2, 1), (1, 2, 3, 4, 5), (2, 4, 6), (2,), (),
                (3, 1, 1, 2, 2), (2, 1, 1))
    count = largest = 0
    for g in (*range(12), 18, 23, 50, 101):
        for short, mode in product(range(1 + int(g >= 4)), range(4)):
            b, r = (g % 2 if short else g), 3 - 2*(g % 2)
            rows = [[4+b, 3+b, 3+b, 4+b] + [0]*(1+b), [1, 1, 0, 0],
                    [1, 1] + [0]*(3+b), [1, 1, 0, 0, 0], [1, 0, 0],
                    [1 if not g or mode == 1 else 2, 0, 0]]
            tail = []
            for i in range(2*g):
                active = (1,) if mode == 0 else () if mode == 1 else patterns[i % len(patterns)]
                if mode == 3:
                    active = tuple(x + 2*(i % 4) for x in active)
                p = (8 if short else 0) + int(not active) + (2*(i % 5) if mode == 3 else 0)
                tail.append(list(active) + [0] * p)
            bs = rows + tail + [[]]*r
            if len(bs) % 2 != 1 or sum(len(t) % 2 == 0 for t in bs) != 4:
                raise AssertionError("parity of the hypothesis")
            out = sd.mixed_edges(*rows, r=r, tail=tail, short=short)
            check(bs, out)
            count += 1
            largest = max(largest, len(out))
    print("paired-row regressions", count, "largest", largest)


if __name__ == "__main__":
    regression()
    paired_rows()
    crossing_costs()
    eight_slot_check()
    print("noncenter_internal profiles split_profiles witnesses")
    totals = [cover(size) for size in range(4, 11)]
    if [n for n, _ in totals] != independent_counts(10):
        raise AssertionError("profile totals disagree with generating function")
    print("total", sum(a for a, b in totals), "profiles", sum(b for a, b in totals), "witnesses")
