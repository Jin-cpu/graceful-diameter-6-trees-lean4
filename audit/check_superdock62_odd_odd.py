"""Independent graph checks and finite lemmas for the odd/odd four-row theorem."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs import superdock62_odd_odd as oo
from proofs.superdock62_uniform import _plan, uniform_edges


def reachable(r, start):
    # Only horizontal insertions can pass the x parity test. Each stretch
    # along the inserted line can end at a vertical line or the final point.
    todo = frozenset(range(5))-{r}
    states = {(start[0], start[1], todo)}
    for step in range(5):
        closed = set(states)
        for x, y, left in states:
            if 2*y == r:
                closed.update((i, y, left) for i in range(4))
        if step == 4:
            return {(x, y) for x, y, _ in closed if y in (0, 2) and x-y in (0, 1)}
        states = set()
        for x, y, left in closed:
            for delta in (-1, 1):
                if 2*y in left:
                    states.add((x+delta, y, left-{2*y}))
                if 2*x-1 in left:
                    states.add((x, y+delta, left-{2*x-1}))


def inspect_walk(w, pos):
    x, y = pos
    paid = Counter()
    for s in w:
        paid[2*y if s in "RL" else 2*x-1] += 1
        x += (s == "R")-(s == "L")
        y += (s == "U")-(s == "D")
    return paid, (x, y)


def inspect_pair(p, q):
    n = p+q+4
    a, b = oo._both(p, q)
    live, m = inspect_walk(a, (0, 0))
    dead, t = inspect_walk(b, ((n+1)//2, n//2))
    assert m == t and m[0]-m[1] in (0, 1)
    assert set(live) == set(dead) == set(range(n))
    assert Counter(zip((live[i] for i in range(n)), (dead[i] for i in range(n)))) == {
        (1, 1): 4, (1, 2): p, (2, 1): q}


def finite(lean=False):
    if lean:
        from audit.export_superdock62_lean import source, verify
        batch = []
    for r in (0, 2, 4):
        assert not reachable(r, (0, 0)) & reachable(r, (3, 2))
    for k in range(1, 4):
        assert oo._assignment([3]+[1]*(k+4), [0]*(k+5), 3)
        assert oo._end_plan(k)
    # Check the actual cut skeleton, not just existence of a DP state.
    for flip, h, b in product((False, True), (1, 3), (1, 2)):
        for i in range(h+1):
            frame, bill, word = oo._kernel(flip, h, i, b)
            t, k, axes, hosts, edges = frame
            m = len(hosts)
            assert sorted(v for _, v in edges) == list(range(1, m+1))
            assert sorted(abs(u-v) for u, v in edges) == list(range(1, m+1))
            assert all((abs(u-v) <= k) == ((u <= t) == (v <= t)) for u, v in edges)
            assert axes == tuple((0, u-t+k) if u <= t else (1, t+k+1-u) for u in hosts)
            left = dict(zip(axes, bill))
            x = y = 0
            for c in word:
                left[(0, x) if c in "UD" else (1, y)] -= 1
                x += (c == "R")-(c == "L")
                y += (c == "U")-(c == "D")
            assert not any(left.values())
            rows = [[0, b+2*j] for j in range(4)]
            if flip:
                rows += [[b, b+2, 0]]*i + [[0]]*(h-i)
            else:
                rows += [[b, 0, 0]]*i + [[b]]*(h-i)
            check(rows, uniform_edges(rows))
            if lean:
                # Generate the minimal representatives afresh, without storing labels.
                reduced = [[b if v else 0 for v in row] for row in rows]
                code = source(reduced, "uniform")
                body = code.split("\n", 1)[1].replace("SD62.Exported", f"SD62.Exported{len(batch)}")
                batch.append(body)
                if len(batch) == 6:
                    verify("import GracefulDiam6.Superdock62Unified\n"+"\n".join(batch))
                    batch.clear()
    if lean:
        assert not batch
    print("24 kernels and 6 short exchanges verified, single insertion excluded")


def run():
    finite("--lean" in sys.argv)
    for p, q in product(range(1, 51), repeat=2):
        inspect_pair(p, q)
    print("2500 independent two-walk checks")
    total = largest = 0

    def verify(rows):
        nonlocal total, largest
        edges = uniform_edges(rows)
        check(rows, edges)
        total += 1
        largest = max(largest, len(edges))

    for profile in combinations_with_replacement(product((1, 3), repeat=2), 4):
        for j, i in product((False, True), repeat=2):
            assert (_plan(profile, j, i) is None) == (profile == ((1, 1),)*4)
            for b in (1, 2):
                core = [[b]*(a+4*(a > 1))+[0]*(z+6*(z > 1)) for a, z in profile]
                tail = [[b, b+2, 0]]*int(j) + [[b, 0, 0]]*int(i)
                verify(core+tail+[[0]]*(1-len(tail) % 2))
    print("35 profiles in all four environments, both parities")

    def core(b):
        return [[b+2*i, 0] for i in range(4)]

    for flip, b, k, o, s, mask in product((0, 1), (1, 2), range(9),
                                          range(6), range(3), range(16)):
        h = s + 1-(k+o+s) % 2
        params = ([(1+2*(mask & 1), 0)]*o + [(0, 1+(mask & 2))]*h
                  + [(1+(mask & 4), 2+(mask & 8))]*k)
        if flip:
            params = [(z, a) for a, z in params]
        rows = [[0]*z+[b+2*(v % 4) for v in range(a)] for a, z in params]
        verify(rows[::-1]+core(b))
    sizes = (0, 1, 2, 3, 4, 5, 7, 8, 17, 32, 129)
    for p, q, b in product(sizes, sizes, (1, 2)):
        rows = [[b+2*j for j in range(1+2*(i % 3))]+[0]*(2+2*(i % 5)) for i in range(p)]
        rows += [[b+2*j for j in range(2+2*(i % 4))]+[0]*(1+2*(i % 3)) for i in range(q)]
        verify(core(b)+rows+[[0]]*(1-len(rows) % 2))
    for k in (4, 5, 6, 7, 50, 51, 512, 513):
        for row in ([1, 0, 0], [1, 1, 0]):
            verify(core(1)+[row]*k+[[0]]*(1-k % 2))
    print("additional full graph checks", total, "maximum edges", largest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
