"""Replay the finite proof obligations and independently check output graphs."""

from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs import superdock62_seam as sd


def trace(word, horizontal, vertical):
    x = y = 0
    for c in word:
        assert c in "UDRL"
        yield c, horizontal(y) if c in "RL" else vertical(x)
        x += (c == "R") - (c == "L")
        y += (c == "U") - (c == "D")
    yield None, (x, y)


def verify_walk(word, path, strict):
    steps = list(trace(path, lambda y: 2*y-1, lambda x: 2*x))
    _, end = steps.pop()
    if strict:
        assert end == (len(word)//2, (len(word)+1)//2)
    assert Counter(i for _, i in steps) == Counter(dict(enumerate(word)))


def rows(a, b, t):
    return ([1, 2, 2, 3]+[0]*a, [1, 1, 0, 0], [1, 1]+[0]*b,
            [1, 1, 0, 0, 0], [1, 0, 0], [t, 0, 0])


def verify_local(t, i, j, a, b):
    config, rev = sd._layout(t, i, j, a, b)
    ranks, first, circuit = config
    k = len(ranks)
    assert set(ranks) == set("ABDEFZ" + ("C" if k == 7 else ""))
    assert not rev or (j == 3 and k == 7)
    weights = dict(zip("AFBCDEZ", rows(a, b, t) + ([],)))
    steps = list(trace(first, lambda y: 2*y, lambda x: 2*x-1))
    assert steps.pop()[1] == ((k+1)//2, k//2)
    assert all(0 <= p < k for _, p in steps)
    left = [p for s, p in steps if s in "RD"]
    right = [p for s, p in steps if s in "UL"]
    owners = [ranks[(left if h % 2 == 0 else right)[h//2]] for h in range(len(first))]
    paid = Counter(owners)
    loop = list(trace(circuit, lambda y: k-1-2*y, lambda x: k-2*x))
    assert loop.pop()[1] == (0, 0)
    assert all(0 <= p < k for _, p in loop)
    ret = Counter(ranks[p] for _, p in loop)
    active, path = sd._middle(config, t, i, j if rev else 0, True)
    assert len(owners) == len(active)
    for key in ranks:
        got = [s for s, z in zip(active, owners) if z == key] + [0]*ret[key]
        delta = len(weights[key])-len(got)
        assert delta >= 0 and delta % 2 == 0
        assert sorted(got + [0]*delta) == sorted(weights[key])
        # Every root allowing further increments must have a visit.
        if key != "Z" and not (key == "A" and a == 1 or key == "B" and b == 3):
            assert ret[key] > 0
        assert paid[key]+ret[key]+delta == len(weights[key])
    word = (2,)*i + active + (2,)*(j if rev else 0)
    verify_walk(word, path, True)
    if not rev:
        terminal = (2,)*j
        if k == 6:
            terminal += (0, 1, 1) if j == 1 else (1, 1, 0)
        verify_walk(terminal, sd._walk(terminal, False), False)
    return len(word)


def verify_reduction():
    """Regression only. Check zero substitution in both orientations."""
    samples = [[1]*a+[2]*b+[0]*(1-(a+b) % 2) for a in range(5) for b in range(9)
               if (a+b) % 2 or b >= 3]
    count = 0
    for group in product(samples, repeat=3):
        (pre, atoms, i), _, _ = sd._partition(group)
        sizes = [v for _, s in pre for v in s]
        assert all(sizes[len(sizes)-i:])
        assert sorted(k for k, _ in pre) == [0, 1, 2]
        assert all(sorted(s) == sorted(group[k]) for k, s in pre)
        for reverse in (False, True):
            word = sizes[:len(sizes)-i]
            if reverse:
                word.reverse()
            walk = sd._chain(atoms, 0, reverse)[0]
            steps = list(trace(walk, lambda y: 2*y-1, lambda x: 2*x))
            assert steps.pop()[1] == (len(word)//2, (len(word)+1)//2)
            for _, rank in steps:
                assert 0 <= rank < len(word) and word[rank] > 0
                word[rank] -= 1
            assert all(v % 2 == 0 for v in word)
        count += 1
    return count


def run():
    local, sizes = 0, []
    graphs, maximum = Counter(), 0

    def verify(tag, branches, edges):
        nonlocal maximum
        check(branches, edges)
        maximum = max(maximum, len(edges))
        graphs[tag] += 1

    def six(base, tail):
        edges = sd.seam_edges(*base, tail=tail)
        verify("six", [*base, [], [], [], *tail], edges)

    def four(tail, required):
        edges = sd.four_leaf_edges(tail)
        if required or edges is not None:
            verify("four", [[], [], [], [], *tail], edges)

    for t, i, j, a, b in product((1, 2), range(4), range(4), (1, 3), (3, 5)):
        local += 1
        sizes.append(verify_local(t, i, j, a, b))
        for u, v, z in product(range(2), repeat=3):
            outer = [[2]]*i + [[1]]*u
            inner = [[2, 0, 0]]*j + [[1, 0, 0]]*v
            tail = outer + inner + [[0]]*((len(outer)+len(inner)) % 2) + [[0], [0]*9]*z
            base = rows(a, b, t)
            six(base, tail)
            big = [[s+2*(k+1) if s else s for s in row[::-1]]+[0]*4
                   for k, row in enumerate(base)]
            six(big, tail[::-1])

    def branch(o, e):
        return [1]*o + [2]*e + [0]*(1-(o+e) % 2)

    examples = [branch(o, e) for o in range(6) for e in range(9)
                if (o+e) % 2 or e >= 3]
    for u, v in product(examples, repeat=2):
        six(rows(1, 3, 1), [u, v+[0, 0]])
        six(rows(3, 5, 2), [u, v, u+[0, 0], v+[0, 0]])
        four([u, v, [0]], True)
        four([u+[0, 0], v+[0, 0], [0]*3], True)
        four([u, v+[0, 0], [0]], False)

    for w in ("120021", "1201212102", "202220022022", "130013310031"):
        for digits in (w, w[::-1]):
            word = tuple(map(int, digits))
            verify_walk(word, sd._walk(word, True), True)
    for m in (0, 1, 10, 51):
        bundle = ([[1, 2, 0], [0, 4, 1]+[5]*(2*m)]
                  + [[2, 1, 2, 0, 1]+[3]*(2*m), [5, 3, 8, 6, 0]]
                  + [[2, 0, 4]]*4 + [[7, 1, 0]]*4)
        paid = [p+[0, 0] for p in bundle]
        for j in range(4):
            tail = bundle + paid + [[2, 0, 0]]*j + [[0]]*(j % 2)
            for t in (1, 2):
                six(rows(1, 3, t), tail)
                six(rows(3, 5, t), tail[::-1])
            four(bundle + paid + [[0]], True)
            four(bundle + [[2]]*j + paid + [[2, 0, 0]]*(4-j) + [[0]], True)

    # Include the exceptional 1-mod-4 remaining row and a run of pure evens.
    special = [branch(1, 2), branch(4, 5), branch(0, 5), branch(0, 4)]
    for m in (1, 2, 7, 32, 96):
        group = special + [branch(2*m, 3), branch(2*m, 7)]
        tail = group*m + [u+[0]*4 for u in group]*m + [[0], [0]*5]*m
        six(rows(5, 9, 2), tail)
        four(group*m + [[0]], True)
    six(([4, 3, 3, 4, 0], *rows(1, 3, 1)[1:]), [])
    four([[2], [1, 0, 0], [0]], True)
    four([[2], [1, 0, 0], [1, 0, 0]], True)
    four([[2], [1], [2, 0, 1]], True)
    four([[2, 0, 0], [1, 1, 0], [0]], True)
    four([[2], [2, 0, 0], [1, 0, 0]], True)
    four([[2], [1, 1, 0], [1, 0, 0]], True)
    four([[1, 0, 0], [1, 1, 0], [2, 0, 0]], True)
    four([[2, 2, 2], [1], [1, 1, 1, 0, 0]], True)
    gap = [[0], [2, 2, 2], [1, 1, 0]]
    assert sd.four_leaf_structural_edges(gap) is None
    four(gap, True)
    for bad in ([[0, 0], [1]], [[1, 1, 0], [2]], [[2, 2, 0], [1]], [[1]]):
        try:
            sd.seam_edges(*rows(1, 3, 1), tail=bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print("reduction triples", verify_reduction())
    print("local", local, "max word", max(sizes), "graphs", dict(graphs),
          "total", sum(graphs.values()), "max edges", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
