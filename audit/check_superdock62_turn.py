"""Independent count checks and graph reconstruction for four direct leaves."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs.superdock62_seam import (bridge_edges, four_leaf_edges, four_leaf_structural_edges,
                                   mixed_fold_edges,
                                   terminal_edges, turn_edges, even_zero_edges, double_gap_edges,
                                   even_pivot_edges, rotation_edges, donation_edges,
                                   seam_parity_edges, split_tail_edges, five_bridge_edges,
                                   one_return_edges, normal_shell_edges, open_shell_edges)


def profile(o, e, z, lift=0):
    odds = [1+2*lift*(i+1) for i in range(o)]
    evens = [2+2*lift*i for i in range(e)]
    return evens[::2]+[0]*z+odds[::-1]+evens[1::2]


def tests(rows):
    """Recompute the count tests without constructing a schedule."""
    deep = [(o, e, z) for o, e, z in rows if o+e]
    pivots = [(o, e, z) for o, e, z in deep if o % 2 or not z]
    b = sum(o % 2 == 0 for o, e, z in pivots)
    a = sum(o % 2 and z < 2 for o, e, z in pivots)
    c = sum(o % 2 and z >= 2 for o, e, z in pivots)
    # The retained weak pivots form an even group, all in D.
    sizes = Counter("even" if e >= 2 else "odd" if o else "weak"
                    for o, e, z in deep if o % 2 == 0 and z)
    turn = (sum(n % 2 for n in sizes.values()) <= 1 and b % 2 == 0
            and (c % 2 == 0 or b == 0 or a > 0))

    def front(rs):
        return all(z <= e for o, e, z in rs) and sum(not o % 2 for o, e, z in rs) % 2 == 0

    terminal = front(deep) or any(not o % 2 and e != 1 and front(deep[:i]+deep[i+1:])
                                  for i, (o, e, z) in enumerate(deep))
    shell = all((e == z == 0) or (o % 2 == 0 and z > 0) for o, e, z in rows)
    # Recompute the final-row alternatives without using the planner.
    partner = bridge = False
    for i, (_, e, z) in enumerate(deep):
        if not z:
            continue
        pre = deep[:i]+deep[i+1:]
        if all(k <= j for _, j, k in pre) and (e or z >= 2):
            partner = True
        if front(pre):
            bridge = True
    even_pivots = [(e, z) for o, e, z in rows if o % 2 == 0 and e]
    pure = sum(1 for o, e, z in rows if o and not o % 2 and not e)
    donate = (len(even_pivots) == 1 and even_pivots[0][1] == 0 and even_pivots[0][0] % 4 == 1 and c <= 1
              and any(not o % 2 and not e for o, e, z in rows)
              and all(not o % 2 or z >= 2 or e == z == 0 for o, e, z in rows))
    rotate = (len(even_pivots) % 2 == c % 2 == pure % 2 == 1 and any(z for _, z in even_pivots))
    # Check the two possible wing orders by counts only.
    bases = [v for v in rows if v[0] % 2 == 0 and v[1:] == (1, 0)]
    xy = [(o, e, z+e) for o, e, z in rows if o % 2 and e <= 1 and z+e >= 2]
    gap = (len(bases) == 1 and len(xy) == 2 and
           any(f == 0 and (p >= 3 or q == 1) and (z == 2 or w >= 4)
               for (p, _, z), (q, f, w) in (xy, xy[::-1])))
    # Reconstruct the state by paying each pair on its two rows.
    parity = False
    if len(even_pivots) % 2:
        for o, e, z in rows:
            if e or o % 2:
                continue
            group = sorted(even_pivots, key=lambda r: r[1] > 1)
            for j in range(len(group)+1):
                order = group[:j]+[(0, z)]+group[j:]
                if any(a[1] > 1 >= b[1] for a, b in zip(order, order[1:])):
                    continue
                off = sum((f+1)//2 for u, f, k in rows if u % 2 and k < 2) % 2
                for (a, _), (b, _) in zip(order[::2], order[1::2]):
                    off ^= (a//2) % 2
                    if not (b if off else a):
                        break
                    off ^= 1 ^ ((b//2) % 2)
                else:
                    parity = True
    anchors = [(o,e,z) for o,e,z in deep if z == 0 and e % 4 == 3]
    wings = [(o,e,z) for o,e,z in deep if z or (e and e % 4 != 3)]
    split = False
    if len(anchors) == 1 and len(wings) == 2:
        split = any(u and e <= 1+u % 2 <= e+z and v % 2 and f == 0 and w
                    and (u != 1 or v == 1)
                    for (u,e,z),(v,f,w) in (wings,wings[::-1]))
    # Exactly three deep rows in this audit leave no prefix before the pivot.
    odd = [(u,f,w) for u,f,w in deep if u % 2 and w]
    five = False
    if len(odd) == 2 and len(even_pivots) == 1:
        size, _ = even_pivots[0]
        five = (any(u >= 3 or (f >= 2 and f % 2 == 0 and w >= 2) for u,f,w in odd)
                and sum(f > 0 for _,f,_ in odd) >= 1+(size//2 % 2))
    one_return = False
    if len(even_pivots) % 2:
        for i, (o, e, z) in enumerate(deep):
            if o % 2 or not e or not z or (pure % 2 and not o):
                continue
            rem = deep[:i]+deep[i+1:]
            early = sum(u % 2 == 0 and f > 0 and w < 2 for u,f,w in rem)
            if c % 2 == 0 or not early or (a and early % 2 == 0):
                one_return = True
    normal = (all((u % 2 and w <= f and (w+f) % 4 == 0) or (u % 2 == 0 and w)
                  for u,f,w in deep)
              and sum(u > 0 and not u % 2 for u,f,w in deep) % 2 == 1
              and sum(u == 0 for u,f,w in deep) % 2 == 1)
    opened = False
    if len(even_pivots) == 1:
        e0, z0 = even_pivots[0]
        opened = z0 <= e0 and any(
            u % 2 and w and (f or (e0+z0)//2 % 2 == 0) and
            all(not v % 2 or (j <= t and (t+j) % 4 == 0) for v,t,j in deep[:i]+deep[i+1:])
            for i,(u,f,w) in enumerate(deep))
    return (turn, terminal, partner or bridge, shell, gap,
            len(even_pivots) % 2 == 0, rotate, donate, parity, split, five, one_return,
            normal, opened), partner


def kind(o, e, z):
    if not o+e:
        return "S"
    if o % 2:
        return "A" if z < 2 else "C"
    if not z:
        return "B"
    if not o:
        return "W" if e == 1 else "E"
    return "O"


def triples():
    options = [(o, e, z) for o, e, z in product(range(4), range(4), range(5))
               if (o+e+z) % 2]
    hits, outside = Counter(), Counter()
    smallest = None
    for counts in combinations_with_replacement(options, 3):
        if sum(o+e > 0 for o, e, z in counts) < 2:
            continue
        rows = [profile(*t) for t in counts]
        criteria, partner = tests(counts)
        edges = [method(rows) for method in (mixed_fold_edges, turn_edges,
                                              terminal_edges, bridge_edges,
                                              even_zero_edges, double_gap_edges,
                                              even_pivot_edges, rotation_edges,
                                              donation_edges, seam_parity_edges,
                                              split_tail_edges, five_bridge_edges, one_return_edges,
                                              normal_shell_edges, open_shell_edges,
                                              four_leaf_structural_edges)]
        assert tuple(g is not None for g in edges[1:-1]) == criteria, counts
        hits["partner"] += int(partner)
        names = ("fold", "turn", "terminal", "bridge", "shell", "gap",
                 "pivots", "rotation", "donation", "parity", "split", "five", "one", "normal",
                 "open", "structural")
        for k, graph in zip(names, edges):
            if graph is not None:
                check(rows+[[]]*4, graph)
                hits[k] += 1
        if any(g is not None for g in edges[:-1]):
            assert edges[-1] is not None
            hits["union"] += 1
        if edges[-1] is None:
            outside["".join(sorted(kind(*t) for t in counts))] += 1
            n = sum(1+len(r)+sum(r) for r in rows)+4
            smallest = min(smallest or (n, counts), (n, counts))
        combined = four_leaf_edges(rows)
        assert combined is not None, counts
        check(rows+[[]]*4, combined)
        hits["dispatcher"] += 1
        hits["total"] += 1
    print("three nonempty rows", dict(hits))
    print("outside structural by type", outside.most_common(), "smallest", smallest)
    print("outside dispatcher", hits["total"]-hits["dispatcher"])


def long_rows():
    sizes = Counter()
    maximum = 0

    def verify(method, rows):
        nonlocal maximum
        if len(rows) % 2 == 0:
            rows = rows + [[0]*5]
        graph = method(rows)
        assert graph is not None
        check(rows+[[]]*4, graph)
        maximum = max(maximum, len(graph))
        sizes[method.__name__] += 1

    for width, parity, lift in product((1, 2, 3, 8, 25, 64), range(2), (0, 2)):
        # The groups of odd and even crossing pairs may be nested arbitrarily deep.
        rows = [profile(1, parity, parity, lift)]
        for j in range(width):
            rows.extend([profile(0, 2+j % 6, 1+j % 2, lift)]*2)
            rows.extend([profile(2+2*(j % 4), j % 2, 1+j % 2, lift)]*2)
        rows.extend([profile(0, 1, 2, lift)]*(1+2*width))
        verify(turn_edges, rows)
        # Each zero in the prefix has a distinct positive partner.
        pre = [profile(1+2*(j % 4), j, j, lift) for j in range(1, width+1)]
        for e in range(2, 10):
            verify(terminal_edges, pre+[profile(2, e, 1-e % 2, lift)])
        # Wrap both exit states around a single inner row, with many pure pairs.
        pure = [profile(2+2*(j % 3), 0, 1+2*(j % 4), lift) for j in range(2*width+1)]
        outer = profile(3, parity, 2+parity, lift)
        y = profile(2, width, 1+width % 2, lift)
        verify(rotation_edges, [[2], [2]]+[outer, y]+pure)
        verify(seam_parity_edges, [profile(3, 1, 1, lift), profile(2, 0, 1, lift)]
               + [profile(2, 3, 0, lift)]*(2*width+1)+[outer]*width+pure)
        for u, e in ((1, 2), (2*width, 0), (2*width, 1), (2*width+1, 1), (2*width+1, 2)):
            v = 1 if u == 1 else 2*width+1
            wings = [profile(u, e, 1+u % 2-e+2*parity, lift),
                     profile(v, 0, 2+2*parity, lift)]
            verify(split_tail_edges, [[3]]*parity+wings+[profile(2, 4*width+3, 0, lift)])
        for wide in (1, 2*width+1):
            pair = [profile(wide, 2*width, 2+2*parity, lift), profile(1, 1, 3, lift)]
            verify(five_bridge_edges, [profile(2, 4*width+1+2*parity, 0, lift)]+pair)
            verify(five_bridge_edges, [profile(1, 1, 1, lift)]*(2*width)
                   + [profile(2, 4, 1, lift)]*(2*width)
                   + [profile(2, 3, 2, lift)]+pair+[[0], [0]*3])
        verify(five_bridge_edges, [profile(2, 4*width+1, 0, lift),
                                   profile(2*width+1, 0, 2, lift), profile(1, 3, 1, lift)])
        verify(one_return_edges, [profile(2, 1, 0, lift), profile(0, 1, 2, lift),
                                  profile(0, 2, 3, lift)]+pure[1:])
        verify(normal_shell_edges, [profile(2*width+1, 3+4*parity, 1, lift)]
               + [profile(2, 0, 1, lift)]*(2*width+1)+[profile(0, 2+parity, 3+parity, lift)])
        for size in (1, 2, 3, 4):
            clear = [profile(1, 3, 1, lift)]*parity
            inner = pure[parity:]
            verify(open_shell_edges, clear+[profile(2, 4*width+3, 0, lift)]
                   + [profile(3, size, 2+size % 2, lift)]+inner)
        verify(open_shell_edges, [[1, 0, 0], [2, 2, 2, 0, 0]]+pure)
        verify(even_pivot_edges, [outer, y, [2]]+pure)
        verify(donation_edges, [[1], profile(2, 4*width+1, 0, lift), outer]+pure)
        verify(donation_edges, [[0], profile(0, 4*width+1, 0, lift), outer])
        # Three positive evens displace the final staircase.
        verify(bridge_edges, [[2, 2, 2], [1], profile(2*width+parity, 0, 3-parity, lift)])
        # Every odd m mod 4 is represented.
        for m in range(1, 10):
            tail = profile(2*width+1, int(m % 4 == 3), 2+int(m % 4 == 3), lift)
            verify(bridge_edges, [[1]]*width+[[2]]*m+[tail])
        # Odd and even numbers of rich and single-even rows, with a
        # mixed opening row and a zero remainder as small as one.
        for e, w in product((2, 3), (2*width, 2*width+1)):
            shell = [profile(3, 0, 0, lift)]*parity
            shell += [profile(2, j, 1+j % 2, lift) for j in range(2*width+1)]
            shell += [profile(0, j, 1+j % 2, lift) for j in range(2, e+2)]
            shell += [profile(0, 1, 2, lift)]*w
            verify(even_zero_edges, shell)
        for z in (1, 3, 2*width+1):
            # An unpaired positive pivot follows the absorbed prefix.
            verify(bridge_edges, pre+[profile(2, 3, 2, lift), profile(3, 1, z, lift)])
    for p, q, z, w in product((1, 3, 9, 31), (1, 3, 7, 51), (2, 4, 14), (2, 6, 12)):
        if (p >= 3 or q == 1) and (z == 2 or w >= 4):
            xyz = [profile(p, 0, z, 2), [2*(p+q)], profile(q, 0, w, 3)]
            for j in range(3):
                verify(double_gap_edges, xyz[j:]+xyz[:j])
            verify(double_gap_edges, [profile(p, 1, z-1, 2),
                                      profile(p+q, 1, 0, 1), profile(q, 0, w, 3)])
    print("long graphs", dict(sizes), "maximum edges", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    triples()
    long_rows()
