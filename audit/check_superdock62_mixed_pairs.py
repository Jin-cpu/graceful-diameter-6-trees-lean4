"""Replay the strict mixed pair and check its unbounded tree construction."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from audit.check_superdock62_seam import verify_walk
from proofs.superdock62_seam import (mixed_pair_edges, mixed_fold_edges, four_leaf_edges,
                                   zero_partner_edges)


def check_phases():
    """All triples from the four even-count residues and both return cases."""
    options = list(product(range(5), (0, 2)))
    count = maximum = 0
    for choices, lift, ends in product(product(options, repeat=3), (0, 1), (False, True)):
        rows = []
        for j, (e, extra) in enumerate(choices):
            odds = [1+2*lift*(1+i) for i in range(1+2*j)]
            evens = [2+2*lift*i for i in range(e+4*lift if e else 0)]
            row = evens + [0]*(extra + e % 2) + odds
            rows.append(row[::2] + row[1::2][::-1])
        if ends:
            rows = [[1, 3, 1], rows[0], [0, 0, 0], *rows[1:]]
        edges = mixed_pair_edges(rows)
        check(rows+[[]]*4, edges)
        check(rows+[[]]*4, four_leaf_edges(rows))
        maximum = max(maximum, len(edges))
        count += 1
    # The number of deep rows can be even or odd.
    rows = [[1], [0], [3, 1, 1]]
    check(rows+[[]]*4, mixed_pair_edges(rows))
    print("phase triples", count, "maximum edge count", maximum, "plus a pure pair")


def check_cross_counts():
    """Independently reconstruct every output over a box of group counts."""
    groups = [0, 0, 0, 0, 0]
    maximum = 0
    for a, b, c, d, lift in product(range(5), range(5), range(5), range(5), (0, 1)):
        rows = []
        for count, parity, late in ((a, 1, 0), (b, 0, 0), (c, 1, 1), (d, 0, 1)):
            for j in range(count):
                o = parity + 2*((j+lift+late) % 3)
                e = (1-parity) + (j+2*late+lift) % 5
                z = (1-o-e) % 2 + 2*late*(1+j % 3)
                vals = [1+2*lift*i for i in range(o)] + [2+2*lift*i for i in range(e)]
                rows.append(vals[::2] + [0]*z + vals[1::2][::-1])
        rows.extend(([1, 1, 0], [1, 3, 1, 5, 0, 0, 0]))
        if len(rows) % 2 == 0:
            rows.append([0, 0, 0])
        rows = rows[::2] + rows[1::2][::-1]
        edges = mixed_pair_edges(rows)
        if not b and not d % 2:
            case = 0
        elif (b+d) % 2 == c % 2 == 0:
            case = 1
        elif b % 2 == d % 2 == (a+c) % 2 == 0:
            case = 2
        elif b % 2 == d % 2 == a % 2 == 0 and a and c % 2:
            case = 3
        else:
            case = 4
        groups[case] += 1
        can_join = (b+d) % 2 == 0 and (c % 2 == 0 or b == 0 or (b % 2 == 0 and a > 0))
        assert (edges is not None) == can_join == (case < 4)
        if edges is not None:
            check(rows+[[]]*4, edges)
            check(rows+[[]]*4, four_leaf_edges(rows))
            maximum = max(maximum, len(edges))
    assert groups == [150, 300, 48, 48, 704]
    print("cross schedules", groups[:4], "outside", groups[4], "maximum edges", maximum)


def check_mixed_folds():
    """Compare the closed form with the full interval of allowed counts."""
    passed = extra = partial = missed = maximum = 0

    def possible(a, b, c, d):
        return (b+d) % 2 == 0 and (c % 2 == 0 or b == 0 or (b % 2 == 0 and a > 0))

    for a, b, c, d, u, v in product(range(4), repeat=6):
        rows = [[1, 2, 0]]*a + [[2]]*b + [[1, 0, 0]]*c + [[2, 0, 0]]*d
        rows += [[1, 1, 2, 2, 0]]*u + [[3, 1, 2, 0, 0]]*v
        rows += [[1, 1, 0], [0, 0, 0]]
        if len(rows) % 2 == 0:
            rows.append([0])
        rows = rows[::2] + rows[1::2][::-1]
        # Independent finite check of the arithmetic criterion, no label search.
        feasible = sum(possible(a, b+i, c, d+j) for i in range(u+1) for j in range(v+1))
        edges = mixed_fold_edges(rows)
        assert bool(feasible) == (edges is not None), (a, b, c, d, u, v)
        if edges is None:
            missed += 1
            continue
        check(rows+[[]]*4, edges)
        passed += 1
        if not possible(a, b+u, c, d+v):
            extra += 1
            assert mixed_pair_edges(rows) is None
            if not possible(a, b, c, d):
                partial += 1
        maximum = max(maximum, len(edges))

    assert 0 < partial < extra < passed and passed+missed == 4**6
    print("mixed fold profiles", passed, "new over cross", extra, "need partial", partial,
          "outside", missed, "maximum edges", maximum)
    count = 0
    for width, skew, lift in product((*range(1, 14), 32, 99), range(2), range(3)):
        rows = [[1, 2, 0] if skew else [1], [0]]
        for j in range(width):
            e = (j+lift) % 10
            z = 1 + e % 2 + 2*((j+lift) % 3)
            odds = [1+2*i for i in range(2+2*(j % 4))]
            evens = [2+2*lift*i for i in range(e)]
            rows.append(evens[::2]+odds+[0]*z+evens[1::2])
        if len(rows) % 2 == 0:
            rows.append([0, 0, 0])
        edges = mixed_fold_edges(rows)
        check(rows+[[]]*4, edges)
        check(rows+[[]]*4, four_leaf_edges(rows))
        maximum = max(maximum, len(edges))
        count += 1
    print("mixed fold lengths", count, "maximum edges", maximum)


def check_zero_partner():
    """Both states, both return groups, shallow and deep zero donors."""
    count = maximum = 0
    for late, skew, e, o, donor, extra, lift in product(
            range(2), range(2), (1, 4, 5, 8, 9), (0, 2, 4),
            (0, 2, 6), (0, 2, 8), range(2)):
        z = 1-e % 2 + 2*late
        positive = [2+2*lift*j for j in range(e)] + [1+2*lift*j for j in range(o)] + [0]*z
        zero = [1+2*lift*j for j in range(donor)] + [0]*(1+4*late)
        start = [1, 2, 0] if skew else [1]
        rows = [positive, start, zero] + [[1, 1, 2]+[0]*(2*late)]*extra
        assert mixed_pair_edges(rows) is None
        edges = zero_partner_edges(rows)
        check(rows+[[]]*4, edges)
        check(rows+[[]]*4, four_leaf_edges(rows))
        maximum = max(maximum, len(edges))
        count += 1
    assert zero_partner_edges([[1, 1, 2], [1], [0, 0, 0]]) is None
    assert zero_partner_edges([[2, 2, 0], [1], [0]]) is None
    print("zero partner checks", count, "maximum edges", maximum)


def run():
    verify_walk((1, 2, 0, 0, 2, 1), "URRUUR", True)
    verify_walk((1, 2, 0), "URR", False)
    count = maximum = 0
    even_count_residues = set()
    for width, complete, shallow, mode, lift in product(
            (*range(1, 17), 31, 100, 251), range(3), range(3), range(4), (0, 1)):
        rows = []
        for i in range(width):
            # Distinguish zero residual from every positive even residual,
            # including both endpoint orders and alternating placements.
            z = (1, 3, 1+2*(i % 4), 1+2*((i+1) % 4))[mode]
            odd = [1+2*lift*((i+j) % 7) for j in range(1+2*(i % 3))]
            evens = [2+2*lift*((i+j) % 5) for j in range(1+2*((i+mode) % 5))]
            even_count_residues.add(len(evens))
            rows.append([0]*z+evens+odd)
        rows += [[1+2*lift*j for j in range(1+2*(i % 3))] for i in range(complete)]
        rows += [[0]*(1+2*lift*(i+1)) for i in range(shallow)]
        if len(rows) % 2 == 0:
            rows.append([0])
        # Deliberately break the order used by the constructor.
        rows = rows[::2]+rows[1::2][::-1]
        edges = mixed_pair_edges(rows)
        check(rows+[[]]*4, edges)
        check(rows+[[]]*4, four_leaf_edges(rows))
        count += 1
        maximum = max(maximum, len(edges))
    assert even_count_residues == {1, 3, 5, 7, 9}
    rows = [[1], [1, 2, 0], [1, 0, 0]]
    check(rows+[[]]*4, mixed_pair_edges(rows))
    rows = [[1, 2, 2, 0, 0], [1], [0]]
    check(rows+[[]]*4, mixed_pair_edges(rows))
    check_phases()
    rows = [[1, 1, 0], [1], [0]]
    check(rows+[[]]*4, mixed_pair_edges(rows))
    assert mixed_pair_edges([[1, 1, 2], [1], [0]]) is None
    check_cross_counts()
    check_zero_partner()
    check_mixed_folds()
    print("mixed-pair graph checks", count, "even-star counts", sorted(even_count_residues),
          "maximum edge count", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
