"""Independent graph checks for the mixed-parity four-center-leaf extension."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs.superdock62 import reduce_odd_branches_lemma21
from proofs.superdock62_seam import mixed_layer_edges, four_leaf_edges


def run():
    checked = skipped = maximum = 0

    def verify(rows):
        nonlocal checked, skipped, maximum
        out = mixed_layer_edges(rows)
        if out is None:
            skipped += 1
            return False
        check(rows+[[]]*4, out)
        check(rows+[[]]*4, four_leaf_edges(rows))
        checked += 1
        maximum = max(maximum, len(out))
        return True

    types = [list(row) for size in (1, 3, 5)
             for row in combinations_with_replacement((1, 2), size)]
    # Every parity multiset of at most three complete rows, with all four
    # ordinary-row count parities represented by adding shallow rows.
    for count in range(4):
        for choice in combinations_with_replacement(range(len(types)), count):
            complete = [types[j] for j in choice]
            _, _, residue = reduce_odd_branches_lemma21(list(enumerate(complete)))
            for folded_count, lift, parity in product((1, 2, 3), (0, 1), (1, 2)):
                rows = [[v+2*lift*(1+i % 3) for v in row]
                        for i, row in enumerate(complete)]
                rows += [[parity+2*lift*(j % 4) for j in range(2+2*(i % 3))]
                         + [0]*(1+2*lift*(i+1)) for i in range(folded_count)]
                if len(rows) % 2 == 0:
                    rows.append([0]*(1+2*lift))
                assert verify(rows) == (parity == 2 or residue in (0, 2))
    for count in (0, 1, 2, 3, 4, 7, 20, 101, 250):
        rows = [[1, 2, 2]] + [[1, 1, 0]]*count
        if len(rows) % 2 == 0:
            rows.append([0])
        assert verify(rows)
        for size in (1, 3, 8):
            rows = [[2+2*size, 1+2*size, 4+2*size]]
            rows += [[1+2*((i+j) % 7) for j in range(2+2*(i % 5))]
                     + [0]*(1+2*(i % 4)) for i in range(count)]
            if len(rows) % 2 == 0:
                rows.append([0]*5)
            assert verify(rows)
    # Valid inputs outside the sufficient family must remain outside it.
    assert mixed_layer_edges([[1, 0, 0], [1, 1, 0], [1]]) is None
    assert mixed_layer_edges([[1], [1, 2, 0], [1]]) is None
    assert mixed_layer_edges([[2], [1, 1, 0], [1, 1, 0]]) is None
    assert mixed_layer_edges([[1], [1, 1, 0], [2, 2, 0]]) is None
    print("mixed-layer graph checks", checked, "outside sufficient family", skipped)
    print("maximum edge count", maximum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
