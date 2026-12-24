"""Compare two constructions on identical small inputs. No completeness inference."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from audit.check_superdock62_two_lane import small
from proofs.superdock62_return import small_core_edges
from proofs.superdock62_two_lane import build


def parameters(tree):
    # Test the literal hypothesis independently of the dispatch predicates.
    leaves = tree.count(())
    even = sum(bool(row) and len(row) % 2 == 0 for row in tree)
    odd = sum(len(row) % 2 for row in tree)
    assert sum(map(any, tree)) >= 2
    assert even + leaves == 4 and odd % 2 == 1 and len(tree) % 2 == 1
    size = sum(1 + len(row) + sum(row) for row in tree)
    k = sum(bool(row) + sum(value > 0 for value in row) for row in tree)
    return leaves, size, k


def compare(r):
    counts, failures = Counter(), []
    for tree in small(r):
        leaves, size, k = parameters(tree)
        assert leaves == r and size <= 18 and len(tree) == 5 and k <= 11
        _, first = build(tree)
        second = small_core_edges(tree)
        assert second is not None, tree
        check(tree, second)
        if first is None:
            failures.append((size, tuple(sorted(tree)), k))
        else:
            check(tree, first)
        counts[first is not None] += 1
    print(f"r={r}  lane={counts[True]}/{counts.total()}  cut={counts.total()}  "
          f"first lane miss={min(failures)}")
    return counts[True], counts.total(), min(failures)[0]


if __name__ == "__main__":
    assert [compare(r) for r in range(4)] == [
        (23, 32, 17), (155, 215, 15), (552, 692, 13), (420, 620, 12)
    ]

