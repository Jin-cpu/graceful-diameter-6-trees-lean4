"""Check the two-lane constructor on all small trees and seeded mixed rows."""

import argparse
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from proofs import superdock62_two_lane as solver


def entries(width, minimum, budget):
    if not width:
        yield ()
        return
    for value in range(minimum, budget // width + 1):
        for rest in entries(width - 1, value, budget - value):
            yield (value,) + rest


def rows(budget, odd):
    for width in range(1 if odd else 2, budget + 1, 2):
        yield from entries(width, 0, budget - width)


def blocks(count, budget, minimum=()):
    if not count:
        yield ()
        return
    for row in rows(budget - 2 * (count - 1), False):
        if row >= minimum:
            for rest in blocks(count - 1, budget - len(row) - sum(row), row):
                yield (row,) + rest


def small(leaves):
    budget = 18 - 5
    for pivot in rows(budget - 2 * (4 - leaves), True):
        for block in blocks(4 - leaves, budget - len(pivot) - sum(pivot)):
            tree = block + ((),) * leaves + (pivot,)
            if sum(map(any, tree)) >= 2:
                yield tree


def mixed(leaves, degree, count):
    rng = random.Random(620123 + 100 * leaves + degree)

    def row(odd):
        width = 2 * rng.randint(1, 4) - odd
        if rng.randrange(6) == 0:
            return [0] * width
        return [0 if rng.randrange(10) < 3 else rng.randint(1, 3) for _ in range(width)]

    while count:
        tree = [row(False) for _ in range(4 - leaves)] + [row(True) for _ in range(degree - 4)]
        values = {value for branch in tree for value in branch}
        if sum(map(any, tree)) < 2 or 2 not in values or not {1, 3} & values:
            continue
        if not leaves and 0 not in values:
            continue
        tree.extend([] for _ in range(leaves))
        rng.shuffle(tree)
        yield tree
        count -= 1


def run(name, cases):
    hits = total = 0
    for tree in cases:
        rule, edges = solver.build(tree)
        if edges is not None:
            check(tree, edges)
            hits += 1
        elif rule != 'miss':
            raise AssertionError((tree, rule))
        total += 1
    print(f'{name}: {hits}/{total}', flush=True)
    return hits, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='Run all 8,000 seeded cases instead of a sample')
    args = parser.parse_args()
    results = []
    for leaves in range(4):
        result = run(f'small{leaves}', small(leaves))
        if result != ((23, 32), (155, 215), (552, 692), (420, 620))[leaves]:
            raise AssertionError((leaves, result))
        results.append(result)
        for degree in ((5, 7, 9, 11) if args.full else (7, 9, 11)):
            cases = mixed(leaves, degree, 500 if args.full else 20)
            results.append(run(f'r{leaves}_d{degree}', cases))
    hits, total = map(sum, zip(*results))
    if args.full and (hits, total) != (7762, 9559):
        raise AssertionError((hits, total))
    print(f'Independently verified {hits}/{total}; {total-hits} misses')


if __name__ == '__main__':
    main()
