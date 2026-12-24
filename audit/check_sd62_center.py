"""Public entry points for the center-zero results on actual trees."""

from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import inflate, require
from check_superdock62_return import check
from check_superdock62_two_lane import small
from adversarial_generator import build_diameter6_edges
from verify_graceful import verify_graceful_labeling
from proofs import extended_labeling as ext
from proofs.superdock62_center import build, construct, positive


def all_positive():
    total = Counter()
    evens = [(2, 0), (0, 2), (0, 4), (1, 1), (1, 3)]
    odds = [(1, 0), (0, 1), (1, 2), (0, 3)]
    for r in range(5):
        for n in (1, 3, 5):
            if r == 4 and n == 1:
                continue
            for es, os in product(multisets(evens, 4-r), multisets(odds, n)):
                seed = total[r]
                rows = [inflate(*q, j+seed) for j, q in enumerate(es+os)]
                if seed % 2:
                    rows.reverse()
                i = seed % (1+len(rows))
                rows[i:i] = [()]*r
                tag, edges = build(map(iter, rows))
                require(tag == "positive", rows)
                check(rows, edges)
                total[r] += 1
        rows = [()]*r+[(1,)*2]*(4-r)+[(2, 4, 1)]*202+[(1, 2, 20000)]
        check(rows, positive(rows))
    print("positive", total.total(), dict(total), "unbalanced", 5)


def zeros():
    usage = Counter()
    for r in range(4):
        for rows in small(r):
            tag, edges = build(rows)
            check(rows, edges)
            usage[tag] += 1
            if any(0 in row for row in rows):
                require(positive(rows) is None, rows)
    require(usage.total() == 1559, usage)
    print("all inputs of degree five up to 18 edges", dict(usage))
    for rows in ([(1, 0, 0), (1, 1, 0), (2, 0, 0)], [(1, 1, 0), (1,), (0,)],
                 [(2, 4, 0), (2,), (0,), (0,)*7, (2,)*15]):
        rows += [()]*4
        check(rows, construct(rows))
    for rows in ([()]*3+[(2, 2), (1,), (2,)], [()]*4+[(2,)],
                 [()]*3+[(1, 1), (0,)], [()]*3+[(1, 1), (True,)],
                 [()]*3+[(2, -1), (2,)], [()]*5+[(1, 1), (3,)]):
        require(build(rows) == ("outside", None), rows)
        require(positive(rows) is None, rows)


def dispatcher():
    examples = [(1, [(1, 1), (1, 1), (2, 2), (2,)*7]),
                (2, [(2,)*4, (2,)*4, (1,)*3]),
                (3, [(1, 1), (1,), (2,)*3, (2,)*7])]
    for r, rows in examples:
        graph = build_diameter6_edges(r, [], [(0, b) for b in rows])
        for edges in (graph, tuple((f"v{b}", f"v{a}") for a, b in reversed(graph))):
            name = ext.classify_theorem_case(edges)
            require(name == "sd62_positive", name)
            labels = ext.construct_graceful_labeling(edges)
            require(labels[ext._parse(edges)[0][0]] == 0, labels)
            require(verify_graceful_labeling(edges, labels, expected_diameter=6).valid, labels)
            check(rows+[()]*r, [(labels[u], labels[v]) for u, v in edges])
        print("dispatcher", name, r, "direct leaves", len(graph), "edges, original and renamed")


if __name__ == "__main__":
    all_positive()
    zeros()
    dispatcher()
    print("PASS")
