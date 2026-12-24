"""Audit the one-leaf reduction, including real repeated and unbalanced rows."""

from collections import Counter
from itertools import combinations_with_replacement as multisets
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import force_entry, inflate, require, validate_plan
from check_odd_degree_tails import order, read
from check_superdock62_return import check
from adversarial_generator import build_diameter6_edges
from verify_graceful import verify_graceful_labeling
from proofs import extended_labeling as ext
from proofs.odd_degree import Plan, Row
from proofs.odd_degree_tails import finish, rules
from proofs.superdock62_one import CERTIFICATE, construct


def cover(table):
    """Derive the root alphabets from the two period lengths."""
    evens = [(o, e, 3) for o in range(2) for e in range(4)
             if o+e and (o+e) % 2 == 0] + [(2, 0, 3), (0, 4, 3)]
    odds = [(o, e, 3) for o in range(2) for e in range(4) if (o+e) % 2 == 1]
    stack = []
    for left in multisets(evens, 3):
        for right in multisets(odds, 3):
            rows = ((0, 0, 0),)+left+right
            stack.append((0, rows))
            if any(s[1] for s in rows):
                stack.append((1, rows))
            else:
                # Take four actual even stars from the first suitable row.
                for j in (1, 4):
                    stack.append((1, rows[:j]+((rows[j][0], 4, 3),)+rows[j+1:]))
    roots = Counter(i for i, _ in stack)
    require(roots == {0: 700, 1: 701}, roots)
    seen, leaves, nodes = set(), Counter(), Counter()
    while stack:
        i, rows = stack.pop()
        rows = tuple(sorted(rows, key=order))
        if (i, rows) in seen:
            continue
        seen.add((i, rows))
        k = table[i, rows]
        if k is None:
            leaves[i] += 1
            continue
        nodes[i] += 1
        require(1 <= k < len(rows), (rows, k))
        o, e, flag = rows[k]
        require(flag == 3, (rows, k))
        for new in ((o, e, 0), (o+2, e, 3), (o, e+4, 2)):
            stack.append((i, rows[:k]+(new,)+rows[k+1:]))
    require(set(table) == seen, "unreachable nodes")
    require(nodes == {0: 1, 1: 8} and leaves == {0: 702, 1: 717}, (nodes, leaves))
    print("roots", dict(roots), "splits", dict(nodes), "leaves", dict(leaves))


def concrete():
    tiles, table = rules(CERTIFICATE)
    count = 0
    for (entry, _), action in table.items():
        if isinstance(action, int):
            continue
        for growth in (0, 1, 5):
            p = Plan()
            force_entry(p, entry)
            rows = [Row.make(inflate(o+2*growth*(f&1), e+2*growth*(f&2), j+growth))
                    for j, (o, e, f) in enumerate(action.rows)]
            finish(p, rows, action, tiles=tiles)
            validate_plan(p)
            count += 1
    print("forced endings", count)
    count = 0
    even = [(2, 0), (0, 2), (0, 4), (1, 1), (1, 3), (2, 4), (4, 0)]
    odd = [(0, 1), (0, 3), (1, 0), (1, 2), (1, 4), (3, 0)]
    for es in multisets(even, 3):
        for os in multisets(odd, 3):
            for prefix in ([], [(2,)]*2, [(1,)]*4+[(2, 4, 5)]*6):
                rows = prefix+[inflate(*q, j) for j, q in enumerate(es+os)]
                rows.insert(count % (1+len(rows)), ())
                if count % 2:
                    rows.reverse()
                check(rows, construct(iter(rows)))
                count += 1
    print("public constructor", count)
    for p in (0, 2, 200, 2000):
        for b in ((1,)*1001, (2,)*1001, (1, 2, 4, 8, 20000)):
            rows = [()]*7+[(1, 1)]*2+[(1, 1, 2, 2, 2, 2)]+[(1,)]*2+[b]+[(2,)]*p
            check(rows, construct(rows))
    print("unbalanced profiles and extra leaves", 12)
    core = [(1, 1)]*3+[(1,)]*3
    for rows in (core, core+[(), (0,), (0,)], core+[(), (0, 0)], core+[(), (1,)],
                 core+[(), (2, 2)], core+[(), (True,), (2,)], core[:-2]+[()]):
        require(construct(rows) is None, rows)


def dispatcher():
    example = [(2,)*4, (1,)*4, (1,)*4, (2,), (2,), (2,)]
    edges = build_diameter6_edges(1, [], [(0, row) for row in example])
    for es in (edges, tuple((f"v{b}", f"v{a}") for a, b in reversed(edges))):
        name = ext.classify_theorem_case(es)
        require(name == "sd62one_three_even_rows", name)
        labels = ext.construct_graceful_labeling(es)
        require(labels[ext._parse(es)[0][0]] == 0, labels)
        require(verify_graceful_labeling(es, labels, expected_diameter=6).valid, labels)
        check(example+[()], [(labels[a], labels[b]) for a, b in es])
    print("dispatcher", name, len(edges), "edges, original and renamed vertices")


if __name__ == "__main__":
    data, ntiles = read(CERTIFICATE)
    require(ntiles == 23, ntiles)
    print("payment tiles", ntiles)
    cover(data)
    concrete()
    dispatcher()
    print("PASS")

