"""Independent graph checks for the unbounded odd-degree constructions.

The finite suites here test the executable, while the Lean theorems quantify
over arbitrary row counts, star sizes and center leaves.
"""

from __future__ import annotations

from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from adversarial_generator import build_diameter6_edges
from check_superdock62_return import check
from export_odd_degree import OUTPUT, SWITCH_OUTPUT, generate, switches
from verify_graceful import verify_graceful_labeling
from proofs import extended_labeling as ext
from proofs.odd_degree import Plan, Row, construct
from proofs.odd_degree_rules import RULES, SWITCHES


def require(ok, tag):
    if not ok:
        raise AssertionError(tag)


def inflate(o, e, seed=0):
    odds = tuple(1 + 2 * ((n + seed) % 4) for n in range(o))
    evens = tuple(2 + 2 * ((n + seed) % 3) for n in range(e))
    stars = odds + evens
    return stars[::2] + stars[1::2][::-1]


def sample(shape, grow):
    o, e = map(int, shape)
    return Row.make(inflate(o + 2 * grow, e + 4 * grow, grow))


def force_entry(plan, shifted):
    if shifted:
        # Two even pivots change the entrance without altering the last rows.
        plan.odd_pair(Row.make((2,)), Row.make((4,)))
    require(plan.shifted == bool(shifted), "prefix")


def validate_plan(p):
    check([r.stars for r in p.rows] + [()] * p.restore, p.edges())


def every_rule():
    require(OUTPUT.read_text(encoding="utf-8") == generate(), OUTPUT.name)
    require(SWITCH_OUTPUT.read_text(encoding="utf-8") == switches(), SWITCH_OUTPUT.name)
    total = 0
    for (a, b), group in RULES.items():
        for j, rule in enumerate(group):
            if rule is None:
                continue
            for grow in (0, 1, 4):
                p = Plan(restore=grow)
                force_entry(p, j // 2)
                pivot = 1 + j % 2
                p.tail(Row.make((pivot,)), sample(a, grow), sample(b, grow), rule, pivot, ())
                validate_plan(p)
                total += 1
    require(total == 124 * 3, total)
    print("symbolic tails", total)
    count = 0
    for sig, i, j in SWITCHES:
        for grow in (0, 1, 4):
            p = Plan(restore=grow)
            force_entry(p, i)
            rows = [sample(sig[n:n+2], grow if n else 0) for n in range(0, 8, 2)]
            p.switch(rows, j)
            require(p.shifted == bool(j), (sig, i, j))
            require(p.last_three(Row.make((1,)), sample("13", grow), sample("02", 0)), sig)
            validate_plan(p)
            count += 1
    require(count == 24 * 3, count)
    print("four-row switches", count)


def graph_suite():
    evens = [(o, e) for o, e in product(range(8), repeat=2) if o + e and (o+e)%2 == 0]
    odds = [(o, e) for o, e in product(range(5), repeat=2) if (o+e)%2 == 1]
    pairs = 0
    for a, b in multisets(evens, 2):
        wide = any(o and e and o+e >= 4 for o, e in (a, b))
        cross = a[0]%2 != b[0]%2 and (b if a[0]%2 else a)[1] >= 2
        if not (wide or cross):
            continue
        for odd in odds:
            rows = [inflate(*b), inflate(*odd), inflate(*a)] + [()] * (pairs % 5)
            check(rows, construct(iter(rows)))
            pairs += 1
    print("two even rows", pairs)
    multi = 0
    atoms = [(2, 0), (0, 2), (0, 4), (1, 1), (1, 3), (2, 2)]
    for n in (6, 10, 14):
        for signature in multisets(atoms, n):
            if (1, 3) not in signature and (2, 2) not in signature:
                continue
            for odd in ((1, 0), (0, 1), (1, 2), (2, 3)):
                rows = [inflate(*s, k) for k, s in enumerate(signature)]
                rows.extend((inflate(*odd), (3,), (1, 2, 2), (2,), (8,)))
                # Vary the first occurrence of the reserved wide row.
                if multi % 2:
                    rows.reverse()
                rows[multi % n:multi % n] = [()] * (multi % 4)
                check(rows, construct(rows))
                multi += 1
    print("six, ten or fourteen even rows", multi)
    for n in (1, 2, 7, 43, 317):
        rows = [(1, 1), (2, 2), (1, 2), (2, 4, 6, 8)] * n
        rows += [(1, 1, 1, 2), (1, 1)] + [(1,), (2,)] * (n+1)
        rows += [(1,) * (2*n+1)] + [()] * n
        check(rows, construct(rows))
    huge = [(1, 1), (1, 2, 2, 2), (1,)*12001, (1, 30000, 3), (2, 2, 4999)]
    edges = construct(huge)
    check(huge, edges)
    print("unbounded-parameter stress", 6, "largest edge count", len(edges))
    for rows in ([], [()], [(1,), (1, 1)], [(1,), (0, 2), (1, 1, 1, 2)],
                 [(1,), (-1, 2), (1, 1, 1, 2)], [(1,), (False, 2), (1, 1, 1, 2)]):
        require(construct(rows) is None, rows)


def new_scope():
    # The earlier dispatcher returned None for this 62-edge tree.
    rows = [(1, 1), (1,)*7, (1,)*7, (1, 2, 2), (1,)*7 + (2,)]
    edges = build_diameter6_edges(0, [], [(0, r) for r in rows])
    for es in (edges, tuple((f"v{b}", f"v{a}") for a, b in reversed(edges))):
        name = ext.classify_theorem_case(es)
        require(name == "odddegree_wide_4t2", name)
        lab = ext.construct_graceful_labeling(es)
        require(lab[ext._parse(es)[0][0]] == 0, lab)
        require(verify_graceful_labeling(es, lab, expected_diameter=6).valid, lab)
        mapped = [(lab[u], lab[v]) for u, v in es]
        require(verify_graceful_labeling(es, expected_diameter=6, labeled_edges_output=mapped).valid, lab)
    print("dispatcher", name, len(edges), "edges, original and renamed vertices")


if __name__ == "__main__":
    every_rule()
    new_scope()
    graph_suite()
    print("PASS")

