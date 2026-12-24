"""Exhaust the reduced three-row theorem. No input-specific witness files."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import check
from audit.check_superdock62_turn import profile
from proofs.superdock62_three import in_range, route, three_edges


def cases():
    # Enumerate independently of in_range. A row has at most 12 active stars.
    options = [(o,e,z) for o in range(13) for e in range(13-o) for z in (0,1,2)
               if (o+e+z) % 2]
    for cs in combinations_with_replacement(options, 3):
        if sum(o+e > 0 for o,e,z in cs) < 2:
            continue
        total = sum(o+e for o,e,z in cs)
        if total <= 12 or max(max(o,e) for o,e,z in cs) <= 3:
            yield cs


def main():
    totals, by_size = Counter(), Counter()
    largest = 0
    for j, cs in enumerate(cases()):
        assert in_range(cs)
        name = route(cs)
        totals[name] += 1
        k = 3+sum(o+e for o,e,z in cs)
        if name == "cut":
            by_size[k] += 1
        # Move a different row to the front on each trial. Vary every
        # positive star independently. Lift positive zero counts as well.
        rows = []
        for i,(o,e,z) in enumerate(cs):
            z1 = z+2*((i+j) % 4) if z else 0
            rows.append(profile(o,e,z1,1+(j+i) % 3))
        assert route([(o,e,row.count(0)) for (o,e,_),row in zip(cs,rows)]) == name
        rows = rows[j % 3:] + rows[:j % 3]
        graph = three_edges(rows)
        assert graph is not None, (cs, name)
        check(rows+[[]]*4, graph)
        largest = max(largest, len(graph))
    print("three rows:", sum(totals.values()), dict(totals))
    print("cut by K:", sorted(by_size.items()), "largest graph:", largest)


def frontier():
    """Measure the five-row gap separately. No totality assertion in this range."""
    from proofs.superdock62_seam import four_leaf_edges
    from proofs.superdock62_return import _insert

    options = [(o,e,z) for o in range(3) for e in range(3) for z in range(4)
               if (o+e+z) % 2]
    total = outside = high = 0
    first = None
    for cs in combinations_with_replacement(options, 5):
        if sum(o+e > 0 for o,e,z in cs) < 2:
            continue
        total += 1
        rows = [profile(*c) for c in cs]
        graph = four_leaf_edges(rows)
        if graph is not None:
            check(rows+[[]]*4, graph)
            continue
        outside += 1
        k = 5+sum(o+e for o,e,z in cs)
        if k > 11:
            high += 1
            size = 9+sum(len(row)+sum(row) for row in rows)
            first = min(first or (size,cs), (size,cs))
    print("five rows:", total, "outside:", outside, "outside with K > 11:", high)
    if first:
        size, cs = first
        rows = [profile(*c) for c in cs]
        data = tuple((tuple(v for v in row if v),row.count(0)) for row in rows)
        graph = _insert(data, 4, 0)
        print("first gap above K=11:", size, cs, "independent cut found:", graph is not None)
        if graph is not None:
            check(rows+[[]]*4, graph)


if __name__ == "__main__":
    if sys.argv[1:] == ["--frontier"]:
        frontier()
    else:
        main()
