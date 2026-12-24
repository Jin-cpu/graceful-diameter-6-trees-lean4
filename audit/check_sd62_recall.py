"""Reconstruct the reduction tree and audit the executable one-even-row theorem."""

from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_odd_degree import force_entry, inflate, require, validate_plan
from check_odd_degree_tails import order, read
from check_superdock62_return import check
from proofs.odd_degree import Plan, Row
from proofs.odd_degree_tails import finish, rules
from proofs.superdock62_recall import CERTIFICATE, build, construct


def cover(table):
    """Follow all cone refinements and determine every required entry."""
    plan = {}
    for line in CERTIFICATE.with_suffix(".plan").read_text(encoding="ascii").splitlines():
        word, action = line.split()
        seq = tuple(tuple(map(int, word[k:k+3])) for k in range(0, 12, 3))
        require(len(word) == 12 and seq not in plan, line)
        plan[seq] = action

    even = [(o, e, 3) for o in range(2) for e in range(4) if o+e and not (o+e)%2]
    even += [(2, 0, 3), (0, 4, 3)]
    odd = [(o, e, 3) for o in range(2) for e in range(4) if (o+e)%2]
    stack = [(r,)+three for r in even for three in multisets(odd, 3)]
    require(len(stack) == 100, len(stack))
    returned = [pair for pair in multisets(odd, 2) if sum(s[1] for s in pair)%4 == 2]
    require(len(returned) == 3, returned)
    seen, needed = set(), set()

    def add(state, rows):
        base = tuple(sorted(rows, key=order))
        keep = [(state, ((0, 0, 0),)*r + base) for r in (1, 3)]
        matches = [k for k in keep if k in table]
        require(len(matches) == 1 and table[matches[0]] is None, (state, base))
        needed.add(matches[0])

    sing = (0, 1, 0)
    while stack:
        rows = tuple(sorted(stack.pop(), key=order))
        if rows in seen:
            continue
        seen.add(rows)
        branch = plan[rows]
        if branch == "direct":
            add(0, rows)
            add(1, rows)
        elif branch == "recall":
            add(0, rows)
            for extra in returned:
                add(0, rows+extra)
        elif branch in ("wide", "triple", "oe"):
            tail = {"wide": (0, 5, 2), "triple": (0, 3, 0), "oe": sing}[branch]
            require(rows == ((2, 0, 1), sing, sing, tail), rows)
            if branch != "oe":
                for state in (0, 1):
                    add(state, rows+(sing,)*2)
                if branch == "wide":
                    add(0, rows)
        elif branch == "eo":
            require(rows[0] in ((0, 2, 2), (0, 4, 2)) and rows[1:] == ((1, 0, 0),)*3, rows)
        else:
            j = 0 if branch in ("pure", "dry") else int(branch.removeprefix("split"))
            require(0 <= j < 4, branch)
            o, e, f = rows[j]
            require(f == 3, rows)
            if branch == "pure":
                require(o == 0, rows)
                kids = [(o, e, 2), (o+2, e, 3)]
            elif branch == "dry":
                require((o, e) == (2, 0), rows)
                kids = [(o, e, 1), (o, e+4, 3)]
            else:
                require(branch == f"split{j}", branch)
                kids = [(o, e, 0), (o+2, e, 3), (o, e+4, 2)]
            for child in kids:
                stack.append(rows[:j]+(child,)+rows[j+1:])
    require(set(plan) == seen and len(seen) == 217, set(plan)-seen)
    require(set(table) == needed and len(needed) == 369, set(table)-needed)
    print("reachable nodes", len(seen), dict(Counter(plan.values())), "endings", len(needed))


def concrete():
    tiles, table = rules(CERTIFICATE)
    n = 0
    for (entry, _), action in table.items():
        for t in (0, 1, 7):
            p = Plan(restore=t)
            force_entry(p, entry)
            rows = [Row.make(inflate(o+2*t*(f&1), e+2*t*(f&2), i+t))
                    for i, (o, e, f) in enumerate(action.rows)]
            finish(p, rows, action, tiles=tiles)
            validate_plan(p)
            n += 1
    print("forced endings", n)
    even = [(2, 0), (0, 2), (0, 4), (1, 1), (1, 3)]
    odd = [(1, 0), (0, 1), (0, 3), (1, 2), (1, 4), (3, 0), (0, 5)]
    counts = Counter()
    for length in (3, 5, 7):
        for a, bs in product(even, multisets(odd, length)):
            i = counts.total()
            rows = [inflate(*s, i+j) for j, s in enumerate((a,)+bs)]
            if i%2:
                rows.reverse()
            rows[i%length:i%length] = [()]*(3+i%3)
            tag, edges = build(iter(rows))
            check(rows, edges)
            counts[tag] += 1
    require(set(counts) == {"direct", "recall", "returned", "eo", "wide", "crossed",
                            "triple", "tripleCut", "pinned"}, counts)
    print("profiles", counts.total(), dict(counts))


def cuts():
    total = largest = 0
    for a, h in product((0, 1, 2, 13, 1024), (0, 1, 2, 31, 501)):
        os, es = inflate(2*a+2, 0, h), inflate(0, 2*a+2, h)
        for name, body in (("eo", [es]+[(1,)]*(2*h+2)+[(20001,)]),
                           ("crossed", [os]+[(2,)]*(4*h+2)+[(20000,)]),
                           ("pinned", [os]+[(2,)]*(4*h+4)+[(20000,)]),
                           ("tripleCut", [os, (2,), (20000,), (4, 2, 6)])):
            rows = [()]*(3+a%5)+body[::-1]
            tag, edges = build(rows)
            require(tag == name, (name, tag))
            check(rows, edges)
            largest = max(largest, len(edges))
            total += 1
    print("cuts", total, "largest", largest)
    core = [(1, 1), (2,), (2,), (2,)]
    for rows in (core+[()]*2, core+[()]*3+[(1,)], core+[()]*3+[(0,), (2,)],
                 core+[()]*3+[(2, 2)], [()]*3+[(0, 1), (1,)], [()]*3+[(True, 1), (2,)],
                 [()]*3+[(1,)], [()]*3+[(2, 2), (-1,)]):
        require(construct(rows) is None, rows)
    for b in ((1,), (2,), (3, 2, 2), (2,)*51):
        rows = [(), (2, 2), (), b, ()]
        check(rows, construct(rows))


if __name__ == "__main__":
    data, ntiles = read(CERTIFICATE)
    require(ntiles == 21, ntiles)
    print("payment tiles", ntiles)
    cover(data)
    concrete()
    cuts()
    print("PASS")
