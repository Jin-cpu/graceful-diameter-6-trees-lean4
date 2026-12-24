"""Exhaustive symbolic certificate audit and concrete checks for the odd degree tails."""

from __future__ import annotations

from collections import Counter
from itertools import combinations_with_replacement as multisets
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check_odd_degree import force_entry, inflate, require, validate_plan
from check_superdock62_return import check
from proofs.odd_degree import Row, Plan, construct, even_rows
from proofs import extended_labeling as ext
from adversarial_generator import build_diameter6_edges
from verify_graceful import verify_graceful_labeling
from proofs.odd_degree_tails import CERTIFICATE, finish, rules


def tile(key, exit_code, path):
    """Use the vertical first line, with (0,0) as the normal entrance."""
    entry, word = int(key[0]), key[1:]
    require(entry in (0, 1) and word and set(word) <= set("12"), key)
    require(exit_code in (0, 1, 2) and set(path) <= set("UDRL"), path)
    x, y = -entry, entry
    charged = Counter()
    for step in path:
        charged[2*x if step in "UD" else 2*y-1] += 1
        x += (step == "R") - (step == "L")
        y += (step == "U") - (step == "D")
    require(charged == Counter(dict(enumerate(map(int, word)))), (key, path, charged))
    t, odd = divmod(len(word), 2)
    normal = t, t+odd
    shifted = (t+1, t) if odd else (t-1, t+1)
    require(exit_code == 2 or (x, y) == (normal, shifted)[exit_code], key)


def order(row):
    return (row[0]+row[1]) % 2, row


def verify_tail(entry, rows, vertical, owners, steps, tiles, used):
    word = ""
    for c in steps:
        require(entry in (0, 1), steps)
        if c == "-":
            word += "0"
        else:
            incoming = entry
            k, entry = tiles[c]
            used.add(c)
            require(int(k[0]) == incoming, (steps, c))
            word += k[1:]
    require(len(word) == len(owners), (word, owners))
    require(vertical in (0, 1), vertical)
    n = len(rows)
    low = high = 0
    small, large = set(), set()
    inventory = [Counter() for _ in rows]
    for j, s in zip(map(int, owners), word):
        require(0 <= j < n, j)
        inventory[j][s] += 1
        if s == "0":
            # Both ends must already be consecutive. Inserting one pair
            # advances each end once and translates the two later lists.
            b = len(small)
            require(small == set(range(1, b+1)), (owners, word, small))
            require(large == set(range(1, len(large)+1)), (owners, word, large))
            require(j in (2*(high-b), 2*(low-b)-1), (owners, word, j))
            continue
        if (low+high) % 2 != vertical:
            low += 1
            (small if j % 2 else large).add(low - (j+1)//2 if j % 2 else low+j//2)
        else:
            high += 1
            (large if j % 2 else small).add(high + (j+1)//2 if j % 2 else high-j//2)
    require(low+high == len(small)+len(large), (owners, word))
    require(low-high == 2*vertical-1, owners)
    require(small == set(range(1, (low+high-n)//2+1)), small)
    require(large == set(range(1, (low+high+n)//2+1)), large)
    for counts, (o, e, flag) in zip(inventory, rows):
        require(counts == Counter({"0": int(flag != 0), "1": o, "2": e}), (counts, rows))


def read(certificate=CERTIFICATE):
    tiles, table, used = {}, {}, set()
    for line in certificate.read_text(encoding="ascii").splitlines():
        kind, key, data, i, *args = line.split()
        if kind == "tile":
            require(key not in tiles and len(args) == 1 and key != "-", line)
            tile(data, int(i), args[0])
            tiles[key] = data, int(i)
            continue
        require(len(data) % 3 == 0 and key in ("0", "1"), line)
        rows = tuple(tuple(map(int, data[j:j+3])) for j in range(0, len(data), 3))
        canonical = tuple(sorted(rows, key=order))
        index = int(key), canonical
        require(index not in table, index)
        if kind == "tail":
            require(len(args) == 2, line)
            verify_tail(int(key), rows, int(i), *args, tiles, used)
            table[index] = None
        else:
            require(kind == "split" and rows == canonical and not args, line)
            table[index] = int(i)
    require(set(tiles) == used, "unused tile")
    return table, len(tiles)


def cover(table):
    """Prove that the symbolic cones at every node include its root class."""
    x, y, z, mixed = (2, 0, 1), (0, 2, 2), (0, 4, 2), (1, 1, 0)
    a, b, c, d = (1, 0, 3), (1, 2, 3), (0, 1, 3), (0, 3, 3)
    seen = set()
    leaves = Counter()
    roots = Counter()
    stack = []
    for n, ne in ((5, 2), (7, 6)):
        for even in multisets((x, y, z, mixed), ne):
            for odd in multisets((a, b, c, d), n-ne):
                for entry in (0, 1):
                    suffix = odd
                    if entry and even == (x,)*ne:
                        if n == 7:
                            continue
                        if odd == (a, a, a):
                            suffix = (a, a, (1, 4, 3))
                    roots[n, entry] += 1
                    stack.append((entry, even+suffix))
    while stack:
        state, rows = stack.pop()
        rows = tuple(sorted(rows, key=order))
        key = state, rows
        if key in seen:
            continue
        seen.add(key)
        j = table[key]
        if j is None:
            leaves[len(rows), state] += 1
            continue
        require(0 <= j < len(rows), key)
        o, e, flag = rows[j]
        require(flag in (1, 2, 3), key)
        children = [(o, e, 0)]
        if flag & 1:
            children.append((o+2, e, flag))
        if flag & 2:
            children.append((o, e+4, 2))
        for child in children:
            stack.append((state, rows[:j] + (child,) + rows[j+1:]))
    require(set(table) == seen, "unreachable certificate nodes")
    require(sum(roots.values()) == 1068 and sum(leaves.values()) == 1173, (roots, leaves))
    print("root classes", sorted(roots.items()), "split nodes", len(seen)-sum(leaves.values()))
    print("rules", sorted(leaves.items()))


def samples():
    count = 0
    _, table = rules()
    for (entry, _), action in table.items():
        if type(action) is int:
            continue
        for growth in (0, 1, 4):
            p = Plan(restore=growth)
            force_entry(p, entry)
            rows = [Row.make(inflate(o+2*growth*(f&1), e+2*growth*(f&2), growth+j))
                    for j, (o, e, f) in enumerate(action.rows)]
            finish(p, rows, action)
            validate_plan(p)
            count += 1
    print("forced tails with variable star counts", count)
    count = 0
    for n in (2, 6, 10, 14):
        for even in multisets(((2, 0), (0, 2), (0, 4), (1, 1)), n):
            for odd in ((1, 0), (0, 1), (0, 3), (1, 2), (1, 4)):
                for q in (1, 3, 5, 9):
                    if n+q == 3:
                        continue
                    rows = [inflate(o, e, j) for j, (o, e) in enumerate(even)]
                    rows += [inflate(*odd)] + [(1,)] * (q-1)
                    if count % 2:
                        rows.reverse()
                    rows += [()] * (count % 3)
                    check(rows, construct(rows))
                    count += 1
    print("prefix and tail combinations", count)
    for n in (1, 9, 230):
        for odd in ([(1, 2, 4)], [(1,)] * (n*2+1), [(1,), (2,), (3,) * 801]):
            rows = [(1,) * (2+2*n), (3, 4)] + [(2, 4), (1, 1), (1, 2), (2, 6)] * n
            rows += odd + [()] * 17
            check(rows, construct(rows))
    print("long prefixes", 9)


def combined():
    num = 0
    for n in (5, 7, 9, 11, 15, 39):
        for even in range(0, n, 2):
            for shift in range(6):
                rows = [inflate(2-2*(j % 2), 2*(j % 2)+4*((shift+j) % 3), j)
                        for j in range(even)]
                rows += [inflate(j % 4, 5-j % 4, shift) for j in range(n-even)]
                rows.extend([()] * shift)
                edges = even_rows(iter(rows))
                check(rows, edges)
                require(len({v for u, v in edges}) == len(edges), "orientation")
                num += 1
    for rows in ([(1,)]*3, [(1,)]*6, [(1,)]*4+[(1, 1)], [(1,)]*4+[(1, 0, 2)]):
        require(even_rows(rows) is None, rows)
    print("combined construction", num)
    rows = [(1, 1), (1,)*4, (2,), (2, 2, 2), (1, 1, 1, 1, 2)]
    edges = build_diameter6_edges(0, [], [(0, r) for r in rows])
    for es in (edges, tuple((f"v{b}", f"v{a}") for a, b in reversed(edges))):
        name = ext.classify_theorem_case(es)
        require(name == "odddegree_full_4t2", name)
        lab = ext.construct_graceful_labeling(es)
        require(lab[ext._parse(es)[0][0]] == 0, lab)
        require(verify_graceful_labeling(es, lab, expected_diameter=6).valid, lab)
        mapped = [(lab[u], lab[v]) for u, v in es]
        require(verify_graceful_labeling(es, expected_diameter=6, labeled_edges_output=mapped).valid, lab)
    print("dispatcher", name, len(edges), "edges, original and renamed vertices")


if __name__ == "__main__":
    data, ntiles = read()
    print("payment tiles", ntiles)
    cover(data)
    samples()
    combined()
    print("PASS")

