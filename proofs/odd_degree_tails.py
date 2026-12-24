"""Finite rules for the five- and seven-row endings of the odd degree proof.

The certificate is a decision tree on the star counts, with a fixed charge
permutation and a list of payment tiles at each leaf. No paths are tried on
the input tree. See audit/check_odd_degree_tails.py for the independent check.
"""

from __future__ import annotations

from functools import lru_cache
from pathlib import Path
from typing import NamedTuple

if __package__:
    from .superdock62_two_lane import turn
else:
    from superdock62_two_lane import turn


CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "odd_degree.txt"
Shape = tuple[int, int, int]


class Tile(NamedTuple):
    entry: int
    word: str
    exit: int
    path: str


class Tail(NamedTuple):
    rows: tuple[Shape, ...]
    vertical: bool
    owners: tuple[int, ...]
    steps: str


def canonical(s: Shape):
    a, b, _ = s
    return (a+b) % 2, s


@lru_cache(maxsize=None)
def rules(certificate=CERTIFICATE):
    tiles, table = {}, {}
    for line in certificate.read_text(encoding="ascii").splitlines():
        kind, code, data, i, *ends = line.split()
        if kind == "tile":
            tiles[code] = Tile(int(data[0]), data[1:], int(i), ends[0])
            continue
        shapes = tuple(tuple(map(int, data[j:j+3])) for j in range(0, len(data), 3))
        key = int(code), tuple(sorted(shapes, key=canonical))
        if key in table:
            raise ValueError(f"repeated case {key}")
        if kind == "split":
            table[key] = int(i)
        elif kind == "tail":
            table[key] = Tail(shapes, bool(int(i)), tuple(map(int, ends[0])), ends[1])
        else:
            raise ValueError(kind)
    return tiles, table


def representative(row) -> Shape:
    """The low two bits allow further pairs of O and quadruples of E."""
    o, e = len(row.odds), len(row.evens)
    if (o+e) % 2:
        return o % 2, e % 4, 3
    if not e:
        return 2, 0, 1
    if not o:
        return 0, e % 4 or 4, 2
    if (o, e) == (1, 1):
        return 1, 1, 0
    raise ValueError("wide row belongs to the three-row construction")


def choose(rows, shifted: bool):
    """Return the last rows in rank order and their rule."""
    shapes = [representative(row) for row in rows]
    if shifted and len(rows) == 5 and all(not e for _, e, _ in shapes):
        # At least one odd-length row actually has positive e = 4k.
        j = next(j for j, row in enumerate(rows) if row.evens)
        shapes[j] = 1, 4, 3
    return lookup(rows, shapes, shifted, rules()[1])


def lookup(rows, shapes, shifted, table):
    """Descend a complete decision tree, keeping the actual row for each occurrence."""
    items = list(zip(shapes, rows, strict=True))
    while True:
        items.sort(key=lambda t: canonical(t[0]))
        current = tuple(t[0] for t in items)
        action = table[int(shifted), current]
        if isinstance(action, Tail):
            by_shape = {s: [] for s in current}
            for s, row in items:
                by_shape[s].append(row)
            return [by_shape[s].pop() for s in action.rows], action
        (o, e, flag), row = items[action]
        if flag & 1 and len(row.odds) > o:
            new = o+2, e, flag
        elif flag & 2 and len(row.evens) > e:
            new = o, e+4, 2
        else:
            new = o, e, 0
        items[action] = new, row


def finish(p, rows, rule: Tail, *, tiles=None):
    """Fill each rank from its own row. On a low-first ending the balanced
    prefix is read with the two members of every equal-parity pair exchanged.
    """
    if tiles is None:
        tiles, _ = rules()
    offset = len(p.rows)
    p.rows.extend(rows)
    p.vertical = rule.vertical
    if rule.vertical:
        p.values[::2], p.values[1::2] = p.values[1::2], p.values[::2]
    spare = [row.odds[o:] + row.evens[e:] for row, (o, e, _) in zip(rows, rule.rows)]
    odd = [iter(row.odds[:o]) for row, (o, _, _) in zip(rows, rule.rows)]
    even = [iter(row.evens[:e]) for row, (_, e, _) in zip(rows, rule.rows)]
    ranks = iter(rule.owners)
    for c in rule.steps:
        if c == "-":
            r = next(ranks)
            p.direct.extend([offset+r] * len(spare[r]))
            p.pairs(spare[r])
            continue
        tile = tiles[c]
        if p.shifted != tile.entry:
            raise ValueError("tile entry")
        p.second.append(tile.path if len(p.values) % 2 else turn(tile.path))
        for s in tile.word:
            r = next(ranks)
            p.direct.append(offset+r)
            p.values.append(next((odd if s == "1" else even)[r]))
        p.shifted = tile.exit == 1
    if next(ranks, None) is not None:
        raise ValueError("owner word has an unread suffix")


def peel_pairs(p, odd, count):
    """Keep an even star in the residual triple whenever one exists."""
    group = next((g for g in odd if any(r.evens for r in g)), odd[1])
    keep = group.pop(next((j for j, r in enumerate(group) if r.evens), 0))
    for _ in range((count-3)//2):
        group = odd[0] if len(odd[0]) >= 2 else odd[1]
        p.odd_pair(group.pop(), group.pop())
    return [keep] + odd[0] + odd[1]


def reduce(p, even, odd, patterns):
    """Preserve a positive even star for the shifted entrance, if needed."""
    count = len(odd[0]) + len(odd[1])
    if count >= 3:
        tail = peel_pairs(p, odd, count)
        stop = 2
    else:
        tail = odd[0] + odd[1]
        stop = 6
    hold = even.pop(next((j for j, r in enumerate(even) if r.evens), 0))
    bins = {c: [] for c in "XYZ"}
    for row in even:
        bins[row.color].append(row)
    for _ in range((len(even)+1-stop)//4):
        pattern = next((s for s in patterns if all(len(bins[c]) >= s.count(c) for c in bins)), None)
        if pattern is None:
            # XXYYZ after reserving one row. Release it, leaving YY or XZ.
            bins[hold.color].append(hold)
            pattern = "ZXZX" if hold.color == "Z" else "YXYY"
            hold = None
        p.quad([bins[c].pop() for c in pattern], pattern)
    if hold is not None:
        tail.append(hold)
    tail.extend(r for group in bins.values() for r in group)
    finish(p, *choose(tail, p.shifted))
    return p

