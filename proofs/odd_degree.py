"""Constructive odd deep degree results, with arbitrary peeled center leaves.

Rows list positive star sizes. An empty row denotes one center leaf.
Use construct(rows) for the 4t+2 case and even_rows(rows) for all even
counts of even-length rows with odd deep degree at least five.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from typing import Iterable

if __package__:
    from . import odd_degree_tails
    from .odd_degree_rules import RULES, SWITCHES, parse
    from .superdock62_two_lane import owners, realize, turn
else:
    import odd_degree_tails
    from odd_degree_rules import RULES, SWITCHES, parse
    from superdock62_two_lane import owners, realize, turn


@dataclass(frozen=True)
class Row:
    stars: tuple[int, ...]
    odds: tuple[int, ...]
    evens: tuple[int, ...]

    @classmethod
    def make(cls, row):
        return cls(row, tuple(x for x in row if x % 2), tuple(x for x in row if not x % 2))

    @property
    def color(self) -> str:
        if len(self.odds) % 2:
            return "Z"
        return "Y" if self.evens else "X"

    @property
    def wide(self) -> bool:
        return len(self.stars) >= 4 and bool(self.odds and self.evens)

    def shape(self, wide=False) -> str:
        """A representative modulo two odd stars and four even ones."""
        o, e = len(self.odds), len(self.evens)
        if o % 2:
            if e % 4 == 3:
                return "13"
            if wide:
                return "31" if o >= 3 else "15"
            return "11"
        if not e:
            return "20"
        return ("2" if wide else "0") + ("2" if e % 4 else "4")

    def tip(self):
        """One pivot and a sequence of same-parity pairs, for an odd row."""
        if len(self.odds) % 2:
            return self.odds[0], self.odds[1:] + self.evens
        return self.evens[0], self.odds + self.evens[1:]

    def duo(self, tips: str):
        """Two distinguished entries, with a payable even-length body."""
        i = j = 0
        chosen = []
        for s in tips:
            chosen.append(self.odds[i] if s == "1" else self.evens[j])
            i += s == "1"
            j += s == "2"
        return self.odds[i:] + self.evens[j:], *chosen

    def expand(self, *parts: str):
        """One tuple per symbol, preserving the neutral slot even when empty."""
        full = "".join(parts)
        a, b = full.count("1"), full.count("2")
        if (full.count("0") != 1 or a > len(self.odds) or b > len(self.evens)
                or (len(self.odds)-a) % 2 or (len(self.evens)-b) % 4):
            raise ValueError((self.stars, full))
        odd, even = iter(self.odds), iter(self.evens)
        left = self.odds[a:] + self.evens[b:]
        chunks = {"0": lambda: left, "1": lambda: (next(odd),), "2": lambda: (next(even),)}
        return [tuple(chunks[ch]() for ch in p) for p in parts]


def _code(x: int) -> str:
    return "1" if x % 2 else "2"


def _width(group) -> int:
    return sum(map(len, group))


# Relative to the first rank in a tile, with the high column read first.
# A step on a line can absorb any additional even number of leaves.
_PATH = {
    (False, "o"): "R", (False, "ee"): "RUDR", (True, "ee"): "URLU",
    (True, "oo"): "UR", (False, "eoooe"): "RRULURR", (True, "oeooe"): "URULURR",
    (False, "e"): "RL", (True, "eo"): "URL", (False, "eee"): "RURLDR",
    (True, "oeooo"): "URULUR",
}


@dataclass
class Plan:
    restore: int = 0
    rows: list[Row] = field(default_factory=list)
    first: list[str] = field(default_factory=list)
    values: list[int] = field(default_factory=list)
    second: list[str] = field(default_factory=list)
    shifted: bool = False
    vertical: bool = False
    direct: list[int] = field(default_factory=list)

    def _pay(self, name, entries):
        path = _PATH[self.shifted, name]
        self.second.append(turn(path) if len(self.values) % 2 else path)
        self.values.extend(entries)
        if name == "ee":
            self.shifted = not self.shifted
        elif name == "oeooe":
            self.shifted = False

    def pairs(self, entries):
        if len(entries) % 2:
            raise ValueError("unpaired body")
        for a, b in zip(entries[::2], entries[1::2]):
            if (a - b) % 2:
                raise ValueError("mixed pair")
            if not a % 2:
                self._pay("ee", (a, b))
            elif self.shifted:
                self._pay("oo", (a, b))
            else:
                self._pay("o", (a,))
                self._pay("o", (b,))

    def symbolic(self, word, chunks):
        index = 0
        for name in parse(self.shifted, word):
            if name == "nil":
                break
            if name == "pad":
                self.pairs(chunks[index])
                index += 1
                continue
            end = index + len(name)
            self._pay(name, (chunk[0] for chunk in chunks[index:end]))
            index = end
        if index != len(chunks):
            raise ValueError("unpaid symbols")

    def odd_pair(self, a: Row, b: Row):
        x, left = a.tip()
        y, right = b.tip()
        self.rows.extend((a, b))
        self.first.append("RL" * (len(left)//2) + "RU" + "UD" * (len(right)//2))
        self.pairs(left)
        self.pairs((y, x))
        self.pairs(right)

    def quad(self, group: list[Row], pattern: str):
        """The triangle and four-cycle of OddDegreeColors.lean."""
        a, b, c, d = group
        self.rows.extend(group)
        if pattern == "ZZZZ":
            left, x, xx = a.duo("21")
            mid, y, yy = b.duo("21")
            across, z, zz = c.duo("12")
            right, t, tt = d.duo("12")
            self.first.append("RL" * (len(left)//2) + "RU" + "UD" * (len(mid)//2)
                              + "RL" * (len(across)//2) + "DRURLU" + "UD" * (len(right)//2))
            for part in (left, (y, x), mid, across, (t, yy, z, xx, tt, zz), right):
                self.pairs(part)
            return
        tip = "1" if pattern[-1] == "X" else "2"
        other = ("2" if tip == "1" else "1") if pattern[0] == "Z" else tip
        left, x, xx = a.duo(tip + other)
        mid = b.odds + b.evens
        across, z, zz = c.duo(other + tip)
        right, t, tt = d.duo(tip + tip)
        self.first.append("RL" * (len(left)//2) + "RRUL" + "RL" * (len(across)//2)
                          + "UD" * (len(mid)//2) + "RU" + "UD" * (len(right)//2))
        for part in (left, (t, x, z, xx), across, mid, (tt, zz), right):
            self.pairs(part)

    def switch(self, group: list[Row], target: bool):
        group = group[:2] + sorted(group[2:], key=Row.shape)
        sig = "".join(row.shape() for row in group)
        rule = SWITCHES[sig, self.shifted, target]
        a, b, c, d = (group[k] for k in rule.order)
        self.rows.extend((a, b, c, d))
        if rule.path == "C":
            u, v, w, z = rule.parts
            left, (x, xx) = a.expand(u, rule.tips[:2])
            mid, (y, yy) = b.expand(v, rule.tips[2:4])
            across, (s, ss) = c.expand(w, rule.tips[4:6])
            right, (t, tt) = d.expand(z, rule.tips[6:])
            self.first.append("RL" * (_width(left)//2) + "RU" + "UD" * (_width(mid)//2)
                              + "RL" * (_width(across)//2) + "DRURLU" + "UD" * (_width(right)//2))
            chunks = left + (y, x) + mid + across + (t, yy, s, xx, tt, ss) + right
        else:
            u, v, w, r, z = rule.parts
            left, (x, xx) = a.expand(u, rule.tips[:2])
            before, after = b.expand(v, r)
            across, (s, ss) = c.expand(w, rule.tips[2:4])
            right, (t, tt) = d.expand(z, rule.tips[4:])
            self.first.append("RL" * (_width(left)//2) + "RRUL" + "UD" * (_width(before)//2)
                              + "RL" * (_width(across)//2) + "UD" * (_width(after)//2)
                              + "RU" + "UD" * (_width(right)//2))
            chunks = left + (t, x, s, xx) + before + across + after + (tt, ss) + right
        self.symbolic(rule.word(), chunks)
        if self.shifted != target:
            raise ValueError("switch exit")

    def last_three(self, a: Row, b: Row, c: Row, switch=None):
        pivot, body = a.tip()
        if b.wide:
            key = b.shape(True), c.shape()
        else:
            key = b.shape(), c.shape()
        if key not in RULES:
            b, c = c, b
            key = key[::-1]
        index = int(not pivot % 2)
        if switch:
            want = RULES[key][index] is None
            self.switch(switch, want ^ bool(sum(x % 2 == 0 for x in body) // 2 % 2))
        self.pairs(body)
        rule = RULES[key][2 * self.shifted + index]
        if rule is None:
            return False
        self.tail(a, b, c, rule, pivot, body)
        return True

    def tail(self, a, b, c, rule, pivot, body):
        if rule.swap:
            b, c = c, b
        self.rows.extend((a, b, c))
        (q,), v, z = b.expand(rule.q, rule.v, rule.z)
        u, w = c.expand(rule.u, rule.w)
        self.first.append("RL" * (len(body)//2) + "RU" + "RL" * (_width(u)//2)
                          + "UD" * (_width(v)//2) + "RL" * (_width(w)//2)
                          + "UD" * (_width(z)//2) + "U")
        self.symbolic(rule.word(_code(pivot)), (q, (pivot,)) + u + v + w + z)

    def edges(self):
        first = "".join(self.first)
        ranks = owners(first, self.vertical) + self.direct
        used = Counter(zip(ranks, self.values))
        required = Counter((rank, x) for rank, row in enumerate(self.rows) for x in row.stars)
        if len(ranks) != len(self.values) or used != required:
            raise ValueError("first walk does not realize its rows")
        return realize([r.stars for r in self.rows], self.restore, first, self.vertical,
                       self.values, "".join(self.second), direct=self.direct)


_PATTERNS = ("XXXX", "XYXX", "YXYY", "YYYY", "ZXZX", "ZYZX", "ZYZY", "ZZZZ")


def plan(rows: Iterable[Iterable[int]]) -> Plan | None:
    """Build a two-lane construction or return None outside the available cases."""
    p = Plan()
    odd = [[], []]
    even = []
    for source in rows:
        values = tuple(source)
        if not values:
            p.restore += 1
            continue
        if any(type(x) is not int or x <= 0 for x in values):
            return None
        r = Row.make(values)
        if len(values) % 2:
            odd[len(r.odds) % 2].append(r)
        else:
            even.append(r)
    if len(even) % 4 != 2 or (len(odd[0]) + len(odd[1])) % 2 != 1:
        return None
    if len(even) + len(odd[0]) + len(odd[1]) >= 5 and not any(r.wide for r in even):
        return odd_degree_tails.reduce(p, even, odd, _PATTERNS)
    for group in odd:
        while len(group) >= 2:
            p.odd_pair(group.pop(), group.pop())
    last = (odd[0] or odd[1])[0]
    pos = next((i for i, r in enumerate(even) if r.wide), 0)
    keep = even.pop(pos)
    bins = {color: [] for color in "XYZ"}
    for r in even:
        bins[r.color].append(r)

    def take(pattern):
        return [bins[color].pop() for color in pattern]

    for _ in range(len(even)//4):
        pattern = next((s for s in _PATTERNS
                        if all(len(bins[c]) >= s.count(c) for c in bins)), None)
        if pattern is None:
            a, x, b, y, z = take("XXYYZ")
            if keep.color == "Z":
                ok = p.last_three(last, x, y, [a, b, keep, z])
            elif keep.wide:
                p.quad([keep, b, a, x], "XYXX")
                ok = p.last_three(last, y, z)
            else:
                return None
            return p if ok else None
        p.quad(take(pattern), pattern)
    other = next(group.pop() for group in bins.values() if group)
    return p if p.last_three(last, keep, other) else None


def construct(rows: Iterable[Iterable[int]]) -> list[tuple[int, int]] | None:
    """Return (parent label, child label) edges, with center label 0."""
    result = plan(rows)
    return result.edges() if result else None


def even_rows(rows: Iterable[Iterable[int]]) -> list[tuple[int, int]] | None:
    """The combined Lean theorem OddDegree.even_rows, with center zero.

    The input includes one empty tuple for each direct leaf of the center.
    """
    deep = []
    leaves = 0
    for row in rows:
        r = tuple(row)
        if not r:
            leaves += 1
        elif any(type(v) is not int or v <= 0 for v in r):
            return None
        else:
            deep.append(r)
    even = sum(len(row) % 2 == 0 for row in deep)
    if len(deep) < 5 or len(deep) % 2 == 0 or even % 2:
        return None
    if even % 4 == 2:
        result = plan(deep)
        if result is None:
            raise ValueError("incomplete odd degree table")
        result.restore = leaves
        return result.edges()
    if __package__:
        from . import odd_arms, superdock62_ext
    else:
        import odd_arms, superdock62_ext
    if even:
        graph, center = superdock62_ext.build(superdock62_ext.select(deep, leaves))
    else:
        graph, center = odd_arms.build(deep)
        first = len(graph)
        for v in range(first, first + leaves):
            graph[v] = {center}
            graph[center].add(v)
    if center != 0:
        raise ValueError("expected the center label zero")
    # Return parent-to-child edges for all three cases.
    edges = []
    level = [(-1, center)]
    for _ in range(3):
        level = [(u, v) for parent, u in level for v in sorted(graph[u]) if v != parent]
        edges.extend(level)
    return edges


def select(branches, restore):
    result = plan(branches)
    if result is None:
        return None
    result.restore += restore
    name = "wide_4t2" if any(r.wide and not len(r.stars) % 2 for r in result.rows) else "paid_4t2"
    return ("full_4t2" if result.direct else name), result


def build(selection):
    _, result = selection
    edges = result.edges()
    graph = {i: set() for i in range(len(edges) + 1)}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    return graph, 0

