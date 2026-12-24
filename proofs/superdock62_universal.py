"""Deterministic two-phase grid walks for odd rows and four center leaves."""
from dataclasses import dataclass

from . import superdock62_seam as seam
from .superdock62_seam import _turn as turn


def reverse(path):
    return seam._neg(path[::-1])


def stair(rank, size):
    return turn(seam._stair(size), rank)


@dataclass(frozen=True)
class Row:
    odds: tuple
    evens: tuple
    zeros: int

    @classmethod
    def split(cls, row):
        if not row or len(row) % 2 != 1 or any(type(value) is not int or value < 0 for value in row):
            raise ValueError('Expected nonempty odd-length rows of natural numbers')
        return cls(tuple(value for value in row if value % 2),
                   tuple(value for value in row if value and not value % 2), row.count(0))

    @property
    def size(self):
        return len(self.odds) + len(self.evens) + self.zeros

    @property
    def pivot(self):
        return self.odds[0] if len(self.odds) % 2 else self.evens[0] if self.evens else 0

    @property
    def flip(self):
        return (len(self.evens) + len(self.odds) % 2) // 2 % 2


class Plan:
    """Build the outward slots, residual root quotas, and leaf walk together."""

    def __init__(self):
        self.alpha = []
        self.slots = []
        self.residual = []
        self.gamma = []
        self.phase = 0
        self.pos = 0

    def pay(self, path, length):
        self.gamma.append(turn(path, self.pos))
        self.pos += length

    def pair(self, odd):
        if odd:
            self.pay('RU' if self.phase else 'UR', 2)
        else:
            self.pay('RR' if self.phase else 'UU', 2)
            self.phase ^= 1

    def body(self, odds, evens):
        holes = len(evens) % 2
        assert len(odds) % 2 == 0
        data = list(odds)
        self.pay(('RU' if self.phase else 'UR') * (len(odds)//2), len(odds))
        for value in evens[:holes]:
            data.extend((0, value) if self.phase else (value, 0))
            self.pair(False)
        data.extend(evens[holes:])
        for _ in range((len(evens)-holes)//2):
            self.pair(False)
        return data

    def core(self, row):
        if len(row.odds) % 2:
            return self.body(row.odds[1:], row.evens)
        return self.body(row.odds, row.evens[1:])

    def out(self, row, data, back=0):
        rank = len(self.residual)
        size = len(data)
        self.alpha.append(turn('RL' * (size//2) + 'R' * (size%2), rank))
        self.slots.extend(data)
        self.residual.append(row.size-size-back)

    def front(self, order):
        start = len(order) % 2
        if start:
            row = order[0]
            assert row.pivot % 2 and not self.phase
            self.pay('U', 1)
            self.out(row, [row.pivot] + self.core(row))
        for index in range(start, len(order), 2):
            left, right = order[index:index+2]
            assert left.pivot % 2 == right.pivot % 2
            self.out(left, self.core(left) + [left.pivot])
            assert right.pivot if self.phase else left.pivot
            self.pair(left.pivot % 2)
            self.out(right, [right.pivot] + self.core(right))

    def fold(self, rows):
        start = len(self.residual)
        paired = len(rows) - len(rows) % 2
        closes = []
        for index, row in enumerate(rows[:paired]):
            first, last = row.odds[:2]
            if index % 2:
                self.pair(True)
                data = [first] + self.body(row.odds[2:], row.evens)
            else:
                data = self.body(row.odds[2:], row.evens) + [first]
            self.out(row, data, 1)
            closes.append(last)
        if len(rows) % 2:
            row = rows[-1]
            self.out(row, self.body(row.odds, row.evens))
        self.alpha.append(reverse(stair(start, paired)))
        self.slots.extend(reversed(closes))
        for _ in range(paired//2):
            self.pair(True)

    def tail(self, folded, tip=None):
        if tip is None:
            self.fold(folded)
            return
        start = len(self.residual)
        ending = self.phase ^ tip.flip ^ (sum((len(row.evens)+1)//2 for row in folded) % 2)
        if not folded:
            self.out(tip, self.core(tip) + [0 if ending else tip.pivot], 1)
            self.slots.append(tip.pivot if ending else 0)
            self.alpha.append(reverse(stair(start, 1)))
        else:
            partner = folded[0]
            first, last = partner.odds[:2]
            if ending:
                self.out(partner, self.body(partner.odds[2:], partner.evens) + [first], 1)
                self.pair(True)
                self.out(tip, [tip.pivot] + self.core(tip), 1)
            else:
                self.out(tip, self.core(tip) + [tip.pivot], 1)
                self.pair(True)
                self.out(partner, [first] + self.body(partner.odds[2:], partner.evens), 1)
            self.fold(folded[1:])
            self.slots.extend([0, last] if ending else [last, 0])
            self.alpha.append(reverse(stair(start, 2)))
        assert self.phase == ending
        self.pay('R' if ending else 'U', 2)

    def finish(self, rank, shallow):
        self.residual.extend(row.zeros for row in shallow)
        assert self.pos == len(self.slots)
        late = sum(value > 0 for value in self.residual[:rank])
        assert all(value == 0 for value in self.residual[:rank-late])
        assert all(value >= 2 and not value % 2 for value in self.residual[rank-late:rank])
        assert all(value > 0 and value % 2 for value in self.residual[rank:])
        retreat = stair(rank-late, late)
        beta = reverse(retreat) + retreat + stair(rank, len(self.residual)-rank)
        total = len(self.residual) + sum(self.residual) + len(self.slots) + sum(self.slots)
        return seam._realize(total, self.residual, self.slots, ''.join(self.alpha),
                             beta + ''.join(self.gamma), 4, rank)


def normal_layers(rows):
    """The complete odd-active prefix, then uniform even-active layers."""
    if len(rows) % 2 != 1:
        raise ValueError('Expected an odd number of nonempty rows')
    parity = seam._uniform(rows)
    if len(parity) <= 1:
        return seam._uniform_four(rows, parity)
    return seam.mixed_layer_edges(rows, hook=True)


def mixed_return_edges(rows):
    """Realize MixedReturn.Counts, or return None if the counts do not fit."""
    if len(rows) % 2 != 1:
        raise ValueError('Expected an odd number of nonempty rows')
    early, late, front, back, pure, shallow = [], [], [], [], [], []
    for entries in rows:
        row = Row.split(entries)
        if len(row.odds) % 2:
            (early if row.zeros < 2 else late).append(row)
        elif row.evens:
            (front if row.zeros < 2 else back).append(row)
        else:
            (pure if row.odds else shallow).append(row)
    plan = Plan()
    extra = []
    if (len(front)+len(back)) % 2:
        def eligible(row):
            if not row.zeros:
                return False
            if row.odds or len(pure) % 2 == len(late) % 2:
                return True
            remaining = len(front) - (row.zeros < 2)
            return not len(pure) % 2 and (not remaining or (not remaining % 2 and bool(early)))

        anchor = max((row for row in front+back if eligible(row)),
                     key=lambda row: (bool(row.odds), row.zeros < 2), default=None)
        if anchor is None:
            return None
        (front if anchor.zeros < 2 else back).remove(anchor)
        extra.append(anchor)
    tip = late.pop() if len(late) % 2 else None
    if extra and tip and not len(pure) % 2 and not extra[0].odds:
        begin = 1 - len(early) % 2 if front else 0
        plan.front(early[:begin]+front+early[begin:]+late+[tip]+back)
        tip = None
    else:
        plan.front(early+front+back+late)
    rank = len(plan.residual)
    plan.tail(pure+extra, tip)
    return plan.finish(rank, shallow)


def solve_r4(rows):
    """Run the structural rules only, never the three-row cut search."""
    if sum(map(any, rows)) < 2:
        raise ValueError('Expected at least two deep rows')
    return seam.four_leaf_structural_edges(rows)
