"""Reproduce the extension at eleven noncentral non-leaves."""

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_return import branches, check, profiles
from proofs import superdock62_return as sd

MINIMUM = 2


def counts_by_rows():
    # Independent truncated multiset product. Counts include the forced
    # number of direct leaves determined by the four-even-row condition.
    counts = Counter({(0, 0, 0, 0, 0): 1})
    for d in range(11):
        for p in range(int(d == 0), 3):
            nxt = Counter()
            for (size, rows, even, odd, deep), n in counts.items():
                for j in range(1+(11-size)//(d+1)):
                    e = even + j*((d+p) % 2 == 0)
                    if e <= 4:
                        key = (size+j*(d+1), rows+j, e, (odd+j*(d+p)) % 2,
                               min(deep+j*(d > 0), 2))
                        nxt[key] += n*comb(d+j, j)
            counts = nxt
    return {rows: sum(counts[11, rows, e, 1, 2] for e in range(5))
            for rows in range(MINIMUM, 10)}


def run():
    counts = Counter()
    witnesses = split = direct = 0
    for rows, r in profiles(11):
        if len(rows) < MINIMUM:
            continue
        counts[len(rows)] += 1
        bs = branches(rows, r)
        if (out := sd.two_deep_edges(bs)) is not None:
            check(bs, out)
            direct += 1
            witnesses += 1
            continue
        out = sd._regular(rows, r)
        if out is not None:
            check(branches(rows, r), out)
            witnesses += 1
            continue
        split += 1
        for z in product(*((1, 3) if p == 1 else (p,) for _, p in rows)):
            refined = tuple((s, p) for (s, _), p in zip(rows, z))
            check(branches(refined, r), sd._split_odd(refined, r))
            witnesses += 1
    assert counts == counts_by_rows()
    example = [[1, 0]]*4+[[1, 1, 0]]
    check(example, sd.small_core_edges(example))
    for s in (1, 2, 3, 4, 5, 20, 251, 1000):
        bs = [[], [4], [], [1+2*(i % 7) for i in range(2*s)], []]
        check(bs, sd.two_deep_edges(bs))
    print("profiles", dict(counts), sum(counts.values()), "split", split,
          "direct", direct, "witnesses", witnesses)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable checks")
    run()
