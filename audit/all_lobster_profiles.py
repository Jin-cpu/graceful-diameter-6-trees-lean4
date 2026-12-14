"""Instantiate every primary profile, including large independent increments.

The finite proof is check_lobster.py. This slower test catches implementation
bugs in the realization and dispatch without assuming a particular rule.
"""
from pathlib import Path
import sys
import argparse
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proofs import lobster
from check_lobster import rows
from stress_extensions import check_branches


def run(block):
    total = 0
    for index,key in block:
        groups = []
        for i in range(3):
            p = key[i]
            if p and (index >> i) & 1:
                p += 2*(1+index%4)
            o,e = key[3+2*i:5+2*i]
            if o>=4 and (index >> (i+3)) & 1:
                o += 2*(i+1)
            if e>=4 and (index >> (i+6)) & 1:
                e += 4*(3-i)
            odd = [1+2*((j*i+j+index)%3) for j in range(o)]
            even = [2+2*((j+i+index)%3) for j in range(e)]
            groups.append((p,odd+even))
        r, shallow = groups[0]
        bs = [tuple(xs)+(0,)*d for d,xs in groups[1:]]+[(0,)*t for t in shallow]
        try:
            graph, center = lobster.build(bs,r)
            check_branches(graph,center,bs,r)
        except Exception as exc:
            raise ValueError((index,key,r,bs)) from exc
        total += 1
    return total


def blocks():
    block = []
    for i,key in enumerate(rows()):
        block.append((i,key))
        if len(block)==4096:
            yield block
            block = []
    if block:
        yield block


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    assert __debug__
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        n = 0
        for i,t in enumerate(pool.map(run, blocks())):
            n += t
            if i%50==49:
                print(n, flush=True)
    assert n == 1441584
    print("PASS", n, "profiles instantiated, including increases beyond the cutoffs")
