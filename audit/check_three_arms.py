"""Exhaustiveness and integral transfer identities of Theorem M.

No imports from construction or discovery. Use the independent arithmetic
lemmas of check_lobster for the open interval and the parity blocks.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import zlib

from check_lobster import crossed, digits, require

TABLE = Path(__file__).resolve().parents[1]/'certificates'/'three_arms.txt.z'
LEVELS = 'ABCDEFGHIJK'


def read():
    blob = TABLE.read_bytes()
    print(TABLE.name, sha256(blob).hexdigest())
    out = {}
    for line in zlib.decompress(blob).decode('ascii').splitlines():
        key, spec, template, proof = line.split()
        require(key not in out and key[0] in LEVELS)
        out[key] = (spec,template,proof)
    return out


def thresholds(stage):
    return (min(7,max(0,stage-1)),max(0,stage-3))


def masks(tail):
    # Coordinates are the successive thresholds for counts of 1s and 2s,
    # most recent first. The two shortest suffixes only count 1s.
    extra,tail = tail[:-12],tail[-12:]
    a = tail[:-2:2]+tail[-2:]
    b = extra+tail[1:-2:2]
    return a,b


def lower_bounds(code, tail):
    q, fixed = [0]*4, [True]*4
    flags = masks(tail)
    for j, size in enumerate(code[3:9]):
        arm, parity = divmod(j,2)
        cuts = flags[parity]
        known = sum(m>>arm & 1 for m in cuts)
        for k in range(size):
            exact = k < known
            fixed.append(exact)
            q.append(1+parity+2*int(not exact and known<len(cuts)))
    return q,fixed


def refine(stage, v, tail):
    if stage == 0:
        # Unfold one further value of each arithmetic progression.
        for r in product(*[(a,a+p) if a>=4 else (a,) for a,p in zip(v,(2,4)*3)]):
            yield r,()
        return
    a,b = masks(tail)
    h,k = thresholds(stage+1)

    def bits(j, old, t):
        if not t:
            return [0]
        # No progression may straddle a threshold on which we branch.
        for i in range(3):
            if not old or old[0]>>i & 1:
                require(not ((6,8)[j] <= v[2*i+j] < t))
        return [m for m in range(8) if (not old or not m & ~old[0])
                and all(v[2*i+j]>=t or not (m>>i & 1) for i in range(3))]

    if stage>=8:
        for y in bits(1,b,k):
            yield v,(y,)+tail
        return
    for x,y in product(bits(0,a,h),bits(1,b,k)):
        yield v, ((x,y) if k else (x,))+tail


def cases(table):
    types = [(o,e) for o in range(6) for e in range(8) if o+e]
    records, sources, passed = Counter(), Counter(), set()

    def prove(stage,v,tail):
        cap,ecap = (4,4) if not stage else (6,8)
        if sum(v)<=8 and all(x<t for x,t in zip(v,(cap,ecap)*3)):
            sources['small'] += 1
            return
        key = LEVELS[stage]+''.join(format(x,'x') for x in v+tail)
        if key not in table:
            if stage+1==len(LEVELS):
                raise ValueError(('unproved profile', key))
            for vv,tt in refine(stage,v,tail):
                yield from prove(stage+1,vv,tt)
            return
        require(key not in passed)
        passed.add(key)
        spec, pattern, proof = table[key]
        require(spec.isdecimal() and not set(pattern)-set('abcoqfje') and len(spec)>=12)
        code = digits(spec[2:])
        require(code[:3]==(0,0,0))
        require(tuple(len(x) for x in masks(tail))==thresholds(stage))
        minima = lower_bounds(code,tail)
        try:
            crossed((0,0,0)+v,cap,ecap,(spec,pattern,proof),triple_min=minima)
        except Exception as exc:
            raise ValueError((key,table[key])) from exc
        records[key[0]] += 1
        yield key,v,tail,cap,ecap

    for arms in combinations_with_replacement(types,3):
        sources['primary'] += 1
        if all((o+e)%2 for o,e in arms):
            sources['I'] += 1
        elif all(o and e for o,e in arms):
            sources['J'] += 1
        else:
            yield from prove(0,sum(arms,()),())
    require(passed==set(table))
    print('Coverage',dict(sources))
    print('Verified rules',dict(sorted(records.items())),sum(records.values()))


if __name__=='__main__':
    for _ in cases(read()):
        pass
