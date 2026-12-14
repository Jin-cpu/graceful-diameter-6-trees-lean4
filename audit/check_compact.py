"""Enumerate the parity reductions of Theorem L independently of the constructor."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement as multisets
from pathlib import Path

from check_pendant import verify

PATH=Path(__file__).resolve().parents[1]/'certificates'/'compact.rules'
SPLIT={'116.000211111111':4,'233.100011111111':0,'1133.1000011111111':0}


def shapes():
    # With three or more long arms, the compressed edge count is at
    # least twice the number of arms plus three.  M <= 9, m_i <= 7.
    for d in range(3,10):
        for a in multisets(range(8),d):
            if a[-3]==0:
                continue
            h=1+d+sum(a)
            if h>=12 and h-1+a.count(0)+sum(a)<=22:
                assert h<=15
                yield a


def profiles(a):
    # In each arity class, list pairs (pendant count, star-count vector)
    # in nondecreasing order. Each arm costs 1 + arity + p + sum(stars).
    def visit(previous,budget):
        i=len(previous)
        if i==len(a):
            for r in range(min(2,budget)+1):
                v=(r,)+tuple(p for p,_ in previous)+tuple(x for _,s in previous for x in s)
                key=''.join(map(str,a))+'.'+''.join(map(str,v))
                j=SPLIT.get(key)
                yield key,v,j
                if j is not None:
                    assert v[j]==1
                    w=v[:j]+(3,)+v[j+1:]
                    yield key.split('.')[0]+'.'+''.join(map(str,w)),w,None
            return
        k=a[i]
        later=sum(1+z+max(1,z) for z in a[i+1:])
        for p in range(int(k==0),3):
            for ss in multisets((1,2),k):
                if i>0 and a[i-1]==k and previous[-1]>(p,ss):
                    continue
                left=budget-1-k-p-sum(ss)
                if left>=later:
                    yield from visit(previous+((p,ss),),left)
    yield from visit((),22)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    data=PATH.read_bytes()
    entries=[s.split() for s in data.decode('ascii').splitlines()]
    words=dict(entries)
    assert len(words)==len(entries)
    print('compact.rules sha256',sha256(data).hexdigest())
    counts=Counter()
    classes=Counter()
    primary=0
    for a in shapes():
        h=1+len(a)+sum(a)
        counts[h]+=1
        for key,v,fixed in profiles(a):
            word=words.pop(key)
            verify(a,v,fixed,word)
            classes[h]+=1
            if 3 not in v:
                primary+=1
    assert not words and primary==4432
    print('Shapes by internal vertex count',dict(sorted(counts.items())))
    print('Rules by internal vertex count',dict(sorted(classes.items())))
    print('PASS',sum(counts.values()),'shapes,',primary,'primary classes,',len(entries),'rules')


if __name__=='__main__':
    main()
