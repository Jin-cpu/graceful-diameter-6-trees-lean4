"""Symbolic transfer proofs on small internal trees and complete shapes.

pendant.rules contains universal parity cases. Each case specifies the cut in
a small skeleton, zero or one reserved leaf, an optional extreme attachment
and a word of active parents. It contains no output leaf labels. The independent
audit checks the identities, including the coefficient of every free parameter.
"""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path

LIMIT = 11


def kind(t):
    return 0 if t == 0 else 1 if t % 2 else 2


def _profile(branches, r):
    """Order c, the L1 roots, then non-leaf L2 vertices grouped by their parent."""
    arms = []
    for b in branches:
        ss = tuple(sorted((s for s in b if s),key=kind))
        arms.append((len(ss),kind(b.count(0)),tuple(map(kind,ss)),b.count(0),ss))
    arms.sort()
    shape = tuple(a[0] for a in arms)
    counts = (r,)+tuple(a[3] for a in arms)+tuple(v for a in arms for v in a[4])
    parents = (0,)*len(arms)+tuple(i for i,m in enumerate(shape,1) for _ in range(m))
    return shape,counts,parents


def _code(shape,counts):
    key = ''.join(str(t) for t in shape)+'.'+''.join(str(kind(t)) for t in counts)
    # At these four boundaries distinguish exactly one from positive odd >=3.
    ix = {'1111.100001111':0, '17.01011111111':1,
          '222.1000111111':4, '34.0011111111':2}.get(key)
    if ix is not None and counts[ix] >= 3:
        i = len(shape)+1+ix
        key = key[:i]+'3'+key[i+1:]
    return key


@lru_cache(maxsize=1)
def _calculus():
    path = Path(__file__).resolve().parents[1]/'certificates'/'pendant.rules'
    return dict(line.split() for line in path.read_text(encoding='ascii').splitlines())


def _link(g,u,v):
    g[u].add(v)
    g[v].add(u)


def _realize(counts,parents,proof):
    cut,flags,word = proof.split(':')
    l = int(cut[0],16)
    order = [int(j,16) for j in cut[1:]]
    reserve,free = [None if q=='-' else int(q,16) for q in flags]
    holders = [int(i,16) for i in word]
    todo = list(counts)
    if reserve is not None:
        parents += (reserve,)
        todo[reserve] -= 1
    outer = 0
    if free is not None:
        outer = todo[free]
        todo[free] = 0
    m = sum(todo)
    n = len(order)+m-1
    labs = [x if x<l else x+m for x in order]
    g = {i:set() for i in range(n+1)}
    for i,p in enumerate(parents,1):
        _link(g,labs[i],labs[p])
    last = {i:j for j,i in enumerate(holders)}
    r = l+m-1
    for j,i in enumerate(holders):
        u = labs[i]
        if j+1==len(holders):
            assert todo[i]==r+1-l
            for x in range(l,r+1):
                _link(g,u,x)
            todo[i]=0
            break
        v = labs[holders[j+1]]
        delta = u+v-l-r
        take = todo[i] if last[i]==j else abs(delta)
        assert abs(delta)<=take<=todo[i] and (take-delta)%2==0
        ll,rr = l+(take+delta)//2,r-(take-delta)//2
        assert ll<=rr+1
        for x in range(l,ll):
            _link(g,u,x)
        for x in range(rr+1,r+1):
            _link(g,u,x)
        l,r=ll,rr
        todo[i]-=take
    assert not any(todo)
    if outer==0:
        return g,labs[0]
    if labs[free]==0:
        for i in range(n+1,n+1+outer):
            g[i]=set()
            _link(g,0,i)
        return g,labs[0]
    assert labs[free]==n
    shifted = {x+outer:{y+outer for y in row} for x,row in g.items()}
    for i in range(outer):
        shifted[i]=set()
        _link(shifted,n+outer,i)
    return shifted,labs[0]+outer


@lru_cache(maxsize=1)
def _supplement():
    path = Path(__file__).resolve().parents[1]/'certificates'/'complete.rules'
    return dict(line.split() for line in path.read_text(encoding='ascii').splitlines())


def _center_zero(word):
    cut,flags,_ = word.split(':')
    return cut[1]=='0' and flags[1] in ('-','0')


def extra_rule(branches):
    if not all(all(b) for b in branches) or sum(map(len,branches))>8:
        return None
    shape,counts,_ = _profile(branches,0)
    return _supplement().get(_code(shape,counts))


def has_extra(branches,r):
    word = extra_rule(branches)
    return word is not None and (r==0 or _center_zero(word))


def build(branches,r):
    shape,counts,parents = _profile(branches,r)
    if len(counts)<=LIMIT:
        return _realize(counts,parents,_calculus()[_code(shape,counts)])
    word = extra_rule(branches)
    if word is None or (r and not _center_zero(word)):
        raise ValueError("No symbolic rule for this shape and demand.")
    g,c = _realize((0,)+counts[1:],parents,word)
    for _ in range(r):
        v = len(g)
        g[v] = set()
        _link(g,c,v)
    return g,c


def center_zero(branches):
    """Read only the endpoint predicate, before doing any labeling."""
    shape,counts,_ = _profile(branches,0)
    if len(counts)>LIMIT:
        word = extra_rule(branches)
        return word is not None and _center_zero(word)
    return _center_zero(_calculus()[_code(shape,counts)])


# Theorem L. These are the only coordinates where a positive odd count
# requires two different proofs for one and for odd values at least three.
COMPACT_LIMIT=22
_COMPACT_SPLIT={'1133.1000011111111':0,'116.000211111111':4,'233.100011111111':0}


@lru_cache(maxsize=1)
def _compact_data():
    path=Path(__file__).resolve().parents[1]/'certificates'/'compact.rules'
    return dict(line.split() for line in path.read_text(encoding='ascii').splitlines())


def compact_rule(bs,r):
    shape,counts,parents=_profile(bs,r)
    if not 12<=len(counts)<=15 or sum(t>0 for t in shape)<3:
        return None
    small=tuple(map(kind,counts))
    if len(counts)-1+sum(small)>COMPACT_LIMIT:
        return None
    key=''.join(map(str,shape))+'.'+''.join(map(str,small))
    i=_COMPACT_SPLIT.get(key)
    if i is not None and counts[i]>1:
        off=len(shape)+1+i
        key=key[:off]+'3'+key[off+1:]
    return counts,parents,_compact_data()[key]
