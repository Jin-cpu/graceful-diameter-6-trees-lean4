"""Theorem O. Three mixed long arms, with arbitrary leaves and shallow stars.

One of two residue records specifies the complete construction. In a record
the center and its long children have indices 0,1,2,3 respectively.
"""
from functools import lru_cache
from pathlib import Path
import zlib

if __package__:
    from . import construct_labeling as base, lobster, pendant
else:
    import construct_labeling as base
    import lobster, pendant

TABLE = Path(__file__).resolve().parents[1]/'certificates'/'four_hubs.txt.z'


@lru_cache(maxsize=1)
def _rules():
    rows = zlib.decompress(TABLE.read_bytes()).splitlines()
    return {row[:13]:row[14:] for row in rows}


def matches(bs):
    arms = [b for b in bs if any(b)]
    return len(arms)==3 and all(any(s%2 for s in b) and
                                 any(s and s%2==0 for s in b) for b in arms)


def _profile(bs,r):
    center = [len(b) for b in bs if not any(b)]
    heads = [(r,center)]+[(b.count(0),[s for s in b if s]) for b in bs if any(b)]
    groups = []
    for i,(p,b) in enumerate(heads):
        odd = sorted(s for s in b if s%2)
        even = sorted(s for s in b if not s%2)
        cut = 1 if i else 4
        pair = (lobster._cap(len(odd),2,cut),lobster._cap(len(even),4,cut))
        groups.append(((pendant.kind(p),*pair),p,odd,even))
    groups[1:] = sorted(groups[1:])
    leaves = [p for _,p,_,_ in groups]
    stars = [x for _,_,a,b in groups for x in (a,b)]
    key = tuple(row[0][0] for row in groups)+sum((row[0][1:] for row in groups),())
    return key,leaves,stars


def _select(key,stars):
    main = 'A'+''.join(map(str,key))
    rows = _rules()
    record = rows.get(main.encode('ascii'))
    if record is not None:
        return main,key,record
    values = list(key)
    for i in (2,4,6):
        if len(stars[i])>key[4+i]:
            values[4+i] += 2
        elif len(stars[i+1])>key[5+i]:
            values[5+i] += 4
    name = 'B'+''.join(map(str,values))
    return name,tuple(values),rows[name.encode('ascii')]


def _realize(leaves,stars,key,record):
    spec,recipe,proof = record.decode('ascii').split()
    for i,m in enumerate('abcd'):
        o = len(stars[2*i])-key[4+2*i]
        e = len(stars[2*i+1])-key[5+2*i]
        assert o>=0 and e>=0 and o%2==0 and e%4==0
        recipe = recipe.replace(m,'o'*o+'q'*(e//4))
    return lobster._realize(leaves,stars,spec[3:],proof,recipe)


def build(bs,r):
    if not matches(bs):
        raise ValueError('Expected three mixed long arms')
    key,leaves,stars = _profile(bs,r)
    _,values,record = _select(key,stars)
    return _realize(leaves,stars,values,record)


def construct_graceful_labeling(edges):
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    root,bs = ext._parse(list(edges))
    return base._map_labeled_adj_to_original(*root,*build(bs,len(root[-1])))
