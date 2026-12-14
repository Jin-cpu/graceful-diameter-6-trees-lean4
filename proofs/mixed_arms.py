"""Constructive Theorem J and supplemental five-arm sufficient conditions.

The local rule data specify a single permutation and walk. No permutations,
transfer trials or labeling searches occur in the online construction.
"""
from functools import lru_cache
from pathlib import Path
import json
import zlib

if __package__:
    from . import construct_labeling as base, odd_arms
else:
    import construct_labeling as base
    import odd_arms

TABLE = Path(__file__).resolve().parents[1]/'certificates'/'mixed_arms.json.z'
counts = odd_arms.counts


@lru_cache(maxsize=1)
def _data():
    return json.loads(zlib.decompress(TABLE.read_bytes()))


def _normal(b):
    o,e=counts(b)
    assert o and e
    if o+e==2:
        return 1,1
    if e%4==1 and o%2:
        return (3,1) if o>=3 else (1,5)
    return 2-o%2,1+(e-1)%4


def _wide(b):
    o,e=counts(b)
    x,y=_normal(b)
    return x+min(o-x,2),y+min(e-y,4)


def _small(b):
    o,e=counts(b)
    if o%2+e%4:
        return o%2,e%4
    return (2,0) if o else (0,4)


def _medium(b):
    o,e=counts(b)
    x,y=_small(b)
    if o>=x+2 and (x+2,y) in ((2,1),(2,3),(4,0),(2,2),(3,1)):
        return x+2,y
    return x,y


def _key(rows,reduce):
    return ''.join(str(x)+str(y) for x,y in map(reduce,rows))


def _five(bs):
    if len(bs)!=5:
        return None
    o=[b for b in bs if len(b)%2]
    if len(o)>1:
        return None
    reduce=_medium if o else _small
    rows=o+sorted((b for b in bs if len(b)%2==0),key=reduce)
    kind='W' if o else 'V'
    if _key(rows,reduce) in _data()[kind]:
        return kind,rows
    return None


def classify(bs):
    """Return a sufficient condition or None. No edges are constructed."""
    if len(bs)<3 or len(bs)%2==0 or not all(b and all(b) for b in bs):
        return None
    if all(min(counts(b))>0 for b in bs):
        return 'mixed'
    rule=_five(bs)
    if rule:
        return rule[0]
    return None


class _Plan:
    def __init__(self):
        self.order=[]
        self.deleted=0
        self.carry=0
        self.tape=odd_arms.Tape()

    def add(self,kind,rows):
        reduce={'W':_medium,'V':_small,'X':_wide,'Y':_wide}.get(kind,_normal)
        name=_key(rows,reduce)
        pick,remove,_,out,blocks,marks=_data()[kind][name]
        assert self.carry==int(kind in ('Q1','Y'))
        selected=[rows[i] for i in pick]
        for j in range(len(blocks)+1):
            for i,cut in marks:
                if cut==j:
                    o,e=counts(selected[i])
                    x,y=reduce(selected[i])
                    self.tape.ones(o-x)
                    self.tape.fours(e-y)
            if j<len(blocks):
                self.tape.block(*blocks[j])
        if remove>=0:
            assert not self.order and not self.deleted
            first=list(selected[0])
            j=next(i for i,s in enumerate(first) if s%2==1-remove)
            self.deleted=first.pop(j)
            selected[0]=tuple(first)
        self.order.extend(selected)
        self.carry=out
        return [b for i,b in enumerate(rows) if i not in pick]

    def quartets(self,rows):
        assert len(rows)%4==0
        for i in range(0,len(rows),4):
            self.add('Q'+str(self.carry),sorted(rows[i:i+4],key=_normal))
        self.tape.finish_even(self.carry)
        self.carry=0


def _pair_order(odds):
    """Equal-parity pairs first, leaving at most two distinct remainders."""
    pairs=[]
    left=[]
    for k in (0,1):
        group=[b for b in odds if counts(b)[1]%2==k]
        if len(group)%2:
            left.append(group.pop())
        pairs.extend(sorted(group[i:i+2],key=_normal) for i in range(0,len(group),2))
    return pairs,sorted(left,key=_normal)


def plan(bs):
    p=_Plan()
    if not all(min(counts(b)) for b in bs):
        kind,rows=_five(bs)
        p.add(kind,rows)
        return p
    odds=[b for b in bs if len(b)%2]
    evens=sorted((b for b in bs if len(b)%2==0),key=_normal)
    m=len(evens)
    if not m:
        p.order=odd_arms._free(odds,p.tape)
        return p
    if m%2==0:
        pairs,left=_pair_order(odds)
        for pair in pairs:
            p.add('P' if m%4 else 'S',pair)
        size=2 if m%4 else 4
        p.add('T' if size==2 else 'H',left+evens[:size])
        p.quartets(evens[size:])
        return p
    if m==1:
        rest=p.add('L',evens+sorted(odds[:2],key=_normal))
        p.order.extend(odd_arms._free(rest+odds[2:],p.tape))
        return p
    if m%4==1:
        p.add('F',evens[:5])
        evens=evens[5:]
    elif len(evens[-1])>2:
        p.add('D',evens[-3:])
        evens=evens[:-3]
    elif not odds:
        # The opening OOO leaves two E. Each quartet completes EEEE
        # and supplies OOOO and another pair of E.
        pair=list(evens[0])
        p.deleted=pair.pop(int(pair[0]%2==1))
        p.order=[tuple(pair)]+evens[1:]
        p.tape.ones(3)
        for _ in range((m-3)//4):
            p.tape.fours(4)
            p.tape.ones(4)
        p.tape.finish_even(2)
        return p
    else:
        odds.sort(key=lambda b:(_wide(b)==(4,1),_wide(b)))
        p.add('X',evens[:3]+sorted(odds[:2],key=_wide))
        odds=odds[2:]
        evens=evens[3:]
    if p.carry:
        assert all(_wide(b)==(4,1) for b in odds)
        for i in range(0,len(odds),2):
            p.add('Y',odds[i:i+2])
    else:
        pairs,left=_pair_order(odds)
        for pair in pairs:
            p.add('S',pair)
        if left:
            p.add('S',left)
    p.quartets(evens)
    return p


def build(bs):
    """Return the labeled graph and the center label."""
    if classify(bs) is None:
        raise ValueError('Outside Theorem J and its additional five-arm rules')
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    p=plan(bs)
    order=p.order
    d=len(order)
    n=sum(1+len(b)+sum(b) for b in order)
    tb=base.TransferBag(n)
    tb.step(n,d)
    lo,hi=1,n
    roots={}
    i=0
    while i<d:
        x,y,z=(lo,hi,hi-1) if tb.cur==lo else (hi,lo,lo+1)
        assert x==tb.cur
        roots[x]=order[i]
        if len(order[i])%2:
            tb.step(y,len(order[i]))
            if x==lo:
                lo+=1
            else:
                hi-=1
            i+=1
        else:
            roots[y]=order[i+1]
            tb.step(y,1)
            tb.step(x,len(order[i+1]))
            tb.step(z,len(order[i])-1)
            lo+=1
            hi-=1
            i+=2
    l,h=d//2+1,n-d//2-1
    assert tb.cur in (l,h) and len(p.tape.word)==sum(map(len,order))
    chain=[l+j//2 if j%2==(tb.cur==h) else h-j//2 for j in range(len(p.tape.word))]
    pos={w:i for i,w in enumerate(chain)}
    quotas={}
    for u,b in roots.items():
        children=sorted(tb.adj[u]-{0})
        assert len(children)==len(b)
        values=sorted(b,key=lambda s:s%2,reverse=True)
        for w,s in zip(sorted(children,key=lambda w:p.tape.word[pos[w]]),values):
            assert s%2==int(p.tape.word[pos[w]])%2
            quotas[w]=s
    ext._deposit_walk(tb,[chain[i] for i in p.tape.walk],quotas)
    if p.deleted:
        return ext._lift(tb.adj,0,p.deleted)
    return tb.adj,0


def construct_graceful_labeling(edges):
    root=base._parse_diameter6_tree(list(edges))
    _,arms,shallow,leaves=root
    if shallow or leaves or any(p for _,p,_ in arms):
        raise ValueError('Expected a complete tree')
    bs=[tuple(len(xs) for _,xs in row) for _,_,row in arms]
    return base._map_labeled_adj_to_original(*root,*build(bs))
