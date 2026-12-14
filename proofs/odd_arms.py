"""Diameter-six complete trees with any odd number of stars on each arm.

The odd-D formula is table-free. For even D a bounded prefix is determined
by a finite certificate index. No permutations are tried at labeling time.
"""
from functools import lru_cache
from pathlib import Path
import json
import zlib

if __package__:
    from . import construct_labeling as base
else:
    import construct_labeling as base

TABLE = Path(__file__).resolve().parents[1]/"certificates"/"odd_arms.json.z"
DIGITS = '0123456789abcdefghijklmnopqrstuvwxyz'


def counts(b):
    odd = sum(s%2 for s in b)
    return odd,len(b)-odd


class Tape:
    """Local positions in the alternating sequence of star centers."""
    def __init__(self):
        self.word=[]
        self.walk=[]

    def block(self, word, route):
        k=len(self.word)
        self.walk.extend(k+i for i in route)
        self.word.extend(word)

    def ones(self, n):
        assert n>=0
        self.block('1'*n, range(n))

    def fours(self, n):
        assert n>=0 and n%4==0
        for _ in range(n//4):
            self.block('2222',(0,1,0,3,2,3))

    def finish_even(self, n):
        assert n>=0
        if n:
            self.block('2'*n, list(range(n))+list(range(n-2,-1,-1)))

    def bridge(self, n, long=False):
        """Closed EO...OE or EEOOOEO...OE block. Each extension adds eight E."""
        if long:
            w='2211121'+'2'*(n-9)+'12'
            seq=[0,1,0,3,2,5,4,7,6,5,8]
            u=9
            if (n-u)%8:
                u=13
                seq.extend([7,10,11,8,9,12])
        else:
            w='21'+'2'*(n-4)+'12'
            seq=[0,3,4,1,2,5]
            u=6
            if (n-u)%8:
                u=10
                seq=[0,1,2,5,0,3,4,7,8,5,6,9]
        assert n>=u and (n-u)%8==0
        for k in range(u,n,8):
            seq.extend(k+j for j in (0,3,-2,1,2,5,6,3,4,7))
        self.block(w,seq)


def _free(bs, tape):
    """Every branch is a consecutive odd-length interval. The last block may stop."""
    bins=[[] for _ in range(4)]
    order=[]
    for b in bs:
        o,e=counts(b)
        bins[e%4].append((b,o,e))

    def pair(left,right):
        a,x,y=left
        b,z,t=right
        order.extend([a,b])
        tape.ones(x)
        tape.fours(y+t)
        tape.ones(z)

    for b,o,e in bins[0]:
        order.append(b)
        tape.ones(o)
        tape.fours(e)
    while bins[1] and bins[3]:
        pair(bins[1].pop(),bins[3].pop())
    while len(bins[2])>=2:
        pair(bins[2].pop(),bins[2].pop())
    while len(bins[3])>=4:
        rows=[bins[3].pop() for _ in range(4)]
        order.extend(b for b,_,_ in rows)
        tape.ones(rows[0][1])
        tape.fours(rows[0][2]+rows[1][2]-2)
        tape.ones(rows[1][1])
        tape.fours(4)
        tape.ones(rows[2][1])
        tape.fours(rows[2][2]+rows[3][2]-2)
        tape.ones(rows[3][1])
    if bins[3]:
        tail=bins[3][:]
        if bins[2]:
            tail.insert(1 if len(tail)==3 else len(tail),bins[2][0])
        carry=0
        for b,o,e in tail:
            order.append(b)
            first=(-carry)%4
            assert e>=first
            tape.fours(carry+first)
            tape.ones(o)
            carry=e-first
        tape.finish_even(carry)
        return order

    some=[r for r in bins[1] if r[1]]
    pure=[r for r in bins[1] if not r[1]]
    while len(some)>=2:
        a,x,y=some.pop()
        b,z,t=some.pop()
        order.extend([a,b])
        tape.ones(x-1)
        tape.fours(y-1)
        tape.block('21112',(0,3,2,1,4))
        tape.fours(t-1)
        tape.ones(z-2)
    carry=0
    if some and bins[2]:
        a,x,y=some[0]
        b,z,t=bins[2][0]
        order.extend([a,b])
        j=2 if z==1 else 0
        tape.ones(x-j)
        tape.fours(y-1)
        tape.block('21112',(0,3,2,1,4))
        tape.ones(z-3+j)
        carry=t-1
    elif some or bins[2]:
        b,o,carry=(some or bins[2])[0]
        order.append(b)
        tape.ones(o)
    order.extend(x[0] for x in pure)
    tape.finish_even(carry+sum(x[2] for x in pure))
    return order


@lru_cache(maxsize=1)
def _data():
    data=json.loads(zlib.decompress(TABLE.read_bytes()))
    ids={(o,e,b):i for i,((o,e),b) in enumerate(data['keys'])}
    return ids,data


def _key(b):
    o,e=counts(b)
    x,y=o%2,e%4
    if x+y<3:
        if o>=2:
            x+=2
        else:
            y+=4
    return _data()[0][x+min(o-x,2),y+min(e-y,4),o>x+2 or e>y+4]


def _special(arms,tape):
    """The resource counts for these remaining profiles are checked independently."""
    if len(arms)==4:
        mixed=[b for b in arms if counts(b)[1]]
        own=[b for b in arms if not counts(b)[1]]
        a,b=own
        if any(counts(v)[0]==0 and len(v)%4==1 for v in mixed):
            c=next(v for v in mixed if counts(v)[0]==0 and len(v)%4==1)
            mixed.remove(c)
            d=mixed[0]
            tape.ones(len(a))
            tape.bridge(len(c)+1)
            tape.ones(len(b)-2+counts(d)[0])
            tape.finish_even(counts(d)[1])
            return [a,b,c,d],1,False
        c,d=mixed
        tape.ones(2)
        tape.fours(len(d)-3)
        tape.bridge(len(c)+6,True)
        tape.ones(len(a)+len(b)-7)
        tape.finish_even(1)
        return [a,b,c,d],1,True

    if not counts(arms[1])[0]:
        tape.ones(counts(arms[0])[0])
        tape.finish_even(sum(map(len,arms))-1-len(tape.word))
        return arms,1,False
    if counts(arms[0])[1]==0:
        a,b,c=arms[:3]
        tape.ones(len(a))
        tape.bridge(len(c)+1)
        tape.ones(len(b)-2)
        tape.finish_even(sum(map(len,arms[3:])))
        return arms,1,False
    a,d,b,c=arms[:4]
    tape.ones(len(a)-1)
    tape.fours(len(b)+len(c)-2)
    n=len(d)-1
    route=[0,1,0]
    for i in range(2,n+4,2):
        route.extend((i+1,i))
    route.append(n+3)
    tape.block('22'+'1'*n+'22',route)
    tape.finish_even(sum(map(len,arms[4:]))-1)
    return [a,b,c,d]+arms[4:],1,False


def _prefix(bs,tape):
    arms=sorted(bs,key=_key)
    _,data=_data()
    key=''.join(DIGITS[_key(b)] for b in arms[:6])
    j=data['index'][key[:4]]
    if not j:
        if len(arms)==4:
            j=data['last'][key]
        else:
            j=data['index'][key[:5]] or data['index'][key]
    if not j:
        return _special(arms,tape)
    pick,minimum,remove,blocks,marks=data['forms'][j-1]
    start=[arms[i] for i in pick]
    rest=[b for i,b in enumerate(arms) if i not in pick]
    for pos in range(len(blocks)+1):
        for i in (0,2,1,3):
            if i<len(start) and marks[i]==pos:
                x,y=counts(start[i])
                tape.ones(x-minimum[i][0])
                tape.fours(y-minimum[i][1])
        if pos<len(blocks):
            tape.block(*blocks[pos])
    return start+_free(rest,tape),remove,False


def plan(bs):
    """Return the final hub order, deleted size, special opening flag and star tape."""
    tape=Tape()
    if len(bs)%2:
        return _free(bs,tape),0,False,tape
    order,parity,special=_prefix(bs,tape)
    c=list(order[2])
    i=next(j for j,s in enumerate(c) if s%2==1-parity)
    deleted=c.pop(i)
    order[2]=tuple(c)
    return order,deleted,special,tape


def _direct(bs):
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    order,deleted,special,tape=plan(bs)
    n=sum(1+len(b)+sum(b) for b in order)
    d=len(bs)
    tb=base.TransferBag(n)
    roots={}
    if d%2:
        tb.step(n,d)
        j=0
    else:
        a,b,c=order[:3]
        roots.update({n-1:a,1:b,n:c})
        tb.step(n-1,d)
        if special:
            roots[n-2]=order[3]
            for y,t in ((1,1),(n-2,1),(1,len(order[3])-1),(n-1,1),
                        (1,2),(n,1),(1,len(c)),(n-1,1),(1,len(a)-3),
                        (n-2,len(b)-4),(2,1)):
                tb.step(y,t)
        else:
            tb.step(1,len(a))
            tb.step(n,1)
            tb.step(1,len(c))
            tb.step(n-2,len(b)-1)
        j=3
    if not special:
        for i in range(j,d):
            roots[tb.cur]=order[i]
            target=(i+1)//2 if i%2 else n-1-i//2
            if d%2:
                target=n-1-i//2 if i%2 else 1+i//2
            tb.step(target,len(order[i]))
    lo,hi=(d+1)//2,n-d//2-1
    chain=[lo+i//2 if i%2==0 else hi-i//2 for i in range(len(tape.word))]
    assert chain[0]==tb.cur and len(chain)==sum(map(len,order))
    pos={w:i for i,w in enumerate(chain)}
    quotas={}
    for u,b in roots.items():
        children=sorted(tb.adj[u]-{0},key=pos.get)
        vals=iter(sorted(b,key=lambda x:x%2,reverse=True))
        for w in sorted(children,key=lambda w:tape.word[pos[w]]):
            s=next(vals)
            assert s%2==int(tape.word[pos[w]])%2
            quotas[w]=s
    ext._deposit_walk(tb,[chain[i] for i in tape.walk],quotas)
    if deleted:
        return ext._lift(tb.adj,0,deleted)
    return tb.adj,0


def build(bs):
    """Complete trees, D >= 3. Each arm has any positive odd number of stars."""
    d=len(bs)
    if d<3 or any(not len(b)%2 or not all(b) for b in bs):
        raise ValueError('Expected at least three odd-length arms without pendant children')
    if d%2==0 and any(len(b)==1 for b in bs):
        i=next(i for i,b in enumerate(bs) if len(b)==1)
        g,c=_direct(bs[:i]+bs[i+1:])
        assert c==0
        return base._apply_general_alpha_wrapping(g,0,bs[i][0],0)
    return _direct(bs)


def construct_graceful_labeling(edges):
    root=base._parse_diameter6_tree(list(edges))
    _,arms,shallow,leaves=root
    if shallow or leaves or any(p or not len(row)%2 for _,p,row in arms):
        raise ValueError('Expected a complete tree with odd-length arms')
    bs=[tuple(len(xs) for _,xs in row) for _,_,row in arms]
    if len(bs)==2:
        if __package__:
            from . import lobster
        else:
            import lobster
        pair=lobster.build(bs,0)
    else:
        pair=build(bs)
    return base._map_labeled_adj_to_original(*root,*pair)
