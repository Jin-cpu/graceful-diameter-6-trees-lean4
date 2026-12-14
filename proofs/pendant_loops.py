"""Theorem N. Excursions from the first star center, before its leaf walk.

The skeleton is an odd number of long arms. The main walk and star sizes
are taken from I or J. Only a closed extra walk changes the lower layers.
"""
from collections import Counter
from dataclasses import dataclass

if __package__:
    from . import construct_labeling as base, odd_arms, mixed_arms
else:
    import construct_labeling as base
    import odd_arms, mixed_arms


@dataclass
class Plan:
    order: list
    tape: object
    shallow: list
    walk: list
    quota: dict
    wrapped: int
    extra: int


def _tape(rows):
    if all(len(row)%2 for row in rows):
        tape = odd_arms.Tape()
        return odd_arms._free(rows,tape),tape
    total = sum(map(len,rows))
    if total%2==0:
        return None
    kinds = {s%2 for b in rows for s in b}
    if len(kinds)==1:
        tape = odd_arms.Tape()
        if 1 in kinds:
            tape.ones(total)
        else:
            tape.finish_even(total)
        return sorted(rows,key=lambda b:len(b)%2,reverse=True),tape
    if mixed_arms.classify(rows)=='mixed':
        layout = mixed_arms.plan(rows)
        assert not layout.deleted
        return layout.order,layout.tape
    return None


def _schedule(order):
    """High roots have even indices, low roots have odd indices."""
    lo,hi,cur = 1,0,0
    names,steps = [],[]
    i = 0
    while i<len(order):
        x,y = (lo,hi) if cur==lo else (hi,lo)
        assert cur==x
        names.append(x)
        if len(order[i])%2:
            steps.append((y,len(order[i])))
            if x==lo:
                lo += 2
            else:
                hi += 2
            cur = y
            i += 1
        else:
            names.append(y)
            steps.extend(((y,1),(x,len(order[i+1])),(y+2,len(order[i])-1)))
            lo,hi,cur = lo+2,hi+2,y+2
            i += 2
    assert sorted(names)==list(range(len(order))) and cur in (lo,hi)
    return names,steps,cur


def select(bs,r):
    # Normalize before ordering tied arms, even for unsorted callers.
    long = sorted((b.count(0),sorted(s for s in b if s)) for b in bs if any(b))
    d = len(long)
    if d<3 or not d%2 or all(all(b) for b in bs):
        return None
    light = sorted(len(b) for b in bs if not any(b) and len(b)%2)
    heavy = sorted(len(b) for b in bs if not any(b) and not len(b)%2)
    # One shallow star may be added after the excursion using Lemma 3.
    wrapped = light.pop() if len(light)%2 else 0
    pair = len(light)//2
    shallow = light+heavy
    k = len(shallow)
    # Distance-two pair if needed to make the extra charge even.
    gap = bool(pair%2 and heavy)
    if gap:
        # Move an even star between the first two odd stars.
        shallow = light[:1]+heavy[:1]+light[1:]+heavy[1:]
    tax = pair+int(gap)
    if r<tax:
        return None
    rows = [row for _,row in long]
    pendants = {id(row):p for p,row in long}
    tape = _tape(rows)
    if not tape:
        return None
    order,word = tape
    names,_,entry = _schedule(order)
    sizes = [0]*d
    for x,row in zip(names,order):
        sizes[x] = pendants[id(row)]

    # The symbols 0..d-1 designate the active roots. -1 is the center.
    # The first star center has a separate symbolic index d+k.
    reverse = entry==d+1
    if reverse:
        # A high entry needs the center itself in the alternating sequence.
        # Its two ordinary visits use two leaves even without shallow stars.
        line = [0,-1]+[x for i in range(2,d,2) for x in (i,i-1)]
        pivot,helper = -1,1
        paid = 2+tax+2*k
        if paid>r:
            return None
    else:
        line = list(range(d))
        center = k>0 and r>=tax+2*k and sizes[0]>=2
        pivot,helper = (-1,1) if center else (1,-1)
        paid = tax+2*k*int(center)
    balance = sizes.copy()+[2 if reverse else 0]
    balance[1] -= tax+2*k*int(pivot==1)
    if min(balance)<0:
        return None
    mark = set()
    i = 0
    while i<len(line):
        if balance[line[i]]%2==0:
            i += 1
        elif i+3<len(line) and all(balance[x]%2 for x in line[i:i+4]):
            mark.add(i+3)
            i += 4
        else:
            return None

    # Begin at the first star and move out to the most distant active root.
    # A four-cycle adds one unit of cost at each of four marked roots.
    anchor = d+k
    path = [anchor]
    for i in range(len(line)-1,-1,-1):
        path.append(line[i])
        if i in mark:
            path.extend(line[j] for j in (i-1,i-2,i-3,i))
    if k:
        path.append(pivot)
        for j in range(k):
            y = d+j
            if j==0 and gap:
                path.extend((y,helper,y+2,pivot))
            elif (not gap and j%2==0 and j<2*pair) or (
                    gap and j>=3 and j%2 and j<2*pair+1):
                path.extend((y,helper,y+1,pivot))
            path.extend((y,pivot))
        path.append(0)
    path.extend(line[1:])
    path.append(anchor)

    quota = dict(enumerate(sizes+shallow))
    quota[-1] = paid
    # Compute the exact charge. This also accepts a zero at a turn.
    # Coordinates are measured within each side, inward from its first root.
    coord = [(i+1)//2 for i in range(d)]
    coord += [-j for j in range(1,k+1)] + [1+d//2,0]
    side = [i%2 for i in range(d)]+[0]*k+[entry%2,1]
    assert all(side[u]!=side[v] for u,v in zip(path,path[1:]))
    used = Counter()
    for a,x,b in zip(path,path[1:],path[2:]):
        used[x] += abs(coord[a]-coord[b])
    if any(q<used[x] or (q-used[x])%2 for x,q in quota.items()):
        return None
    return Plan(order,word,shallow,path,quota,wrapped,r-paid)


def build(p):
    if __package__:
        from . import extended_labeling as ext
    else:
        import extended_labeling as ext
    order = p.order
    d,k = len(order),len(p.shallow)
    n = d+k+sum(len(b)+sum(b) for b in order)+sum(p.quota.values())
    top = n-k
    tb = base.TransferBag(n)
    tb.step(top,d+k)
    roots = [top-i//2 if not i%2 else 1+i//2 for i in range(d+2)]
    names,steps,entry = _schedule(order)
    for x,t in steps:
        tb.step(roots[x],t)
    assert tb.cur==roots[entry]
    chain = [roots[d]+j//2 if j%2==(entry-d) else roots[d+1]-j//2 for j in range(len(p.tape.word))]
    pos = {w:j for j,w in enumerate(chain)}
    sizes = {}
    for name,b in zip(names,order):
        x = roots[name]
        children = sorted(tb.adj[x]-{0})
        assert len(children)==len(b)
        for w,s in zip(sorted(children,key=lambda y:p.tape.word[pos[y]]),
                       sorted(b,key=lambda v:v%2,reverse=True)):
            assert s%2==int(p.tape.word[pos[w]])%2
            sizes[w] = s

    labels = roots[:d]+list(range(top+1,n+1))+[chain[0],0]
    # The first step from W_0 reverses the incoming transfer at zero cost.
    path = [labels[i] for i in p.walk]
    assert tb.L+tb.R-tb.cur==path[1]
    tb.step(path[1],0)
    last = {x:j for j,x in enumerate(p.walk)}
    remaining = p.quota.copy()
    for j in range(1,len(path)-1):
        x = p.walk[j]
        use = remaining[x] if j==last[x] else abs(path[j-1]-path[j+1])
        remaining[x] -= use
        tb.step(path[j+1],use)
    assert not any(remaining.values()) and tb.cur==chain[0]
    ext._deposit_walk(tb,[chain[j] for j in p.tape.walk],sizes)
    if p.wrapped:
        return base._apply_general_alpha_wrapping(tb.adj,p.wrapped,0,p.extra)
    return base._apply_free_leaf_peeling(tb.adj,p.extra)
