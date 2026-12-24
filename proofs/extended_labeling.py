"""Constructive extensions to the diameter-six families in construct_labeling.

All dispatch is by size, parity and transfer identities. No solver or trial labelings.
See proofs/extensions.md for hypotheses. Run from repository root as proofs.extended_labeling.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from typing import Hashable, Iterable

if __package__:
    from . import odd_degree, superdock62_one, superdock62_center
    from . import construct_labeling as base, pendant, lobster, odd_arms, mixed_arms, alpha_rows, three_arms, pendant_loops, four_hubs, skip_tape, superdock62, kcut_closure, doubled_forest, shift_reflect, two_cursor, superdock62_ext, shift_reflect_ext, two_cursor_stretch, alpha_glue
else:
    import construct_labeling as base
    import odd_degree, superdock62_one, superdock62_center
    import pendant, lobster, odd_arms, mixed_arms, alpha_rows, three_arms, pendant_loops, four_hubs, skip_tape, superdock62, kcut_closure, doubled_forest, shift_reflect, two_cursor, superdock62_ext, shift_reflect_ext, two_cursor_stretch, alpha_glue

Branch = tuple[int, ...]   # child leaf counts, including internal zeros
Graph = dict[int, set[int]]
Edge = tuple[Hashable, Hashable]


def _weight(s: int) -> int:
    return 0 if s & 1 else (1 if s else 2)


def _branch_key(b: Branch):
    return (min(map(_weight, b)), max(map(_weight, b)), b.count(0), len(b), b)


def _edge(g: Graph, a: int, b: int):
    g[a].add(b)
    g[b].add(a)


def _lift(g: Graph, p: int, s: int) -> tuple[Graph, int]:
    """At maximum H insert p pendant vertices and optionally a child with s leaves."""
    h = len(g) - 1
    t = p + int(s > 0)
    out = {x: set() for x in range(h + t + s + 1)}
    for x, row in g.items():
        out[x+t].update(y+t for y in row)
    for x in range(t):
        _edge(out, h+t, x)
    for j in range(1, s+1):
        _edge(out, 0, h+t+j)
    return out, t


def _deposit_walk(tb, path, quota):
    """Each visit costs the distance between its predecessor and successor.
    A turn costs zero. Add the even slack to the last visit at each vertex."""
    spent = Counter()
    visits = Counter(path)
    prev = tb.L + tb.R - tb.cur
    for x, y in zip(path, path[1:]):
        visits[x] -= 1
        d = abs(y - prev) if visits[x] else quota[x] - spent[x]
        spent[x] += d
        tb.step(y, d)
        prev = x
    if spent[path[-1]] + tb.R - tb.L + 1 != quota[path[-1]]:
        raise AssertionError("Unconsumed quota")


def _even_gap(tb, left, high, low, quota):
    """Even high length, arbitrary positive low length. Ranks are R_i = -1-i and L_i = i."""
    a, b = len(high), len(low)
    assert a >= 2 and a % 2 == 0 and b >= 1 and len(left) == a + b + 1
    for i in range(0, a-2, 2):
        x, y, z = high[i:i+3]
        u, v = left[i:i+2]
        tb.step(u, 1)
        tb.step(x, quota[u])
        tb.step(v, quota[x]-1)
        tb.step(y, 1)
        tb.step(v, quota[y])
        tb.step(z, quota[v]-1)
    l = left[a-2:]
    r = high[-2:] + [None] + low
    if b%2 == 0:
        ranks = [-1, 0, -1, 1]
        for k in range(0, b-3, 4):
            ranks.extend(i-k if i < 0 else i+k for i in (-2,3,-4,1,-5,2,-7,4,-5,5))
        tail = (-2,2,-2,1) if b%4 == 0 else (-2,2,-4,1,-5,3,-4,4,-2,3)
        shift = 4*(b//4)
        ranks.extend(i-shift if i<0 else i+shift for i in tail)
    elif b == 1:
        ranks = [-1, 0, -1, 1, -2, 2, -2, 3, -4, 1]
    else:
        ranks = [-1, 0, -1, 1, -2, 2, -4, 1, -5, 3]
        t = (b-3)//2
        for j in range(1, t+1):
            ranks.extend((-5-2*j, 3+j, -6-2*j, 3+j))
        for j in range(t, 0, -1):
            ranks.extend((-5-2*j, b+1-j))
        ranks.extend((-6, b+2, -4, b+1, -2, b))
    _deposit_walk(tb, [l[i] if i >= 0 else r[-1-i] for i in ranks], quota)


def _all_even_quartets(bs: list[Branch]) -> Graph:
    """D = 0 mod 4; each branch length even; every star positive even."""
    d = len(bs)
    n = sum(1 + len(b) + sum(b) for b in bs)
    q = d//2
    tb = base.TransferBag(n)
    tb.step(n-1, d)
    slots = {n-1: bs[0], 1: bs[1], n: bs[2]}
    tb.step(1, 1)
    tb.step(n, 1)
    tb.step(1, len(bs[2]))
    tb.step(n-1, len(bs[1])-1)
    tb.step(2, len(bs[0])-1)
    # Continue with quartets, starting on the left with sum n+1.
    for i in range(2, q, 2):
        u, v, w, z = i, n-i, n-i-1, i+1
        j = 2*i-1
        slots.update(zip((u, v, w, z), bs[j:j+4]))
        tb.step(v, 1)
        tb.step(u, len(slots[v]))
        tb.step(w, len(slots[u])-1)
        tb.step(z, 1)
        tb.step(w, len(slots[z]))
        tb.step(i+2, len(slots[w])-1)
    assert tb.cur == q
    slots[n-q] = bs[-1]
    hole = tb.R
    tb.step(n-q, 1)
    tb.step(q, len(bs[-1]))
    quota = base._assign_targets_from_adj(tb, slots)
    left = sorted(x for x in quota if q < x < tb.L)
    hi = sorted((x for x in quota if x > hole), reverse=True)
    lo = sorted((x for x in quota if tb.R < x < hole), reverse=True)
    tb.step(n-q-1, quota[q]-1)
    if len(hi)%2:
        base._stage2_h1_odd_hole_cross(tb,left,hi,lo,quota)
    else:
        _even_gap(tb,left,hi,lo,quota)
    return tb.adj


def _six(bs: list[Branch]) -> Graph:
    """D = 6, O = 2, E = 4. No half-parity test."""
    o = [b for b in bs if len(b)%2]
    e = [b for b in bs if not len(b)%2]
    n = sum(1 + len(b) + sum(b) for b in bs)
    tb = base.TransferBag(n)
    tb.step(n-1, 6)
    slots = dict(zip((1, 2, n, n-1, n-2, n-3), (e[0], e[1], o[0], e[2], o[1], e[3])))
    tb.step(2, len(e[2]))
    tb.step(n, 1)
    tb.step(1, len(o[0]))
    tb.step(n-2, len(e[0]))
    tb.step(2, len(o[1]))
    tb.step(n-3, len(e[1])-1)
    tb.step(4, len(e[3]))
    k = sum(map(len, bs))//2
    base._stage2_from_left_plus_2(tb, 3, n-4, k+1, k-1, base._assign_targets_from_adj(tb, slots))
    return tb.adj


@dataclass
class Plan:
    n: int
    # Each step moves to the next label while leaving the specified number behind.
    steps: list[tuple[int, int]]
    # Track only the interval endpoints while computing the branch order.
    owner: dict[int, int]
    slots: dict[int, Branch]
    chain: list[int]
    sizes: list[int]
    tail: list[int]


def _tail_path(a: list[int]) -> list[int] | None:
    """Read an attainable word left-to-right. A block has a prescribed exit."""
    m = len(a)
    i, out = 0, []
    while i < m:
        if a[i] % 2:
            out.append(i)
            i += 1
        elif not a[i]:
            if not any(a[i:]):
                return out
            return None
        elif i + 3 < m and a[i+3] and not any(x%2 for x in a[i:i+4]):
            out.extend((i, i+1, i, i+3, i+2, i+3))
            i += 4
        elif (i+4 < m and a[i+4] > 0 and a[i+4]%2 == 0
              and all(x%2 for x in a[i+1:i+4])):
            out.extend((i, i+3, i+2, i+1, i+4))
            i += 5
        elif i+5 < m and [x%2 for x in a[i:i+6]] == [0,1,0,0,1,0] and all(a[i:i+6]):
            out.extend((i, i+3, i+4, i+1, i+2, i+5))
            i += 6
        else:
            j = i+1
            while j < m and a[j] and not a[j]%2:
                j += 1
            if any(a[j:]):
                return None
            out.extend(range(i,j))
            out.extend(range(j-2,i-1,-1))
            return out
    return out


def _odd_span(bs: list[Branch], first: Branch | None = None) -> Plan | None:
    """Odd demands on an even number of stars. The handover may leave holes."""
    d = len(bs)
    if d<3 or any(not all(b) for b in bs):
        return None
    odd = [b for b in bs if len(b)%2]
    even = [b for b in bs if len(b)%2==0]
    k,parity = divmod(sum(map(len,bs)),2)
    if parity or k<4 or not even:
        return None
    mixed = [b for b in bs if any(not s%2 for s in b)]
    arms = sorted(even, key=lambda b:(sum(s>=3 and s%2 for s in b),len(b),b), reverse=True)
    if first is not None and (d!=4 or odd or first not in even):
        return None
    if d%2:
        left_entry = len(even)%4==3
    elif odd:
        if d!=4 or len(odd)!=2 or min(map(len,odd))<3:
            return None
        left_entry = False
    else:
        left_entry = d%4==0
    paired = False
    if left_entry:
        if len(mixed)>1 or (mixed and mixed[0] not in even):
            return None
        candidates = [b for b in (mixed or arms)
                      if (k-len(b)//2)%2==0 and k-len(b)//2>=4
                      and any(s>=3 and s%2 for s in b)]
        if not candidates:
            if mixed:
                return None
            paired = True
            candidates = [b for b in arms if (k-len(b)//2)%2 and k-len(b)//2>=3]
            if not candidates:
                return None
        # Endpoint lifting prescribes the root at n. Reserve that copy
        # before breaking ties for the last arm at n-q.
        if first is not None and first in candidates:
            candidates.remove(first)
            if not candidates:
                return None
        last = min(candidates, key=lambda b:(len(b),sum(s>=3 for s in b),b))
        arms.remove(last)
        if d%2==0:
            arms[:3] = [arms[1],arms[2],arms[0]]
            if first is not None:
                if first not in arms:
                    return None
                i = arms.index(first)
                arms[i],arms[2] = arms[2],arms[i]
        arms.append(last)
    elif mixed:
        return None
    elif k%2 and not odd and d%2==0:
        big,x,u,*rest = arms
        arms = [x] + rest[:-1] + [u,big,rest[-1]]

    q=d//2
    n = sum(1+len(b)+sum(b) for b in bs)
    steps = []
    owner, slots = {}, {}
    left,right,cur = 1,n,0

    def step(y, num):
        nonlocal left,right,cur
        delta = cur+y-left-right
        assert num>=abs(delta) and (num-delta)%2==0
        ll,rr = left+(num+delta)//2,right-(num-delta)//2
        assert ll<=rr and not ll<=y<=rr
        if cur in slots:
            for w in range(left,ll):
                owner[w]=cur
            for w in range(rr+1,right+1):
                owner[w]=cur
        steps.append((y,num))
        left,right,cur = ll,rr,y

    if d%2:
        step(n,d)
        for i in range(0,len(odd),2):
            x,y=n-i//2,1+i//2
            slots[x],slots[y]=odd[i:i+2]
            step(y,len(slots[x]))
            step(x-1,len(slots[y]))
        l,r=1+len(odd)//2,n-len(odd)//2
        for i in range(0,len(arms)-1,2):
            x,y,z=(l,r,r-1) if cur==l else (r,l,l+1)
            slots[x],slots[y]=arms[i:i+2]
            step(y,1)
            step(x,len(slots[y]))
            step(z,len(slots[x])-1)
            l,r=l+1,r-1
    elif odd:
        slots.update({n-1:odd[0],1:odd[1],n:arms[0]})
        step(n-1,4)
        step(1,len(odd[0]))
        step(n,1)
        step(1,len(arms[0]))
        step(n-2,len(odd[1])-1)
    else:
        slots.update({n-1:arms[0],1:arms[1],n:arms[2]})
        step(n-1,d)
        step(1,1)
        step(n,1)
        step(1,len(arms[2]))
        step(n-1,len(arms[1])-1)
        step(2,len(arms[0])-1)
        for i in range(2,q-1,2):
            u,v,w,z = i,n-i,n-i-1,i+1
            slots.update(zip((u,v,w,z),arms[2*i-1:2*i+3]))
            step(v,1)
            step(u,len(slots[v]))
            step(w,len(slots[u])-1)
            step(z,1)
            step(w,len(slots[z]))
            step(i+2,len(slots[w])-1)
        if not left_entry:
            x,y,z=q-1,n-q+1,n-q
            slots.update(zip((x,y),arms[-3:-1]))
            step(y,1)
            step(x,len(slots[y]))
            step(z,len(slots[x])-1)

    def low(i):
        return (d+1)//2+i

    def high(i):
        return n-q-1-i

    slots[n-q]=arms[-1]
    tail = []
    holes = set()
    early = Counter()
    if left_entry:
        a = k-len(arms[-1])//2-1
        assert a>=2 and cur==low(0) and right==high(a)
        step(n-q,1)
        early[low(0)]=1
        if paired:
            # Two extra leaves straddle the last two deposits from n-q.
            step(low(1),len(arms[-1])-1)
            step(n-q,2)
            early[low(1)]=2
            step(low(0),1)
            path = [low(0)]
            if k%2 and a==k-3:
                j=k-5
                for i in range(0,j,2):
                    path.extend((high(i+1),low(i+1),high(i),low(i+2)))
                suffix = (3,2,1,6,3,10,1,8,7,6,11,4)
                path.extend(high(j+w//2) if w%2 else low(j+w//2) for w in suffix)
            else:
                if k%2:
                    odds = list(range(1,k+1,2))
                    evens = [j for j in range(0,k-1,2) if j!=a]+[k-3,k-3]
                else:
                    odds = list(range(1,k-1,2))+[k-3,k-3]
                    evens = [j for j in range(0,k+1,2) if j!=a]
                for i in range(k+1):
                    if i:
                        path.append(low(i))
                    path.append(high((odds if i%2==0 else evens)[i//2]))
        else:
            step(low(0),len(arms[-1]))
            # The label high(a) is already a leaf of low(0).
            word = [1,0,1,2,1]
            for i in range(4,a,2):
                word.extend((i,i-1))
            path = [low(0)]
            for j,i in enumerate(word,1):
                path.extend((high(i),low(j)))
            tail = [high(a+1)]
            for i in range(a+2,k):
                tail.extend((low(i+1),high(i)))
    else:
        z=n-q
        assert cur==z
        if k%2:
            step(low(0),len(slots[z])-1)
            step(z,2)
            early[low(0)]=2
            step(low(1),1)
            if k==5:
                j=0
                suffix = (3,2,1,4,5,6,7,8,9,6,13,8,13,4)
            else:
                holes.add(high(k-1))
                j=k-7
                suffix = (3,2,5,4,7,6,5,6,3,6,1,8,7,12,9,14,9,12,9,10,11,12,13,10,17,12)
        else:
            step(low(1),len(slots[z]))
            j=k-4
            suffix = (3,2,1,4,5,6,7,4,9)
        path=[]
        for i in range(0,j,2):
            path.extend((low(i+1),high(i),low(i),high(i+1)))
        path.extend(low(j+w//2) if w%2 else high(j+w//2-1) for w in suffix)

    # Assign each parent's largest odd demands to the largest minimum costs.
    prev = left+right-cur
    need = early.copy()
    for x,y in zip(path,path[1:]+tail[:1]):
        need[x] += abs(prev-y)
        prev=x
    if not tail:
        need[path[-1]] += 1
    for h in holes:
        assert need.pop(h)==0
    assert set(need).union(tail)==set(owner) and set(need).isdisjoint(tail)
    assert set(need.values())<={1,3}
    children = {p:[] for p in slots}
    for x in need:
        children[owner[x]].append(x)
    quota = {}
    for p,items in children.items():
        items.sort(key=need.get, reverse=True)
        stars = sorted(slots[p], key=lambda s:(s%2,s), reverse=True)
        for x,s in zip(items,stars):
            if s<need[x] or s%2==0:
                return None
            quota[x]=s
        if len(items)<len(stars):
            assert p==n-q and len(stars)-len(items)==len(tail)
            quota.update(zip(tail,stars[len(items):]))
    for x in holes:
        quota[x]=0
    for x,paid in early.items():
        quota[x]-=paid
    if tail:
        route=_tail_path([quota[x] for x in tail])
        assert route
        path.extend(tail[i] for i in route)
    return Plan(n,steps,owner,slots,list(quota),list(quota.values()),path)


def _layout(bs: list[Branch], first: Branch | None = None) -> Plan | None:
    """Take a balanced branch layout, optionally prescribing the maximum neighbor.
    Input contains every non-pendant L1 vertex, including the height-two stars.
    """
    d = len(bs)
    if d < 1 or sum(map(len,bs)) % 2 == 0:
        return None
    n = sum(1+len(b)+sum(b) for b in bs)
    odd = sorted((b for b in bs if len(b)%2), key=_branch_key)
    even = sorted((b for b in bs if not len(b)%2), key=_branch_key)
    if first is not None:
        side = odd if len(first)%2 else even
        side.remove(first)
        side.insert(0, first)
    l, r, cur = 1, n, 0
    steps, owner, slots = [], {}, {}

    def step(y, num):
        nonlocal l, r, cur
        delta = cur + y - l - r
        assert num >= abs(delta) and (num-delta)%2 == 0
        ll, rr = l+(num+delta)//2, r-(num-delta)//2
        assert ll <= rr and not ll <= y <= rr
        steps.append((y,num))
        if cur:
            for v in range(l,ll):
                owner[v] = cur
            for v in range(rr+1,r+1):
                owner[v] = cur
        l,r,cur = ll,rr,y

    if d%2:
        if first is not None and len(first)%2 == 0:
            return None
        step(n, d)
        left, right = 1, n
    elif d >= 4 and len(odd) >= 3 and any(len(b)>=3 for b in odd) and even:
        if first is not None and len(first)%2:
            return None
        mid = odd.pop(next(i for i,b in enumerate(odd) if len(b)>=3))
        start, top = odd.pop(0), even.pop(0)
        slots.update({n-1:start, 1:mid, n:top})
        step(n-1,d)
        step(1,len(start))
        step(n,1)
        step(1,len(top))
        step(n-2,len(mid)-1)
        left, right = 2, n-2
    elif d==4 and len(odd)==1 and any(len(b)>=4 and (first is None or b!=first or
            even.count(b)>1) for b in even):
        # Three even hubs. The large one at 1 can visit both n and n-2.
        if first is not None and len(first)%2:
            return None
        mid = even.pop(next(i for i in range(1 if first else 0,3) if len(even[i])>=4))
        top,last = even
        slots.update({n-1:odd[0],1:mid,n:top,n-2:last})
        step(n-1,4)
        step(1,len(odd[0]))
        step(n,1)
        step(1,len(top))
        step(n-2,2)
        step(1,len(last))
        step(n-3,len(mid)-3)
        left,right = 2,n-3
        odd,even = [],[]
    elif d >= 6 and len(even) >= 5:
        if first is not None and len(first)%2:
            return None
        top,x,y,u,v = even[:5]
        even = even[5:]
        slots.update({n-1:x, 1:y, n:top, 2:u, n-2:v})
        step(n-1,d)
        step(1,1)
        step(n,1)
        step(1,len(top))
        step(n-1,len(y)-1)
        step(2,len(x)-1)
        step(n-2,1)
        step(2,len(v))
        step(n-3,len(u)-1)
        left, right = 3, n-3
    else:
        return None
    l0, r0 = (d+1)//2, n-(d//2)-1
    # Initial star leaves the remainder with the same exterior endpoints as
    # the unprocessed odd block. Commit one odd vertex, then alternating pairs.
    if odd:
        assert len(odd)%2 and len(even)%2 == 0
        slots[right] = odd[0]
        step(left,len(odd[0]))
        right -= 1
    for i in range(0,len(even),2):
        a,b = even[i:i+2]
        if cur == left:
            x, y, z = left, right, right-1
        else:
            x, y, z = right, left, left+1
        slots.update({x:a,y:b})
        step(y,1)
        step(x,len(b))
        step(z,len(a)-1)
        left += 1
        right -= 1
    for a in odd[1:]:
        slots[cur] = a
        if cur == left:
            step(right,len(a))
            left += 1
        else:
            step(left,len(a))
            right -= 1
    assert cur in (l0,r0) and len(slots)==d
    seq = []
    for i in range(len(owner)):
        j = i//2
        seq.append(l0+j if (i%2==0)==(cur==l0) else r0-j)
    assert set(seq)==set(owner) and seq[0]==cur
    # Sort siblings, with the two central entries of four evens allowed to be zero.
    pool = {x:iter(sorted(b,key=_weight)) for x,b in slots.items()}
    sizes = [next(pool[owner[w]]) for w in seq]
    walk = _tail_path(sizes)
    if not walk:
        return None
    # A terminal block need not actually exit. A turnaround with zero quota
    # retains no leaves. Check the parity and capacity identity before dispatch.
    path = [seq[i] for i in walk]
    quota = dict(zip(seq,sizes))
    prev = l+r-cur
    used = Counter()
    for x,y in zip(path,path[1:]):
        used[x] += abs(y-prev)
        prev = x
    if any(used[x]>k or (x!=path[-1] and (k-used[x])%2) for x,k in quota.items()):
        return None
    if quota[path[-1]] <= used[path[-1]]:
        return None
    return Plan(n,steps,owner,slots,seq,sizes,path)


def _materialize(plan: Plan) -> Graph:
    tb = base.TransferBag(plan.n)
    for x,d in plan.steps:
        tb.step(x,d)
    _deposit_walk(tb,plan.tail,dict(zip(plan.chain,plan.sizes)))
    return tb.adj


def _pendant_pass(bs: list[Branch]) -> Plan | None:
    """An excursion along L1 consumes pendant pairs before the first L2 transfer.
    Choose the first site of the excursion at the beginning of a positive suffix.
    """
    d = len(bs)
    if d%2 == 0 or not any(0 in b for b in bs):
        return None
    active = [tuple(s for s in b if s) for b in bs]
    if any(len(b)%2 == 0 or orig.count(0)%2 for b,orig in zip(active,bs)):
        return None
    order = sorted(range(d), key=lambda i: (0 in bs[i], _branch_key(active[i])))
    n = sum(1 + len(b) + sum(b) for b in bs)
    path = [n-i//2 if not i%2 else 1+i//2 for i in range(d+1)]
    h = next(j for j,i in enumerate(order) if 0 in bs[i])
    num = [bs[i].count(0) for i in order]
    sizes = [x for i in order for x in sorted(active[i], key=_weight)]
    tail = _tail_path(sizes)
    if not tail:
        return None
    chain = [path[d]+i//2 if not i%2 else n-path[d]-i//2 for i in range(len(sizes))]
    steps = [(n,d)]
    for j in range(d-1):
        steps.append((path[j+1], len(active[order[j]])))
    if h == d-1:
        steps.append((path[d],len(active[order[-1]])+num[-1]))
    else:
        # First enter W with the active quota, then reverse
        # at W with zero deposit and return once the pendant run is complete.
        steps.append((path[d],len(active[order[-1]])))
        steps.append((path[d-1],0))
        for j in range(d-1,h,-1):
            steps.append((path[j-1],1))
        steps.append((path[h+1],num[h]))
        for j in range(h+1,d):
            steps.append((path[j+1],num[j]-1))
    return Plan(n,steps,{},dict(zip(path, (bs[i] for i in order))),chain,sizes,[chain[j] for j in tail])


def _upstream_spec(bs):
    a = [(b.count(0),tuple(sorted((s for s in b if s),reverse=True))) for b in bs if any(b)]
    stars = [len(b) for b in bs if not any(b)]
    return a,stars



def _shifted_mirror(big: Branch, small: Branch) -> Graph:
    """Total M=2k with k even >=4. Both lengths odd. Every size positive even.
    The small hub moves from k+1 to k. A return to 0 emits two more children.
    """
    k = (len(big)+len(small))//2
    n = 2+2*k+sum(big)+sum(small)
    assert k >= 4 and k%2==0 and len(small)%2 and len(small)<k
    # k/2 plus a prescribed number of reflected pairs. Prefer a large
    # quota at k-1, the last low site before the gap.
    nr = len(small)//2
    if nr and max(small)>=4:
        pair_start = 1
    elif nr < k//2-1:
        pair_start = 2
    else:
        pair_start = 1
    sub = {k//2}
    for i in range(pair_start,pair_start+nr):
        sub.update((i,k-i))
    tb = base.TransferBag(n)
    tb.step(n,2*k-1)
    for x in sub:
        tb.adj[0].remove(x)
        tb.adj[x].remove(0)
        _edge(tb.adj,k,x)
    tb.step(1,1)
    tb.step(n-1,1)
    tb.step(0,1)
    tb.step(n-1,2)
    # The low labels skip k and the high labels skip n-k,n-k-1.
    lo = list(range(1,k))+[k+1]
    hi = [n-i for i in range(1,k)]+[n-k-2]
    main = (set(lo)|set(hi))-sub
    u,v = k-1,k+1
    w = n-k+2
    # Use a single large star, or two in the other branch. In the last
    # case all six terminal quotas are two.
    quota = {}
    for xs, ys in ((sub,small),(main,big)):
        values = sorted(ys)
        if u in xs and values[-1]>=4:
            quota[u] = values.pop()
        if xs is main and u in sub and max(small)==2:
            if values[-2]>=4:
                quota[w], quota[v] = values.pop(),values.pop()
            elif values[-1]>=4:
                quota[n-1] = values.pop()
        for x in sorted(xs-set(quota)):
            quota[x] = values.pop(0)
        assert not values
    tb.step(1,quota[n-1]-1)
    tb.step(n-2,quota[1]-1)
    for i in range(2,k-2,2):
        tb.step(i,1)
        tb.step(n-i,quota[i])
        tb.step(i+1,quota[n-i]-1)
        tb.step(n-i-1,1)
        tb.step(i+1,quota[n-i-1])
        tb.step(n-i-2,quota[i+1]-1)
    x,y,z = hi[-3:]
    a,b,c = lo[-3:]
    if quota[b]>=4:
        _deposit_walk(tb,[x,a,x,b,y,b,z,c],quota)
    elif min(quota[x],quota[c])>=4:
        _deposit_walk(tb,[x,a,x,b,x,c,y,c,z],quota)
    else:
        assert all(quota[j]==2 for j in (x,y,z,a,b,c))
        assert tb.cur==x and tb.R-tb.L+1==12
        # Constant terminal permutation. Each output index occurs once,
        # independent of k, n and of all previously assigned leaf counts.
        for leaf, parent in enumerate((x,x,y,b,a,z,y,z,b,c,a,c),tb.L):
            tb.adj[x].remove(leaf)
            tb.adj[leaf].remove(x)
            _edge(tb.adj,parent,leaf)
    return {n-u:{n-v for v in vs} for u,vs in tb.adj.items()}


@dataclass
class Spine:
    n: int
    center: int
    edges: list[tuple[int,int]]
    lo: int
    hi: int
    path: list[int]
    quota: dict[int,int]


def _run_spine(sp: Spine) -> tuple[Graph,int]:
    tb = base.TransferBag(sp.n)
    g = {x:set() for x in range(sp.n+1)}
    for a,b in sp.edges:
        _edge(g,a,b)
    for i in range(sp.lo,sp.hi+1):
        _edge(g,sp.path[0],i)
    tb.adj = g
    tb.L, tb.R, tb.cur = sp.lo,sp.hi,sp.path[0]
    _deposit_walk(tb,sp.path,sp.quota)
    return tb.adj,sp.center


def _offset_spine(x: Branch, y: Branch, r: int) -> Spine | None:
    """A moving center j, high hubs n, n-1, a low arm [0,j) and an optional gap."""
    j = len(x)
    if not j or not all(x) or j>len(y) or (len(y)-j)%2:
        return None
    ell = (j+len(y))//2
    n = 2+2*ell+sum(x)+sum(y)+r
    left = list(range(j))
    right = [n-2-i for i in range(ell)]
    after = list(range(j+1,ell+1))
    edges = [(j,n),(j,n-1)]+[(n,i) for i in left]+[(n-1,i) for i in right+after]
    seq = [v for i in range(ell) for v in (i,right[i])]+[ell]
    active = [v for v in seq if v!=j or r]
    ax = iter(sorted(x,key=_weight))
    ay = iter(sorted(y,key=_weight))
    quota = {v:(next(ax) if v<j else r if v==j else next(ay)) for v in active}
    if r or j==ell:
        steps = _tail_path([quota[v] for v in active])
        if not steps:
            return None
        path = [active[i] for i in steps]
    else:
        # The single skipped low label j costs two at the preceding high site.
        active = active[:2*j]+[v for i in range(j,ell) for v in (i+1,right[i])]
        if not all(a%2 for a in x):
            return None
        odds = [v for v in y if v%2]
        evens = [v for v in y if v and not v%2]
        if len(odds)<j-1 or not evens:
            return None
        ay = iter(odds[:j-1]+evens[:1]+odds[j-1:]+evens[1:]+[0]*y.count(0))
        for v in active:
            if v>j:
                quota[v] = next(ay)
        end = active[2*j:]
        tail = _tail_path([quota[v] for v in end])
        if not tail and any(quota[v] for v in end):
            return None
        path = active[:2*j]+[end[i] for i in tail]
    return Spine(n,j,edges,ell+1,n-ell-2,path,quota)


def _four_hubs(bs):
    """Three singleton arms and one arm of any even length."""
    if len(bs)!=4 or sum(len(b)==1 for b in bs)!=3 or any(not all(b) for b in bs):
        return None
    main = next(b for b in bs if len(b)!=1)
    if len(main)%2:
        return None
    k = len(main)//2
    n = sum(1+len(b)+sum(b) for b in bs)
    edges = [(0,i) for i in (1,n-1,n,n-2)]
    fixed = {n-4:1,n-3:n-1,3:n}
    seq = [j for i in range(2,k+3) for j in (i,n-i-1)]+[k+3]
    one = iter(sorted((b[0] for b in bs if len(b)==1),key=_weight))
    many = iter(sorted(main,key=_weight))
    quota = {j:(next(one) if j in fixed else next(many)) for j in seq}
    edges.extend((fixed.get(j,n-2),j) for j in seq)
    walk = _tail_path([quota[j] for j in seq])
    if not walk:
        return None
    return Spine(n,0,edges,k+4,n-k-4,[seq[j] for j in walk],quota)


def _equal_mixed(x: Branch, y: Branch) -> Spine | None:
    """Equal odd numbers of children. The high column has fewer odd quotas."""
    k = len(x)
    if len(y)!=k or not k%2 or not all(x+y):
        return None
    a,b = sorted(t for t in x if t%2),sorted(t for t in y if t%2)
    delta = len(a)-len(b)
    if delta<3 or delta%4 not in (0,3):
        return None
    final = 3 if delta%4 else 4
    tiles = (delta-final)//4
    if sum(t>=3 for t in a)<tiles:
        return None
    p = sorted(t for t in x if not t%2)
    q = sorted(t for t in y if not t%2)
    n = 2+2*k+sum(x)+sum(y)
    seq = [u for i in range(1,k+1) for u in (n-i,i)]
    edges = [(0,n),(0,n-k-1)]+[(n-i,n-k-1) for i in range(1,k+1)]
    edges += [(n,i) for i in range(1,k+1)]
    # Adjacent odd pairs, pairs of even pairs, then the excess odd quotas.
    sizes = []
    walk = []
    for v in b:
        walk.extend((len(sizes),len(sizes)+1))
        sizes.extend((v,a.pop(0)))
    extra = len(p)%2
    for _ in range(len(p)//2):
        walk.extend(len(sizes)+j for j in (0,1,0,3,2,3))
        sizes.extend((q.pop(),p.pop(),q.pop(),p.pop()))
    for _ in range(tiles):
        walk.extend(len(sizes)+j for j in (0,1,0,3,2,1,4,5,2,7,6,7))
        for _ in range(3):
            sizes.extend((q.pop(),a.pop(0)))
        sizes.extend((q.pop(),a.pop()))
    if final==3:
        tail = (0,1,0,3,2,1,4,5,2) + ((7,6) if extra else ())
    elif extra:
        tail = (0,1,0,3,2,5,2,7,4,9,6,9,8,5,6,1,4)
    else:
        tail = (0,1,0,3,2,5,2,7,4,5,6,1,4)
    walk.extend(len(sizes)+j for j in tail)
    for v in a+p:
        sizes.extend((q.pop(),v))
    return Spine(n,0,edges,k+1,n-k-2,[seq[j] for j in walk],dict(zip(seq,sizes)))


def _reserve_mirror(x: Branch, y: Branch) -> Spine | None:
    """Give the last low child one leaf in advance. Reverse the prefix orientation."""
    if not all(x+y) or len(x)<len(y) or (len(x)+len(y))%2:
        return None
    odd = [v for v in x if v%2]
    if not odd:
        return None
    k = (len(x)+len(y))//2
    n = 2+2*k+sum(x)+sum(y)
    reserved = odd.pop()
    o2 = sum(v%2 for v in y)
    early = (len(odd)+o2+1)//2
    subset = base._build_symmetric_S_prefix_split(k,k-len(y),min(k-1,early),early-o2)
    if subset is None:
        return None
    high_a = {n-1-i for i in subset}
    seq = [v for i in range(1,k+1) for v in (n-1-i,i)]
    ax = iter(odd+[v for v in x if v%2==0])
    ay = iter(sorted(y,key=_weight))
    quota = {w:(next(ax) if w<=k or w in high_a else next(ay)) for w in seq[:-1]}
    quota[k] = reserved-1
    walk = _tail_path([quota[w] for w in seq])
    if not walk:
        return None
    edges = [(0,n),(0,n-k-2),(k,n-1)]
    for w in seq:
        edges.append((n if w<=k or w in high_a else n-k-2,w))
    return Spine(n,0,edges,k+1,n-k-3,[seq[j] for j in walk],quota)


def _bilateral(x: Branch, y: Branch) -> Spine | None:
    """Both L1 hubs are reached again while dispensing leaves to L2 stars."""
    p,q = x.count(0),y.count(0)
    a = [s for s in x if s]
    b = sorted((s for s in y if s),key=lambda s:s%2)
    if (len(a)!=2 or len(b)!=2 or p%2 or q<2 or q%2
            or not all(s%2 for s in a) or b[0]%2 or b[1]<2):
        return None
    n = 6+sum(x)+sum(y)+p+q
    edges = [(0,n),(0,n-2),(n,1),(n,3),(n-2,2),(n-2,n-1)]
    quota = {n:p,n-2:q,1:a[0],3:a[1],2:b[0],n-1:b[1]}
    path = [2,n,2,n-1,1,n-2,3,n-1]
    return Spine(n,0,edges,4,n-3,path,quota)


def _spine_route(bs, r):
    if len(bs)!=2:
        return None
    for x,y in (bs,bs[::-1]):
        z = _offset_spine(x,y,r)
        if z is not None:
            return "spine",("offset",z),0,0
        if r==0:
            p = x.count(0)
            pos = [s for s in x if s]
            types = {s%2:s for s in pos}
            for s in [0]+list(types.values()):
                if not s and not p:
                    continue
                rest = pos.copy()
                if s:
                    rest.remove(s)
                z = _offset_spine(tuple(rest),y,0)
                if z is not None:
                    return "spine",("offsetLift",z),p,s
    return None


def _repeat_graph(local: Graph, copies: int) -> Graph:
    """Alternating block shifts on the bipartition of a tree rooted at 0."""
    width = len(local)
    n = width * copies
    g = {i: set() for i in range(n+1)}
    frontier = [(0,-1,0)]
    while frontier:
        x,parent,parity = frontier.pop()
        for y in local[x]:
            if y == parent:
                continue
            frontier.append((y,x,1-parity))
            for i in range(copies):
                j = copies-1-i
                a,b = (i,j) if parity==0 else (j,i)
                _edge(g,a*width+x,b*width+y)
    for i in range(copies):
        _edge(g,n,i*width)
    return {n-x:{n-y for y in row} for x,row in g.items()}


def _two_star_cut(ss):
    """Exact 0-root criterion for two stars. The test uses divisibility and parity."""
    n = 2+sum(ss)
    for z in range(2,n//2+1):
        if n%z:
            continue
        for size in ss:
            rest = size-(n//z-2)
            if 0<=rest<z and (z%2==0 or rest%2==0):
                return z,rest
    return None


def _two_star_root(ss,z,rest):
    n = 2+sum(ss)
    v = n-z
    moved = set(range(2*z,n,z))
    for j in range(1,1+rest//2):
        moved.update((j,z-j))
    if rest%2:
        moved.add(z//2)
    g = {i:set() for i in range(n+1)}
    _edge(g,0,n)
    _edge(g,0,v)
    for j in range(1,n):
        if j!=z:
            _edge(g,n-j,v if j in moved else n)
    return g


def _rooted_mode(b: Branch):
    ss = tuple(s for s in b if s)
    p = len(b)-len(ss)
    if not ss:
        return None
    if len(set(ss))==1:
        return "equal",ss,p
    if len(ss)==2 and p==0:
        cut = _two_star_cut(ss)
        if cut is not None:
            return ("divisor",cut),ss,p
    use = int(len(ss)%2==0 and p>0)
    mode = base._check_lemma6_single_branch((use,ss))
    if mode:
        return (use,mode),ss,p-use
    return None


def _rooted(mode,ss,p):
    if mode=="star":
        g = {0:set()}
    elif mode=="equal":
        s = ss[0]
        g = _repeat_graph({i:({0} if i else set(range(1,s+1))) for i in range(s+1)},len(ss))
    elif mode[0]=="divisor":
        g = _two_star_root(ss,*mode[1])
    else:
        use,construction = mode
        big = base._build_lemma6_single_branch((use,ss),*construction)
        n = len(big)-1
        # Drop the initial edge of weight n and reflect the remaining labels.
        g = {n-i:{n-j for j in row if j} for i,row in big.items() if i}
    return base._apply_free_leaf_peeling(g,p)[0]


def _blocks(bs):
    """Equal size, mirror partners isomorphic, with one optional middle row."""
    if not bs:
        return None
    width = 1+len(bs[0])+sum(bs[0])
    rows = []
    middle = None
    for b,count in Counter(bs).items():
        if 1+len(b)+sum(b)!=width:
            return None
        mode = _rooted_mode(b) if any(b) else ("star",(),len(b))
        if mode is None:
            return None
        if count%2:
            if middle is not None:
                return None
            middle = mode
        rows.extend([mode]*(count//2))
    return width, rows+([middle] if middle is not None else []), len(bs)


def _block_graph(width, modes, count):
    n = width*count
    out = {x:set() for x in range(n+1)}
    for i,mode in enumerate(modes):
        j = count-1-i
        local = _rooted(*mode)
        frontier = [(0,-1)]
        while frontier:
            u,parent = frontier.pop()
            for v in local[u]:
                if v!=parent:
                    frontier.append((v,u))
                    _edge(out,i*width+u,j*width+v)
                    if i!=j:
                        _edge(out,j*width+u,i*width+v)
        _edge(out,n,i*width)
        if i!=j:
            _edge(out,n,j*width)
    return {n-u:{n-v for v in row} for u,row in out.items()}


def _two_shallow(z, t, r):
    """Shift the center using reflection of the entire neighbor set."""
    width = z[0]
    core = _block_graph(*z)
    n = len(core)-1
    c = n+r+1+width
    out = {i:set() for i in range(c+t+1)}
    for u,row in core.items():
        if u:
            for v in row:
                if v>u:
                    _edge(out,u+r+1,v+r+1)
                if not v:
                    _edge(out,u+r+1,c)
    for i in range(r+2):
        _edge(out,c,i)
    for x in range(n+r+2,c):
        _edge(out,r+1,x)
    for x in range(c+1,c+t+1):
        _edge(out,0,x)
    return out,c


def _zero_route(bs: list[Branch], first: Branch | None = None):
    """A structural test. Returns a construction descriptor before any edge is drawn."""
    if not bs or not any(any(b) for b in bs):
        return None
    d = len(bs)
    if bs.count(bs[0])==d:
        rooted = _rooted_mode(bs[0])
        if rooted is not None:
            return "repeat",(rooted,d)
    if first is None:
        z = _blocks(bs)
        if z:
            return "blocks",z
    if d==4 and first is None:
        f = _four_hubs(bs)
        if f is not None:
            return "four_hubs",f
    if d==2:
        for x,y in (bs,bs[::-1]):
            if first is None or first==x:
                z = _bilateral(x,y)
                if z is not None:
                    return "bilateral",z
    if d==2 and all(any(b) for b in bs):
        for x,y in ((bs[0],bs[1]),(bs[1],bs[0])):
            if (first is not None and first != x) or not all(y):
                continue
            m = len(x)+len(y)
            if m%2 or len(x)<len(y):
                continue
            if (m%4==0 and m>=8 and len(y)%2 and all(t and t%2==0 for t in x+y)
                    and not (m==8 and len(y)==1 and max(y)>2 and max(x)==2)):
                return "shift",(x,y)
            z = _equal_mixed(x,y)
            if z is not None:
                return "columns",z
            z = _reserve_mirror(x,y)
            if z is not None:
                return "reserved",z
            a = m//2+1
            length = sum(v%2 for b in bs for v in b)
            pre = (length+1)//2
            sz = base._build_symmetric_S_prefix_split(a,len(y),pre,sum(s%2 for s in y))
            if sz is None:
                continue
            support = set(sz)
            if any(w in support for w in range((m-x.count(0)+1)//2+1,a)):
                continue
            return "mirror", (_upstream_spec([x,y])[0],0,1,sz)
    if d>=4 and not d%2 and all(s and not s%2 for b in bs for s in b):
        e = [b for b in bs if not len(b)%2]
        o = [b for b in bs if len(b)%2]
        if first is not None and (first not in e or (d==6 and len(e)==4)):
            pass
        elif len(e)==d and d%4 == 0 :
            if first is not None:
                e.remove(first)
                e.insert(2,first)
            return "gap", e
        elif d==6 and len(e)==4 and first is None:
            return "six", bs
        elif 1 <= len(e) <= 4 and len(o)>=2 and min(map(len,o))>=3:
            if first is not None:
                e.remove(first)
                e.insert(0,first)
            return "three",o+e
        elif first is None and min(map(len,bs))>=2:
            mode = base._check_1C_even_m_even_s(bs)
            if mode is not None:
                return "oneC",(bs,mode)
    if first is None and d>=3 and d%2 and all(len(b)%2 and all(b) for b in bs):
        return "oddarms",bs
    if first is None and sum(map(len,bs))%2 and mixed_arms.classify(bs):
        return "mixed",bs
    p = _odd_span(bs, first)
    if p is not None:
        return "odd_span",p
    p = _layout(bs, first)
    if p is not None:
        return "layout",p
    if first is None:
        p = _pendant_pass(bs)
        if p is not None:
            return "excursion",p
    if first is None or d==1:
        a,stars = _upstream_spec(bs)
        v = base._classify_core_0_centered(a,stars)
        if v is not None:
            return "base",(a,stars,*v)
    return None


def _realize(z):
    name, args = z
    if name in ("layout","excursion","odd_span"):
        return _materialize(args)
    if name=="oddarms":
        return odd_arms.build(args)[0]
    if name=="mixed":
        return mixed_arms.build(args)[0]
    if name=="gap":
        return _all_even_quartets(args)
    if name=="six":
        return _six(args)
    if name=="three":
        return base._build_1C_even_m_even_s(args,"Thm1C_3vert")
    if name in ("bilateral","reserved","columns","four_hubs"):
        return _run_spine(args)[0]
    if name=="shift":
        return _shifted_mirror(*args)
    if name=="blocks":
        return _block_graph(*args)
    if name=="repeat":
        return _repeat_graph(_rooted(*args[0]),args[1])
    if name=="mirror":
        return base._build_2C_mirror_split(*args)
    if name=="oneC":
        return base._build_1C_even_m_even_s(*args)
    if name=="base":
        return base._execute_core_0_centered(*args)
    raise AssertionError(name)


# Four two-star branches have the owner pattern A B B C A D D C.
# Columns are counts of OO, OE, EE. A final 8 denotes a reusable exit.
_PAIR_BLOCK = {
    '400': ('11111111', '012345678'),
    '310': ('11111112', '01234567'),
    '301': ('11121112', '01234365478'),
    '220': ('11211121', '01232543678'),
    '211': ('11111222', '0123456765'),
    '202': ('12211221', '01214365678'),
    '130': ('11211122', '0123254367'),
    '121': ('11112222', '01234547678'),
    '112': ('11122222', '0123436567'),
    '103': ('12221222', '012143252763'),
    '040': ('11212212', '0123254365478'),
    '031': ('11222122', '01232547674'),
    '022': ('21222122', '010321234165478'),
    '013': ('12222222', '012143456765'),
    '004': ('22222222', '0103234547678'),
}


def _pair_word(p, q, r):
    """Select the branch to shorten, the retained parity and the walk on all stars."""
    d=p+q+r
    assert d>=3 and d%2
    length=2*d-1
    if p+q==0:
        return 2,2,'2'*length,list(range(length))+list(range(length-2,-1,-1))
    if d%4==1:
        first,keep=(0 if p else 1),1
        word,walk='1',[0]
    elif p>=2 and p+q>=3:
        p-=2
        first,keep=(0 if p else 1),1
        word,walk='11111',list(range(5))
    elif p and r and p+q>=2:
        p-=1
        r-=1
        first,keep=(0 if p else 1),1
        word,walk='21112',[0,1,0,3,2,1,4]
    elif q and r and q+r>=3:
        q-=1
        r-=1
        first,keep=(1 if q else 2),2
        word,walk='12222',[0,1,2,1,4,3,4]
    elif r==0:
        # A mixed pair on either side of the singleton, then identical mixed blocks.
        word='11122'+'22111122'*((d-3)//4)
        return (0 if p else 1),1,word,_tail_path(list(map(int,word)))
    else:
        assert p==1 and q==0
        word='22112'+'2'*(length-5)
        if d==3:
            return 2,2,word,[0,1,0,3,2,1,4,1]
        tail=_tail_path([2]*(length-6))
        return 2,2,word,[0,1,0,3,2,5,4,5]+[6+i for i in tail]

    left=[p,q,r]
    left[first]-=1
    groups=[]
    for i,name in enumerate(('400','040','004')):
        groups.extend([name]*(left[i]//4))
        left[i]%=4
    if sum(left)==8:
        groups.append('220')
        left[0]-=2
        left[1]-=2
    if sum(left):
        assert min(left)>=0 and sum(left)==4
        groups.append(''.join(map(str,left)))
    for j,key in enumerate(groups):
        pattern,route=_PAIR_BLOCK[key]
        if route.endswith('8'):
            route=route[:-1]
        elif j!=len(groups)-1:
            raise AssertionError('terminal block inside a walk')
        offset=len(word)
        walk.extend(offset+int(c) for c in route)
        word+=pattern
    assert len(word)==length
    return first,keep,word,walk


def _odd_pairs(bs):
    """Any odd number of two-star branches, with independent positive star sizes."""
    bins=[[],[],[]]
    for b in bs:
        bins[sum(s%2==0 for s in b)].append(tuple(sorted(b,key=_weight)))
    first,keep,word,walk=_pair_word(*map(len,bins))
    pair=bins[first].pop()
    x=keep-1
    retained,deleted=pair[x],pair[1-x]
    d=len(bs)
    n=3*d-1+sum(map(sum,bs))-deleted
    q=d//2
    # The singleton is at n. Each subsequent pair reverses the active column.
    tb=base.TransferBag(n)
    tb.step(n,d)
    tb.step(1,1)
    for i in range(1,q+1):
        u,v,z=(i,n-i,n-i-1) if i%2 else (n-i,i,i+1)
        tb.step(v,1)
        tb.step(u,2)
        tb.step(z,1)
    seq=[q+1+i//2 if i%2==q%2 else n-q-1-i//2 for i in range(2*d-1)]
    rank={s:j for j,s in enumerate(seq)}
    quotas={}
    for hub in sorted(tb.adj[0]):
        children=sorted(tb.adj[hub]-{0},key=rank.get)
        if hub==n:
            quotas[children[0]]=retained
        else:
            t=sum(word[rank[v]]=='2' for v in children)
            quotas.update(zip(sorted(children,key=lambda v:word[rank[v]]),bins[t].pop()))
    assert tb.cur==seq[0] and all(2-quotas[v]%2==int(word[i]) for i,v in enumerate(seq))
    _deposit_walk(tb,[seq[i] for i in walk],quotas)
    return _lift(tb.adj,0,deleted)


def _select(bs, r):
    z = _zero_route(bs)
    if z is not None:
        return "center",z,r,0
    for i,b in enumerate(bs):
        stars = [s for s in b if s]
        if len(stars)<=1:
            z = _zero_route(bs[:i]+bs[i+1:])
            if z is not None:
                return "wrap",z,b.count(0),sum(stars)
    # Two height-two stars can be attached when one has size width-1.
    active = [b for b in bs if any(b)]
    width = 1+len(active[0])+sum(active[0])
    special = (0,)*(width-1)
    if special in bs:
        rest = bs.copy()
        rest.remove(special)
        for i,b in enumerate(rest):
            if not any(b):
                z = _blocks(rest[:i]+rest[i+1:])
                if z:
                    return "double",("blocks",z),len(b),0
    if r==0 and len(bs)%2 and all(len(b)==2 and all(b) for b in bs):
        return "pairs",("odd",bs),0,0
    if r==0 and len(bs)>=4 and all(len(b)%2 and all(b) for b in bs):
        return "oddarms",("full",bs),0,0
    if r==0 and len(bs)==3 and all(b and all(b) for b in bs):
        return "triple",("complete",bs),0,0
    if r==0:
        rule=mixed_arms.classify(bs)
        if rule:
            return "mixed",(rule,bs),0,0
        for i,b in enumerate(bs):
            p = b.count(0)
            positive = tuple(x for x in b if x)
            # Deleting one star changes just its parity type in the remaining
            # multiset. There are at most two such classes, plus deletion of leaves.
            types = {}
            for x in positive:
                types[x%2]=x
            for x in [0]+list(types.values()):
                rest = list(positive)
                if x:
                    rest.remove(x)
                for keep in (0,1):
                    if keep>p or (not x and keep==p):
                        continue
                    first = tuple(rest)+(0,)*keep
                    if not first:
                        continue
                    z = _zero_route([first]+bs[:i]+bs[i+1:],first)
                    if z is not None:
                        return "lift",z,p-keep,x
    loop = pendant_loops.select(bs,r)
    if loop:
        return "loop",("layer",loop),0,0
    if four_hubs.matches(bs):
        return "fourhub",("mixed",bs),0,0
    graft = alpha_rows.select(bs)
    if graft:
        return "graft",graft,0,0
    z = _spine_route(bs,r)
    if z is not None:
        return z
    h = 1+len(bs)+sum(sum(s>0 for s in b) for b in bs)
    if h<=pendant.LIMIT:
        return "internal",("h"+str(h),bs),0,0
    if len(active)==2:
        return "lobster",("batches",bs),0,0
    compact=pendant.compact_rule(bs,r)
    if compact:
        return "internal",("compact",compact),0,0
    if pendant.has_extra(bs,r):
        return "internal",("complete",bs),0,0
    if h<=16:
        for i,b in enumerate(bs):
            active = sum(x>0 for x in b)
            if active>1:
                continue
            core = bs[:i]+bs[i+1:]
            if sum(any(bb) for bb in core)>=2 and pendant.center_zero(core):
                return "internal",("wrap",core),b.count(0),sum(b)
    return None


def _select_with_skiptape(bs, r):
    res = _select(bs, r)
    if res is not None:
        return res
    s62 = superdock62.select(tuple(bs), r)
    if s62 is not None:
        return "superdock62", s62, 0, 0
    st = skip_tape.select(tuple(bs), r)
    if st is not None:
        return "skiptape", st, 0, 0
    kc = kcut_closure.select(tuple(bs), r)
    if kc is not None:
        return "kcut", kc, 0, 0
    df = doubled_forest.select(tuple(bs), r)
    if df is not None:
        return "doubled", df, 0, 0
    kc_df = kcut_closure.select_over_doubled(tuple(bs), r)
    if kc_df is not None:
        return "kcut", kc_df, 0, 0
    sr = shift_reflect.select(tuple(bs), r)
    if sr is not None:
        return "shiftreflect", sr, 0, 0
    kc_sr = kcut_closure.select_over_shift_reflect(tuple(bs), r)
    if kc_sr is not None:
        return "kcut", kc_sr, 0, 0
    tc = two_cursor.select(tuple(bs), r)
    if tc is not None:
        return "twocursor", tc, 0, 0
    kc_tc = kcut_closure.select_over_two_cursor(tuple(bs), r)
    if kc_tc is not None:
        return "kcut", kc_tc, 0, 0
    s62e = superdock62_ext.select(tuple(bs), r)
    if s62e is not None:
        return "superdock62ext", s62e, 0, 0
    sre = shift_reflect_ext.select(tuple(bs), r)
    if sre is not None:
        return "shiftreflectext", sre, 0, 0
    tcs = two_cursor_stretch.select(tuple(bs), r)
    if tcs is not None:
        return "twocursorstretch", tcs, 0, 0
    ag = alpha_glue.select(tuple(bs), r)
    if ag is not None:
        return "alphaglue", ag, 0, 0
    od = odd_degree.select(bs, r)
    if od is not None:
        return "odddegree", od, 0, 0
    if r and len(bs) >= 6 and len(bs) % 2 == 0:
        one = superdock62_one.plan([*bs, ()])
        if one is not None:
            one.restore += r-1
            return "sd62one", ("three_even_rows", one), 0, 0
    if r <= 4:
        rows = [*bs]+[()]*r
        if superdock62_center.hypothesis(rows) and all(0 not in row for row in bs):
            return "sd62", ("positive", rows), 0, 0
    return None


def _parse(edge_list):
    c, aa, bb, rr = base._parse_diameter6_tree(edge_list)
    bs = [tuple(sorted(len(leaves) for _,leaves in stars))+(0,)*len(p)
          for _,p,stars in aa]+[(0,)*len(xs) for _,xs in bb]
    return (c,aa,bb,rr),sorted(bs,key=_branch_key)


def classify_theorem_case(edges: Iterable[Edge]) -> str | None:
    es = list(edges)
    old = base.classify_theorem_case(es)
    if old:
        return old
    orig, bs = _parse(es)
    route = _select_with_skiptape(bs,len(orig[-1]))
    if route:
        return route[0]+"_"+route[1][0]
    return None


def is_in_theorem_scope(edges: Iterable[Edge]) -> bool:
    return classify_theorem_case(edges) is not None


def _construct_from_route(es: list[Edge], orig, bs, r, route) -> dict[Hashable,int]:
    kind, z, p, s = route
    if kind == "sd62":
        edges = superdock62_center.positive(z[1])
        graph = {v: set() for v in range(len(edges)+1)}
        for a, b in edges:
            _edge(graph, a, b)
        return base._map_labeled_adj_to_original(*orig, graph, 0)
    if kind in ("odddegree", "sd62one"):
        return base._map_labeled_adj_to_original(*orig,*odd_degree.build(z))
    if kind=="alphaglue":
        return base._map_labeled_adj_to_original(*orig,*alpha_glue.build(z))
    if kind=="twocursorstretch":
        return base._map_labeled_adj_to_original(*orig,*two_cursor_stretch.build(z))
    if kind=="shiftreflectext":
        return base._map_labeled_adj_to_original(*orig,*shift_reflect_ext.build(z))
    if kind=="superdock62ext":
        return base._map_labeled_adj_to_original(*orig,*superdock62_ext.build(z))
    if kind=="twocursor":
        return base._map_labeled_adj_to_original(*orig,*two_cursor.build(z))
    if kind=="shiftreflect":
        return base._map_labeled_adj_to_original(*orig,*shift_reflect.build(z))
    if kind=="doubled":
        return base._map_labeled_adj_to_original(*orig,*doubled_forest.build(z))
    if kind=="kcut":
        return base._map_labeled_adj_to_original(*orig,*kcut_closure.build(z))
    if kind=="skiptape":
        return base._map_labeled_adj_to_original(*orig,*skip_tape.build(z))
    if kind=="superdock62":
        return base._map_labeled_adj_to_original(*orig,*superdock62.build(z))
    if kind=="oddarms":
        return base._map_labeled_adj_to_original(*orig,*odd_arms.build(bs))
    if kind=="triple":
        return base._map_labeled_adj_to_original(*orig,*three_arms.build(bs))
    if kind=="mixed":
        return base._map_labeled_adj_to_original(*orig,*mixed_arms.build(bs))
    if kind=="loop":
        return base._map_labeled_adj_to_original(*orig,*pendant_loops.build(z[1]))
    if kind=="fourhub":
        return base._map_labeled_adj_to_original(*orig,*four_hubs.build(bs,r))
    if kind=="graft":
        return base._map_labeled_adj_to_original(*orig,*alpha_rows.build(z,r))
    if kind=="lobster":
        return base._map_labeled_adj_to_original(*orig,*lobster.build(bs,r))
    if kind=="pairs":
        return base._map_labeled_adj_to_original(*orig,*_odd_pairs(bs))
    if kind=="double":
        g,c = _two_shallow(z[1],p,r)
        return base._map_labeled_adj_to_original(*orig,g,c)
    if kind=="internal":
        if z[0]=="compact":
            g,c = pendant._realize(*z[1])
        elif z[0]=="wrap":
            core,c = pendant.build(z[1],0)
            assert c==0
            g,c = base._apply_general_alpha_wrapping(core,p,s,r)
        else:
            g,c = pendant.build(bs,r)
        return base._map_labeled_adj_to_original(*orig,g,c)
    if kind=="spine":
        g,c = _run_spine(z[1])
        if p or s:
            g,shift = _lift(g,p,s)
            c += shift
        return base._map_labeled_adj_to_original(*orig,g,c)
    g = _realize(z)
    if kind=="lift":
        g,c = _lift(g,p,s)
    elif kind=="wrap":
        g,c = base._apply_general_alpha_wrapping(g,p,s,r)
    else:
        g,c = base._apply_free_leaf_peeling(g,p)
    return base._map_labeled_adj_to_original(*orig,g,c)


def _construct_without_skiptape(edges: Iterable[Edge]) -> dict[Hashable,int] | None:
    es = list(edges)
    if base.is_in_theorem_scope(es):
        return base.construct_graceful_labeling(es)
    orig, bs = _parse(es)
    r = len(orig[-1])
    route = _select(bs, r)
    if route is None:
        return None
    return _construct_from_route(es, orig, bs, r, route)


def construct_graceful_labeling(edges: Iterable[Edge]) -> dict[Hashable,int]:
    """Reject outside the stated sufficient conditions. No unproved fallback."""
    es = list(edges)
    if base.is_in_theorem_scope(es):
        return base.construct_graceful_labeling(es)
    orig, bs = _parse(es)
    r = len(orig[-1])
    route = _select_with_skiptape(bs,r)
    if route is None:
        raise ValueError(f"Outside the proved profiles: {bs!r}, r={r}")
    return _construct_from_route(es, orig, bs, r, route)
