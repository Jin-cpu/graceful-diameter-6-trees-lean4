"""Additional reproducible tests. Run from the repository root with Python 3.10+."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from adversarial_generator import build_diameter6_edges as build
from verify_graceful import verify_graceful_labeling
from check_pendant import shapes, profiles, extra_profiles
from proofs import extended_labeling as ext
from proofs import pendant


def check_branches(g, c, expected, r):
    n = len(g) - 1
    assert set(g) == set(range(n+1))
    assert all(i in g[j] for i in g for j in g[i])
    assert sorted(x-y for x in g for y in g[x] if y<x) == list(range(1,n+1))
    got = [tuple(sorted(len(g[w])-1 for w in g[u] if w!=c)) for u in g[c]]
    assert sorted(got)==sorted([tuple(sorted(b)) for b in expected]+[()]*r)


def stress_orthants():
    count = 0
    for h in range(5,pendant.LIMIT+1):
        for a in shapes(h):
            for name,w,fixed in profiles(a):
                for inc in (False,True):
                    v = [x+2*(1+(7*i+count)%11) if x and inc and i!=fixed else x
                         for i,x in enumerate(w)]
                    k = 1+len(a)
                    bs = []
                    for i,m in enumerate(a,1):
                        bs.append(tuple(v[k:k+m])+(0,)*v[i])
                        k += m
                    g,c = pendant.build(bs[::-1],v[0])
                    check_branches(g,c,bs,v[0])
                    count += 1
    print('Symbolic rules instantiated and checked',count,flush=True)


def stress_complete():
    count=0
    for h in range(5,18):
        for shape in shapes(h):
            if not all(shape) or sum(shape)>8:
                continue
            for key,minimum,_ in extra_profiles(shape):
                count+=1
                for inc in (False,True):
                    values=[v+2*(1+(i+count)%7) if inc and v else v
                            for i,v in enumerate(minimum)]
                    start=1+len(shape)
                    bs=[]
                    for k in shape:
                        bs.append(tuple(values[start:start+k]))
                        start+=k
                    ed=build(0,[],[(0,b) for b in bs])
                    assert ext.is_in_theorem_scope(ed),key
                    label=ext.construct_graceful_labeling(ed)
                    assert verify_graceful_labeling(ed,label,expected_diameter=6).valid,key
                    if h>11 and ext.pendant.has_extra(bs,0):
                        g,c=ext.pendant.build(bs,0)
                        check_branches(g,c,bs,0)
    print('Complete trees with M<=8, distinct classes and total instantiations',count,2*count,flush=True)


def stress_unbounded():
    rng = Random(3345)
    counts = Counter()

    def verify(bs,group):
        edges = build(0,[],[(0,b) for b in bs])
        assert ext.classify_theorem_case(edges),bs
        labeling = ext.construct_graceful_labeling(edges)
        check = verify_graceful_labeling(edges,labeling,expected_diameter=6)
        assert check.valid,(bs,check)
        counts[group]+=1

    for u in range(1,30):
        for v in range(1,u+1):
            for j in (0,1,2,u):
                for k in (0,1,v):
                    verify([(4,)*min(j,u)+(2,)*max(0,u-j),(4,)*k+(2,)*(v-k)],'even')
    for _ in range(900):
        d = rng.randrange(2,16)
        bs = [tuple(rng.randrange(1,5)*2 for _ in range(rng.randrange(1,10))) for _ in range(d)]
        verify(bs,'even')
    for _ in range(500):
        d = rng.randrange(3,18,2)
        bs = [tuple(rng.randrange(1,5)*2-1 for _ in range(rng.randrange(1,10))) for _ in range(d)]
        verify(bs,'odd with odd branch count')
    for a in range(1,101):
        for b in range(1,a+1):
            x = tuple((1,3,7)[j%3] for j in range(a))
            y = (1,)*b
            verify([x,y],'odd with two branches')
            if (a+b)%2==0:
                z = ext._reserve_mirror(x,y)
                if z is not None:
                    check_branches(ext._run_spine(z)[0],0,[x,y],0)
                    counts['direct reserved mirror']+=1
    for k in range(3,34,2):
        for a in range(3,k+1):
            for b in range(a-2):
                d=a-b
                if d%4 not in (0,3):
                    continue
                t=(d-3)//4
                x=(1,)*(a-t)+(3,)*t+(4,)*(k-a)
                y=(1,)*b+(2,)*(k-b)
                z=ext._equal_mixed(x,y)
                assert z is not None
                g,c=ext._run_spine(z)
                check_branches(g,c,[x,y],0)
                counts['direct mixed columns']+=1
    for d in (1,2,3,4,5,8):
        for t in (1,2,8):
            for r in (0,1,2,7):
                # Different branches of size 7. Non-branch vertices may be shallow stars.
                bs = [(2,2),(1,1,1)]*(2*d)+[(0,)*6]
                z = ext._blocks(bs)
                g,c = ext._two_shallow(z,t,r)
                check_branches(g,c,bs+[(0,)*6,(0,)*t],r)
                counts['double wrap']+=1
    for a in range(1,81):
        for b in range(1,a+1):
            cut = ext._two_star_cut((a,b))
            if cut:
                g = ext._two_star_root((a,b),*cut)
                check_branches(g,0,[(0,)*a,(0,)*b],0)
                counts['divisor']+=1
    for k in range(1,100):
        bs=[(1,),(3,),(5,),(1,3)*k]
        z=ext._four_hubs(bs)
        assert z is not None
        g,c=ext._run_spine(z)
        check_branches(g,c,bs,0)
        counts['direct four hubs']+=1
    for d in range(4,41,4):
        for m in range(1,33):
            bs = [(2,)*(2*m)] + [(2,2)]*(d-2) + [(4,)*(2*(33-m))]
            g = ext._all_even_quartets(bs)
            check_branches(g,0,bs,0)
            counts['direct quartet']+=1
    print('Unbounded families instantiated and checked',dict(counts),flush=True)


def check_pair_blocks():
    """Verify the 15 printed parity identities and their boundary conditions."""
    seen=set()
    for name,(types,route) in ext._PAIR_BLOCK.items():
        capacities=list(map(int,types))
        pattern='ABBCADDC'
        kinds=[sum(capacities[i]==2 for i in range(8) if pattern[i]==v)
               for v in 'ABCD']
        tally=tuple(kinds.count(i) for i in range(3))
        assert tally==tuple(map(int,name)) and tally not in seen
        seen.add(tally)
        if name in ('400','040','004','220'):
            assert route.endswith('78')
        for terminal in (True,False):
            path=list(map(int,route))
            if terminal and path[-1]==8:
                path.pop()
            elif not terminal and path[-1]!=8:
                continue
            assert set(path)==set(range(8+int(not terminal))) and path[0]==0
            if not terminal:
                assert path[-2:]==[7,8] and 8 not in path[:-1]
            remaining=capacities.copy()
            for u,x,y in zip([-1]+path,path,path[1:]):
                assert (x+y)%2==1
                remaining[x]-=abs(y-u)//2
            for i,t in enumerate(remaining):
                assert t>=0 and (t>0 if path[-1]==i else t%2==0)
    assert len(seen)==15
    print('Paired-branch block identities checked',len(seen),flush=True)


def stress_pairs():
    count=0
    for d in range(3,36,2):
        for p in range(d+1):
            for q in range(d+1-p):
                r=d-p-q
                for big in (0,2):
                    bs=[(1,1+big)]*p+[(2,1+2*big)]*q+[(2+big,2+3*big)]*r
                    g,c=ext._odd_pairs(bs)
                    check_branches(g,c,bs,0)
                    count+=1
    print('Odd number of two-star branches, through 35 branches',count,flush=True)


def check_two_star():
    """Offline necessity check. With the root at zero, one child must be n."""
    count=0
    for n in range(4,17):
        valid=set()
        for other in range(1,n):
            labels=[u for u in range(1,n) if u!=other]
            for mask in range(1,(1<<len(labels))-1):
                k=mask.bit_count()
                sizes=tuple(sorted((k,n-2-k)))
                if sizes in valid:
                    continue
                diffs={n,other}
                for i,x in enumerate(labels):
                    delta=abs((other if mask>>i&1 else n)-x)
                    if delta in diffs:
                        break
                    diffs.add(delta)
                if len(diffs)==n:
                    valid.add(sizes)
        for a in range(1,(n-2)//2+1):
            pair=(a,n-2-a)
            assert (pair in valid)==(ext._two_star_cut(pair) is not None)
            count+=1
    print('Local two-star criterion, exhaustive through 16 edges',count,flush=True)


if __name__=='__main__':
    check_pair_blocks()
    check_two_star()
    stress_pairs()
    stress_complete()
    stress_orthants()
    stress_unbounded()
