"""Independent label checks for I, J, K. Run with assertions enabled."""
from itertools import combinations_with_replacement as multisets
from pathlib import Path
from random import Random
from collections import Counter
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from adversarial_generator import generate_adversarial_suite, permute_vertex_ids
from verify_graceful import verify_graceful_labeling
from stress_extensions import check_branches
from proofs import odd_arms as odd
from proofs import mixed_arms as mixed
from proofs import alpha_rows as rows
from proofs import extended_labeling as ext


def test_odd(bs,draw):
    order,deleted,special,tape=odd.plan(bs)
    n=len(tape.word)
    assert sum(map(len,bs))==n+int(bool(deleted))
    s=tape.walk
    assert s[0]==0 and set(s)==set(range(n))
    cost=[0]*n
    for a,b,d in zip([-1]+s,s,s[1:]):
        assert (b-a)%2 and (d-b)%2
        cost[b]+=abs(a-d)//2
    for i,t in enumerate(map(int,tape.word)):
        if i==s[-1]:
            assert cost[i]<t
        else:
            assert cost[i]<=t and (cost[i]-t)%2==0
    if special:
        a,b,c,d=order
        word='11'+'2'*(len(d)-1)+'11121'+'2'*(len(c)-2)+'12'+'1'*(len(a)+len(b)-7)+'2'
        assert word==''.join(tape.word)
        draw=True
    else:
        if len(bs)%2:
            owners=[i for i,b in enumerate(order) for _ in b]
        else:
            a,b,c=map(len,order[:3])
            owners=[0]*a+[2,1]+[2]*(c-2)+[1,2]+[1]*(b-2)+[i for i in range(3,len(bs)) for _ in order[i]]
        cnt=[0]*len(bs)
        for i,val in enumerate(tape.word):
            cnt[owners[i]]+=int(val=='2')
        assert cnt==[odd.counts(b)[1] for b in order]
    if draw and len(bs)>=3:
        check_branches(*odd.build(bs),bs,0)
        return 1
    return 0


def stress_odd():
    rng=Random(2033)
    _,data=odd._data()
    def make(i,j):
        (x,y),grow=data['keys'][i]
        a,b=x%2,y%4
        if a+b<3:
            if x>=2:
                a+=2
            else:
                b+=4
        if grow:
            if x-a==2:
                x+=2*(1+j%2)
            if y-b==4:
                y+=4*(1+j%2)
        arm=(1,)*x+(2,)*y
        assert odd._key(arm)==i
        return arm
    even=odd_count=draws=0
    for name in data['index']:
        if len(name)==5:
            continue
        bs=[make(odd.DIGITS.index(k),even) for k in name]
        draws+=test_odd(bs,even%175==0 or len(name)==6)
        even+=1
    for n in range(1,12,2):
        for e in multisets(range(8),n):
            bs=[(1,)*((x+1)%2+2*rng.randrange(3))+(2,)*x for x in e]
            draws+=test_odd(bs,odd_count%601==0)
            odd_count+=1
    for i in range(4000):
        n=rng.randint(3,20)
        bs=[tuple(rng.randint(1,8) for j in range(rng.randrange(3,16,2))) for t in range(n)]
        draws+=test_odd(bs,i%97==0)
    for n in range(4,20,2):
        bs=[(4,),(3,)]+[(1,3,2)]*(n-2)
        check_branches(*odd.build(bs),bs,0)
        draws+=1
    print('I tapes',even,'even,',odd_count,'odd, 4000 random. I graph checks',draws,flush=True)


def stress_mixed():
    rng=Random(1406)
    def make(odd_length):
        if odd_length:
            x,y=rng.choice([(1,2),(2,1),(2,3),(1,4)])
        else:
            x,y=rng.choice([(1,1),(1,1),(1,1),(2,2),(2,4),(1,3)])
        x+=rng.choice((0,0,0,2,4))
        y+=rng.choice((0,0,0,4))
        return (1,)*x+(2,)*y
    for rep in range(4000):
        d=rng.randrange(3,22,2)
        k=rng.randint(0,d)
        bs=[make(True) for _ in range(k)]+[make(False) if rep%3 else (2,1) for _ in range(d-k)]
        check_branches(*mixed.build(bs),bs,0)
    # Exercise the public dispatcher with an input from each rule domain.
    # The independent checker verifies every rule, even if several are applicable.
    total=0
    for name,items in mixed._data().items():
        for word in items:
            bs=[(1,)*int(x)+(2,)*int(y) for x,y in zip(word[::2],word[1::2])]
            if name in ('Q0','Q1'):
                bs=[(1,2,2) if name=='Q0' else (1,1,2)]+[(1,2)]*2+bs
            if name in ('P','S'):
                bs+=[(1,1,2)]+[(1,2)]*(2 if name=='P' else 4)
            if name=='Y':
                bs=[(1,2)]*3+bs*3
            if name in ('V','W'):
                p=mixed._Plan()
                p.add(name,bs)
                rule=mixed._five(bs)
                assert rule and rule[0]==name
            check_branches(*mixed.build(bs),bs,0)
            total+=1
    print('J graph checks 4000 random and',total,'inputs from rule domains',flush=True)


def stress_hosts():
    count=0
    for t in range(1,14):
        for key,sh,ss,p in [('single',[t],[t+4],0),('single',[t],[t],8)]+[
            ('fan',[2,3],[1]*(m-1)+[t],0) for m in (3,4,5)]+[
            ('fan',[2,3],[1]*m,t) for m in (3,4,5)]:
            l,h,e=rows._outside(key,sh,ss,p)
            assert sorted(y-x for x,y in e)==list(range(1-l,h))
            active=[(3,)]*3+[tuple(ss)+(0,)*p]
            bs=active+[(0,)*k for k in sh]
            core=rows._centered(active[:-1])
            g,c=rows.build((key,(core,sh,ss,p)),t)
            check_branches(g,c,bs,t)
            count+=1
    for j in range(1,12):
        for n in range(2,11):
            for local,a in [((1,1,2*j),1),((1,1,2*j),2*j+4),((j,),j),((j,3,0,0),j)]:
                deep=[local]*n
                plan=rows._paired(deep,a)
                assert plan
                g,c=rows.two_stars(plan,a,j,j+2)
                check_branches(g,c,deep+[(0,)*a,(0,)*j],j+2)
                count+=1
    # Mixed row modes of the same width, with one unpaired row.
    bs=[(6,)]*2+[(1,1,2)]*3
    check_branches(*rows.two_stars(rows._paired(bs,1),1,5,2),bs+[(0,),(0,)*5],2)
    print('K graph checks',count+1,flush=True)


def stress_public():
    counts=Counter()
    for j,t in enumerate(generate_adversarial_suite()):
        es=permute_vertex_ids(t.edges,8003+j,shift=113)
        orig,bs=ext._parse(es)
        full=not orig[-1] and all(all(b) for b in bs)
        if full:
            counts['complete']+=1
            assert ext.is_in_theorem_scope(es)
        for key,cond,module in [('I',full and all(len(b)%2 for b in bs),odd),
                                ('J+',full and mixed.classify(bs),mixed)]:
            if cond:
                counts[key]+=1
                f=module.construct_graceful_labeling(es)
                assert verify_graceful_labeling(es,f,expected_diameter=6).valid
        rule=rows.select(bs)
        if rule:
            counts['K']+=1
            f=ext.base._map_labeled_adj_to_original(*orig,*rows.build(rule,len(orig[-1])))
            assert verify_graceful_labeling(es,f,expected_diameter=6).valid
    print('Adversarial checks, overlapping scopes',dict(counts))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    stress_odd()
    stress_mixed()
    stress_hosts()
    stress_public()
