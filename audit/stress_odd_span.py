"""Theorem H. Audit disjoint length profiles and independent odd demands."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proofs import extended_labeling as ext
from stress_extensions import check_branches
from adversarial_generator import build_diameter6_edges
from verify_graceful import verify_graceful_labeling


def check_plan(p, bs):
    # Reconstruct from the paid intervals directly. Do not move a whole bag
    # at each transition. Independently check all edge weights and all arms.
    g = {i:set() for i in range(p.n+1)}
    left,right,cur = 1,p.n,0

    def give(t):
        assert t!=cur
        g[cur].add(t)
        g[t].add(cur)

    def forward(y,t):
        nonlocal left,right,cur
        d = cur+y-left-right
        assert abs(d)<=t<=right-left+1 and (d+t)%2==0
        for _ in range((t+d)//2):
            give(left)
            left+=1
        for _ in range((t-d)//2):
            give(right)
            right-=1
        cur=y
        assert not left<=cur<=right

    for y,t in p.steps:
        forward(y,t)
    assert cur==p.tail[0]
    quota = dict(zip(p.chain,p.sizes))
    count = Counter(p.tail)
    for y in p.tail[1:]:
        count[cur]-=1
        cost = abs(cur+y-left-right) if count[cur] else quota[cur]
        quota[cur]-=cost
        assert quota[cur]>=0
        forward(y,cost)
    assert right-left+1==quota[cur]
    for t in range(left,right+1):
        give(t)
    check_branches(g,0,bs,0)


def check_api(bs):
    edges = build_diameter6_edges(0, [], [(0,b) for b in bs])
    labels = ext.construct_graceful_labeling(edges)
    report = verify_graceful_labeling(edges,labels,expected_diameter=6)
    assert report.valid, (bs,report)


def main():
    rng=Random(20261213)
    total=direct=api=0
    for d in range(3,14):
        for shape in combinations_with_replacement(range(1,7),d):
            bs=[tuple(3+2*rng.randrange(4) for _ in range(x)) for x in shape]
            assert ext._select(bs,0) is not None, shape
            total+=1
            plan=ext._odd_span(bs)
            if plan is not None:
                check_plan(plan,bs)
                direct+=1
            if d<=8 or total%89==0:
                check_api(bs)
                api+=1
    print('Distinct branch length profiles covered',total,flush=True)
    print('New plans verified directly within these profiles',direct,flush=True)
    print('Public API results independently verified within these profiles',api,flush=True)
    # A shortened odd arm can be the smallest of four equal-length arms.
    # It is prescribed at the maximum and must not be assigned to the last slot.
    for x in (3,5,9,15):
        check_api([(x,x,x),(5,5),(7,7),(9,9)])
    print('Endpoint assignment regressions verified',4,flush=True)
    more=0
    for trial in range(3000):
        d=rng.randrange(3,26)
        sizes=[rng.randint(1,10)*(2 if trial%4<2 else 1) for _ in range(d)]
        bs=[tuple(1+2*rng.randrange(5) for _ in range(size)) for size in sizes]
        if trial%4==1:
            bs[0]=tuple(1+rng.randrange(7) for _ in bs[0])
        p=ext._odd_span(bs)
        if p is not None:
            check_plan(p,bs)
            more+=1
    print('Additional applicable plans verified within 3000 mixed-size trials',more)
    assert total==27104 and more>0
    print('PASS')


if __name__=='__main__':
    main()
