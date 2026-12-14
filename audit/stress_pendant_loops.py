"""Parametric tests of Theorem N, with labeled-edge and vertex-map checks."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from audit_extensions import check_graph
from adversarial_generator import build_diameter6_edges, permute_vertex_ids
from stress_extensions import check_branches
from proofs import pendant_loops as loops, extended_labeling as ext
from proofs.construct_labeling import _map_labeled_adj_to_original
from verify_graceful import verify_graceful_labeling


def main():
    rng = Random(112)
    stats = Counter()

    def test(bs,r,required=False):
        plan = loops.select(bs,r)
        if not plan:
            if required:
                raise ValueError((bs,r))
            return
        g,c = loops.build(plan)
        check_branches(g,c,bs,r)
        stats['all'] += 1
        stats['required'] += int(required)
        stats['high'] += loops._schedule(plan.order)[2]>len(plan.order)
        stats['wrapper'] += int(bool(plan.wrapped))
        if stats['all']%8==1:
            rows = [(b.count(0),[s for s in b if s]) for b in bs if any(b)]
            ed = build_diameter6_edges(r,[len(b) for b in bs if not any(b)],rows)
            ed = permute_vertex_ids(ed,91003+stats['all'],shift=1017)
            root,_ = ext._parse(ed)
            labels = _map_labeled_adj_to_original(*root,g,c)
            if not verify_graceful_labeling(ed,labels,expected_diameter=6).valid:
                raise ValueError(bs)
            check_graph(ed,stats['all'])
            stats['external'] += 1
            stats['via_loop'] += ext.classify_theorem_case(ed)=='loop_layer'

    test([(1,2,3,0,0),(1,2,0,0),(1,2,0,0)],2,True)
    for d in (3,5,7,9):
        for e in range(0,d,2):
            for a,b in [((1,2,3),(1,2)),((2,2,1),(2,4,1,3)),((1,),(5,1)),((2,4,2),(2,8))]:
                for k in range(9):
                    for h in range(k+1):
                        if h//2%2 and k==h:
                            continue
                        fee = 2*((h//2+1)//2)
                        p = 2+fee
                        arms = [a+(0,)*p]*(d-e)+[b+(0,)*p]*e
                        shallow = [(0,)]*h+[(0,0)]*(k-h)
                        r = 2*(k-h%2)+fee+2*int(e%4==2)
                        test(arms+shallow,r,True)
    for d in (5,7,9,11):
        for i in range(d-3):
            for k in range(4):
                arms = [(1,2,3)+(0,)*(2+int(i<=j<i+4)+2*k) for j in range(d)]
                test(arms+[(0,0)]*k,0,True)
    for _ in range(1400):
        d = rng.choice((3,5,7,9,11))
        arms = []
        for j in range(d):
            row = tuple(rng.randint(1,9) for _ in range(2*rng.randrange(4)+1))
            arms.append(row+(0,)*(2*rng.randint(1,6)))
        shallow = [(0,)*rng.randint(1,8) for _ in range(rng.randrange(8))]
        test(arms+shallow,rng.randrange(25))
    print('Theorem N tests',dict(stats))


if __name__=='__main__':
    main()
