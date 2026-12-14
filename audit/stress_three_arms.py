"""Exercise each certified rule and the external graph interfaces of Theorem M."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check_three_arms import read, cases, masks
from stress_extensions import check_branches
from adversarial_generator import build_diameter6_edges, permute_vertex_ids
from verify_graceful import verify_graceful_labeling
from proofs import three_arms as tri, lobster, extended_labeling as ext


def example(v,tail,cap,ecap,rng,grow):
    flags = masks(tail)
    out = []
    for i,count in enumerate(v):
        arm,j = divmod(i,2)
        if grow and count>=(ecap if j else cap):
            count += (2+2*j)*rng.randint(1,4)
        cuts = flags[j]
        known = sum(m>>arm & 1 for m in cuts)
        row = [1+j]*known
        for _ in range(known,count):
            row.append(1+j+2*int(known<len(cuts))+(2*rng.randrange(9) if grow else 0))
        out.append(sorted(row))
    return out


def main():
    rng = Random(3407)
    count = Counter()
    for key,v,tail,cap,ecap in cases(read()):
        for grow in (False,True):
            stars = example(v,tail,cap,ecap,rng,grow)
            name,values,(code,recipe,proof) = tri._select(stars)
            assert name==key and values[3:]==v, (key,name)
            blocks = lobster._blocks(code,recipe,values,stars)
            bs = [tuple(o+e) for o,e in zip(stars[::2],stars[1::2])]
            g,c = lobster._realize([0]*3,stars,code,proof,blocks,triple=True)
            check_branches(g,c,bs,0)
            rng.shuffle(bs)
            g,c = tri.build(bs)
            check_branches(g,c,bs,0)
            count['rule instances'] += 1
            if not grow or key[0]!='A' or count['rule instances']%40==0:
                ed = build_diameter6_edges(0,[],[(0,b) for b in bs])
                ed = permute_vertex_ids(ed,10100+count['external'],shift=901)
                lab = tri.construct_graceful_labeling(ed)
                assert verify_graceful_labeling(ed,lab,expected_diameter=6).valid,key
                assert ext.is_in_theorem_scope(ed)
                lab = ext.construct_graceful_labeling(ed)
                assert verify_graceful_labeling(ed,lab,expected_diameter=6).valid,key
                count['external'] += 1
    print('Direct and sorted constructions verified',count['rule instances'])
    print('Relabeled inputs passed both public constructors',count['external'])


if __name__=='__main__':
    main()
