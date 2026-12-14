"""Replay minimal and enlarged instances of the four-hub family."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from adversarial_generator import build_diameter6_edges,permute_vertex_ids
from verify_graceful import verify_graceful_labeling
from stress_extensions import check_branches
from proofs import four_hubs as fh, extended_labeling as ext
from check_four_hubs import digits


def sample(name,rng,grow):
    v = digits(name[1:].decode('ascii'))
    leaves = [p+2*rng.randint(1,4) if grow and p else p for p in v[:4]]
    stars = []
    for j,num in enumerate(v[4:]):
        i,e = divmod(j,2)
        if not i:
            free = num>=4
        else:
            o,t = v[4+2*i:6+2*i]
            free = name[:1]==b'A' or o>2 or (e and t>4)
        if grow and free:
            num += (2+2*e)*rng.randint(1,2)
        stars.append([1+e+2*rng.randrange(5) if grow else 1+e for _ in range(num)])
    bs = [tuple(stars[2*i]+stars[2*i+1])+(0,)*leaves[i] for i in range(1,4)]
    bs.extend((0,)*x for x in stars[0]+stars[1])
    return v,leaves,stars,bs


def main():
    rng = Random(13577)
    stats = Counter()
    for i,(name,rule) in enumerate(fh._rules().items()):
        for grow in (False,True):
            v,p,s,bs = sample(name,rng,grow)
            r = p[0]
            if grow:
                rng.shuffle(bs)
                g,c = fh.build(bs,r)
            else:
                g,c = fh._realize(p,s,v,rule)
            check_branches(g,c,bs,r)
            stats['instances'] += 1
            if grow and i%251==0:
                edges = build_diameter6_edges(r,[len(b) for b in bs if not any(b)],
                        [(b.count(0),tuple(x for x in b if x)) for b in bs if any(b)])
                edges = permute_vertex_ids(edges,13000+i,shift=601)
                for method in (fh,ext):
                    lab = method.construct_graceful_labeling(edges)
                    assert verify_graceful_labeling(edges,lab,expected_diameter=6).valid
                stats['external'] += 1
        if (i+1)%100000==0:
            print('Checked',i+1,'records',flush=True)
    print('Four-hub tests',dict(stats))


if __name__=='__main__':
    main()
