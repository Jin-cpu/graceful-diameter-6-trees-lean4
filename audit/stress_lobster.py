"""Exercise every selected rule at its lower boundary and with independent growth."""
from pathlib import Path
import random
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from proofs import lobster, extended_labeling as ext
from stress_extensions import check_branches
from adversarial_generator import build_diameter6_edges
from verify_graceful import verify_graceful_labeling


def instance(spec, high):
    flag = spec[0] if spec[0] in "RS" else ""
    data = tuple(int(x,16) for x in spec[len(flag):])
    key = data[:9]
    tail = data[9:]
    leaves = list(key[:3])
    stars = []
    for i in range(3):
        z = leaves[i]
        if z and len(tail)>=2*z:
            if not tail[-2*z]>>i & 1:
                z += 2
                if high:
                    z += 6
        elif high and z:
            z += 8
        leaves[i] = z
        for j in range(2):
            n = key[3+2*i+j]
            if high and n >= ((8 if flag=="S" else 4) if j else (6 if flag else 4)):
                n += (4 if j else 2)*(i+1)
            floor, limit, fixed = j+1, 0, 0
            if len(tail)>=7:
                limit = (3 if len(tail)==7 else 4)-j
                fixed = tail[j] if n else 0
            elif not j and tail:
                limit = int(len(tail)>=4)+1
                fixed = int(tail[-1]>>i & 1) + int(len(tail)>=4 and tail[-3]>>i & 1)
            elif j and len(tail)>=5:
                limit, fixed = 1, (tail[-5]>>i)&1
            lower = floor+2*int(fixed<limit)
            rest = [lower+2*(1+(i+x)%6)*int(high) for x in range(n-fixed)]
            stars.append([floor]*fixed+sorted(rest))
    bs = [(0,)*size for size in stars[0]+stars[1]]
    bs += [tuple(stars[2*i]+stars[2*i+1])+(0,)*leaves[i] for i in (1, 2)]
    return key, leaves, stars, bs


def exercise(spec):
    for high in (False, True):
        key, leaves, stars, bs = instance(spec, high)
        root = leaves[0]
        try:
            k = tuple([v if i<3 else lobster._cap(v, 4 if i%2==0 else 2)
                       for i,v in enumerate(key)])
            code, flags, proof, reduced = lobster._select(k, leaves, stars)
            blocks = lobster._blocks(code, flags, reduced, stars)
            g, c = lobster._realize(leaves, stars, code, proof, blocks)
            check_branches(g, c, bs, root)
            # Re-parse and order equal reduced classes independently.
            g, c = lobster.build(bs[::-1], root)
            check_branches(g, c, bs, root)
        except Exception as exc:
            raise ValueError((spec,high,bs,root)) from exc


def main():
    ids, rules, extra = lobster._tables()
    done = set()
    for pos, (i,) in enumerate(struct.iter_unpack("<H", ids)):
        if not i or i in done:
            continue
        row, col = divmod(pos, 10011)
        j = 0
        while (j+1)*(j+2)//2 <= col:
            j += 1
        a = col-j*(j+1)//2
        r,c = divmod(row,48)
        p,x = divmod(a,47)
        q,y = divmod(j,47)
        spec = (r,p,q,*divmod(c,8),*divmod(x+1,8),*divmod(y+1,8))
        exercise(''.join(map(str,spec)))
        done.add(i)
    assert len(done) == len(rules)
    print("Main transfer rules exercised", len(done), flush=True)
    for spec in extra:
        exercise(spec)
    print("Refined rules exercised", len(extra), flush=True)
    border = 0
    for o in range(6,22,2):
        for e in [3,4,6,8,10,12,16,24]:
            for v in [0,2,12]:
                a = [1]*4+[1+v]*(o-4)
                b = [2]*(e-1)+[2+v] if e<=4 else [2]*2+[2+v]*(e-2)
                g,c = lobster._fixed_border(a,b)
                check_branches(g,c,[a,b],0)
                g,c = lobster.build([tuple(a),tuple(b)],0)
                check_branches(g,c,[a,b],0)
                border += 1
    print("Explicit boundary cases and dispatch", border, flush=True)
    rng = random.Random(602483)
    n = 0
    for _ in range(1000):
        arms = [(rng.randrange(20), [rng.randrange(1,18) for _ in range(rng.randrange(1,24))])
                for _ in range(2)]
        k = rng.choice((0,1,2,3,4,rng.randrange(35)))
        edges = build_diameter6_edges(rng.randrange(20), [rng.randrange(1,18) for _ in range(k)], arms)
        labeling = ext.construct_graceful_labeling(edges)
        assert verify_graceful_labeling(edges,labeling,expected_diameter=6).valid
        n = max(n,len(edges))
    print("Additional random labeled graphs verified", 1000, "largest edge count",n)


if __name__ == '__main__':
    main()
