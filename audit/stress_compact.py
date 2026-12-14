"""Exercise every compact certificate with minimum and increased leaf counts."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check_compact import shapes,profiles
from stress_extensions import check_branches
from proofs import pendant


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    hits=set()
    total=0
    parents_count=0
    for a in shapes():
        for key,v,fixed in profiles(a):
            for inc in (False,True):
                counts=[k+2*(1+(total+7*j)%9) if k and inc and j!=fixed else k
                        for j,k in enumerate(v)]
                bs=[]
                i=len(a)+1
                for j,m in enumerate(a):
                    bs.append(tuple(counts[i:i+m])+(0,)*counts[j+1])
                    i+=m
                params=pendant.compact_rule(bs[::-1],counts[0])
                g,c=pendant._realize(*params)
                check_branches(g,c,bs,counts[0])
                if not inc:
                    # At equal parity, canonical sorting can swap the two
                    # one-star arms. Also instantiate the named rule in its
                    # original order, independently of that permutation.
                    parents=(0,)*len(a)+tuple(j for j,k in enumerate(a,1) for _ in range(k))
                    h,root=pendant._realize(v,parents,pendant._compact_data()[key])
                    check_branches(h,root,bs,counts[0])
                    parents_count+=1
                    hits.add(key)
                total+=1
    assert hits==set(pendant._compact_data())
    print('PASS',len(hits),'rules,',total,'dispatch checks and',parents_count,'direct minimum checks')


if __name__=='__main__':
    main()
