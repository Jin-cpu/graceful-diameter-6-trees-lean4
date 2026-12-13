"""Certify every symbolic transfer rule without importing any constructor.

Each parity coordinate ranges independently over its minimum plus any even
nonnegative integer. Four boundary cases have one coordinate fixed at one.
This proof checks the whole orthant using affine endpoint identities.
"""
from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import hashlib

ROOT = Path(__file__).resolve().parents[1]
BOUNDARY = {'1111.100001111':0, '17.01011111111':1, '222.1000111111':4, '34.0011111111':2}


def shapes(h):
    for d in range(2,h-2):
        for a in multisets(range(h-d-1),d):
            if sum(a)==h-1-d and a[-2]>=1:
                yield a


def profiles(a):
    pools = []
    for k,t in sorted(Counter(a).items()):
        types = [(p,ss) for p in range(int(k==0),3) for ss in multisets((1,2),k)]
        pools.append(multisets(types,t))
    for blocks in product(*pools):
        arms = sum(blocks,())
        rest = tuple(p for p,_ in arms)+tuple(s for _,ss in arms for s in ss)
        for r in (0,1,2):
            v = (r,)+rest
            name = ''.join(map(str,a))+'.'+''.join(map(str,v))
            fixed = BOUNDARY.get(name)
            yield name,v,fixed
            if fixed is not None:
                big = v[:fixed]+(3,)+v[fixed+1:]
                yield name.split('.')[0]+'.'+''.join(map(str,big)),big,None


def require(prop):
    if not prop:
        raise ValueError("invalid identity")


def verify(a, v, fixed, word):
    h = len(v)
    cut,opts,seq = word.split(':')
    require(len(opts)==2 and len(seq)>0)
    frozen,outer = (None if c=='-' else int(c,16) for c in opts)
    path = [int(c,16) for c in seq]
    rank = [int(c,16) for c in cut[1:]]
    L = int(cut[0],16)
    t = len(rank)
    parents = [0]*len(a)+[i for i,k in enumerate(a,1) for _ in range(k)]
    q = list(v)
    if frozen is not None:
        require(frozen<h and q[frozen]>0)
        parents.append(frozen)
        q[frozen] -= 1
    require(len(parents)==t-1 and sorted(rank)==list(range(t)) and 0<L<t)
    if outer is not None:
        require(outer<h and rank[outer] in (0,t-1))
        q[outer] = 0
    require(fixed is None or v[fixed]==1)
    require(all(i<h and i!=outer for i in path))
    require(all(i in path or (x==0 and (v[i]==0 or i==outer or i==fixed))
                for i,x in enumerate(q)))
    # Open the cut by M labels. The two edge classes are invariant in M.
    small,large=[],[]
    for i,parent in enumerate(parents,1):
        x,y=rank[i],rank[parent]
        (small if (x<L)==(y<L) else large).append(abs(x-y))
    d=len(small)
    require(sorted(small)==list(range(1,d+1)) and sorted(large)==list(range(d+1,t)))
    start=rank[path[0]]
    require((L-start==d+1) if start<L else (start-L+1==d+1))
    # At the minimum, the active interval starts at [L,L+M-1].
    # Increasing any non-outer free coordinate by 2 increases every high
    # rank and the initial sum by 2. Each adjacent pair has one high rank.
    # Thus all step displacements are independent of all free coordinates.
    endpoint_const=2*L-1
    for i,j in zip(path,path[1:]):
        require((rank[i]<L)!=(rank[j]<L))
        new_sum=rank[i]+rank[j]
        q[i]-=abs(new_sum-endpoint_const)
        endpoint_const=new_sum
    # Absorb slack by splitting it equally between sides on the last visit.
    # The last holder can take the entire remaining (possibly empty) interval.
    for i,slack in enumerate(q):
        require(slack>=0 and (i==path[-1] or slack%2==0))
    return len(path)


def extra_shapes():
    # Complete trees of h=12,13 with M<=8, plus the h=14, D=6, M=7 shape.
    for h in (12,13):
        for a in shapes(h):
            if all(a) and sum(a)<=8:
                yield a
    yield (1,1,1,1,1,2)


def extra_profiles(a):
    for name,v,fixed in profiles(a):
        if not any(v[:1+len(a)]):
            yield name,v,fixed


def verify_complete():
    data=(ROOT/'certificates/complete.rules').read_bytes()
    table={}
    for line in data.decode('ascii').splitlines():
        name,word=line.split()
        require(name not in table)
        table[name]=word
    print('complete.rules sha256',hashlib.sha256(data).hexdigest())
    total=len(table)
    zeros=0
    for a in extra_shapes():
        for name,v,fixed in extra_profiles(a):
            word=table.pop(name)
            verify(a,v,fixed,word)
            cut,opts,_=word.split(':')
            zero=cut[1]=='0' and opts[1] in ('-','0')
            zeros+=int(zero)
            # Exactly these shapes are used as smaller trees in the wrapping proof.
            if sum(a)==7 and len(a) in (4,5,6):
                require(zero)
    require(not table)
    print(f'PASS   {total} extra rules on {len(list(extra_shapes()))} complete shapes, '
          f'{zeros} give center zero')


def main():
    data=(ROOT/'certificates/pendant.rules').read_bytes()
    words={}
    for line in data.decode('ascii').splitlines():
        name,word=line.split()
        require(name not in words)
        words[name]=word
    print('sha256',hashlib.sha256(data).hexdigest())
    overall=centered=0
    for h in range(5,12):
        count=0
        longest=0
        for a in shapes(h):
            for name,v,fixed in profiles(a):
                try:
                    word=words.pop(name)
                    longest=max(longest,verify(a,v,fixed,word))
                    cut,opts,_=word.split(':')
                    centered+=int(cut[1]=='0' and opts[1] in ('-','0'))
                except Exception as err:
                    raise ValueError(f'Invalid rule for {name}') from err
                count+=1
        overall+=count
        print(f'h={h}  shapes={len(list(shapes(h)))}  cases={count}  longest={longest}')
    require(not words)
    print(f'{centered} certificates give center zero directly')
    print(f'PASS   {overall} symbolic cases, all classes checked')
    verify_complete()


if __name__=='__main__':
    main()
