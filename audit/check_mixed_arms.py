"""Independent finite proof check for Theorem J and the extra five-arm rules.

No constructor, layout generator or path discovery code is imported.
Stage one is computed by interval endpoints, not by symbolic word templates.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement as bags
from pathlib import Path
import json
import zlib

from check_odd_arms import validate_blocks

PATH=Path(__file__).resolve().parents[1]/'certificates'/'mixed_arms.json.z'
ODD=((1,2),(1,4),(2,1),(2,3))
EVEN=((1,1),(1,3),(1,5),(2,2),(2,4),(3,1))
PLUS=sorted((a+i,b+j) for a,b in ODD for i in (0,2) for j in (0,4))
SHORT=((0,2),(0,4),(1,1),(1,3),(2,0))
MEDIUM=sorted(SHORT+((4,0),(3,1),(2,2)))
HEAD=((0,1),(0,3),(1,0),(1,2),(2,1),(2,3))


def domains():
    v={}
    v['S']=list(bags(ODD,2))
    v['P']=[t for t in v['S'] if sum(x[1] for x in t)%2==0]
    v['T']=[(x,)+a for x in ODD for a in bags(EVEN,2)]
    v['H']=[(x,)+a for x in ODD for a in bags(EVEN,4)]
    v['Q0']=v['Q1']=list(bags(EVEN,4))
    v['L']=[(x,)+a for x in EVEN for a in bags(ODD,2)]
    v['D']=[a for a in bags(EVEN,3) if a!=((1,1),)*3]
    v['F']=list(bags(EVEN,5))
    v['X']=[((1,1),)*3+a for a in bags(PLUS,2)]
    v['Y']=[((4,1),)*2]
    v['V']=list(bags(SHORT,5))
    v['W']=[(x,)+a for x in HEAD for a in bags(MEDIUM,4)]
    return v


@lru_cache(None)
def simulate(size):
    # Force enough unused bag entries. All checks here are integer equalities.
    d=len(size)
    assert d%2 and sum(size)%2
    h=4*sum(size)+4*d+5
    l,r,u=1,h,0
    at={}
    def move(v,k,index):
        nonlocal u,l,r
        a=k+u+v-l-r
        assert a%2==0 and 0<=a<=2*k
        lo,hi=l+a//2,r-k+a//2
        assert lo<=hi and not lo<=v<=hi and lo+hi==u+v
        for x in list(range(l,lo))+list(range(hi+1,r+1)):
            assert x not in at
            at[x]=index
        u,l,r=v,lo,hi
    move(h,d,-1)
    roots=sorted(at)
    i=0
    while i<d:
        a=roots.pop(0 if u==roots[0] else -1)
        assert a==u
        b=roots[-1 if a<h//2 else 0] if roots else (h-1-d//2 if a<h//2 else d//2+1)
        if size[i]%2:
            move(b,size[i],i)
            i+=1
        else:
            assert size[i+1]%2==0
            assert roots.pop(-1 if a<h//2 else 0)==b
            move(b,1,i)
            move(a,size[i+1],i+1)
            move(b+(1 if a>h//2 else -1),size[i]-1,i)
            i+=2
    assert not roots
    xs=sorted(x for x in at if at[x]>=0)
    y=xs.copy()
    arr=[]
    lower=u==xs[0]
    assert u in (xs[0],xs[-1])
    while y:
        arr.append(y.pop(0 if lower else -1))
        lower=not lower
    assert arr[0]==u
    if len(arr)>1:
        assert l+r-u==arr[1]+(1 if u<h//2 else -1)
    return tuple(at[x] for x in arr)


@lru_cache(None)
def ownership(tag,sz):
    if tag=='s':
        out=simulate(sz+(1,)*(len(sz)%2==0))[:sum(sz)]
    elif tag=='p':
        out=simulate(sz+(1,2,2))[:sum(sz)]
    elif tag=='q':
        out=tuple(i-1 for i in simulate((1,)+sz)[1:])
    else:
        out=simulate(sz)
    assert Counter(out)==Counter(dict(enumerate(sz)))
    return out


def check(key,t,rule):
    ix,rm,tag,w,parts,marks=rule
    assert len(set(ix))==len(ix) and all(0<=i<len(t) for i in ix)
    assert len(ix)==len(t) or key=='L'
    assert tag in dict(S='s',P='p',T='t',H='h',Q0='q',Q1='q',L='s',D='t',F='h',
                       X='xy',Y='s',V='h',W='h')[key] and len(tag)==1
    if key in ('L','W','T','H'):
        assert ix[0]==0
    if key=='X':
        assert ix[0]<3
        assert [i<3 for i in ix]==([True]*3+[False]*2 if tag=='x' else [True,False,False,True,True])
    if key in ('L','D','F','X','V'):
        assert rm in (0,1) and t[ix[0]][rm]>0
    else:
        assert rm==-1
    rows=[t[i] for i in ix]
    size=tuple(sum(x)-int(j==0 and rm!=-1) for j,x in enumerate(rows))
    assert size[0]>0
    carry=int(key in ('Q1','Y'))
    if key in ('W','V','D','F','L','P'):
        assert w==0
    elif key=='X':
        assert w==int(t[-2:]==((4,1),)*2)
    else:
        assert w==(sum(x[1] for x in rows)+carry)%2
    word,cuts=validate_blocks(parts,key in ('W','V'))
    if key in ('W','V') and any(k==len(parts) for _,k in marks):
        word,cuts=validate_blocks(parts,False)
    who=ownership(tag,size)
    assert len(word)+w==len(who)+carry and word[:carry]=='2'*carry
    assigned=word[carry:]+'2'*w
    for j,(x,y) in enumerate(rows):
        subset=Counter(c for i,c in zip(who,assigned) if i==j)
        if not j and rm!=-1:
            subset[str(rm+1)]+=1
        assert (subset['1'],subset['2'])==(x,y)
    # Increment the owner length and independently run the transfer on the
    # larger interval. Check that all inserted positions have the right owner.
    required=set(range(len(ix)))
    if key not in ('W','V'):
        required={i for i in required if rows[i]!=(1,1) and not(key=='X' and rows[i] in ODD)}
    assert {i for i,k in marks}==required and len(marks)==len(required)
    assert [k for i,k in marks]==sorted(k for i,k in marks)
    for i,k in marks:
        assert 0<=k<len(cuts)
        pos=cuts[k]-carry
        assert 0<=pos<=len(who)-w
        for step in (2,4):
            large=list(size)
            large[i]+=step
            assert ownership(tag,tuple(large))==who[:pos]+(i,)*step+who[pos:]
    # Simultaneous growth at a shared cut must respect the order of the owners.
    large=list(size)
    expected=list(who)
    for i,k in reversed(marks):
        large[i]+=6
        pos=cuts[k]-carry
        expected[pos:pos]=[i]*6
    assert ownership(tag,tuple(large))==tuple(expected)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    raw=PATH.read_bytes()
    print('mixed_arms.json.z sha256',sha256(raw).hexdigest())
    tables=json.loads(zlib.decompress(raw))
    sets=domains()
    assert set(sets)==set(tables)
    total=0
    for key,types in sets.items():
        available=tables[key]
        universe={''.join(str(i)+str(j) for i,j in t):t for t in types}
        assert set(available)<=set(universe)
        if key not in ('V','W'):
            assert set(available)==set(universe)
        for name,row in available.items():
            check(key,universe[name],row)
        print(key,len(available),'/',len(universe))
        total+=len(available)
    print('PASS',total,'rules,',total-len(tables['V'])-len(tables['W']),'required in J')


if __name__=='__main__':
    main()
