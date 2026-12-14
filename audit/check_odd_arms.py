"""Standalone proof checker for the finite part of Theorem I.

Run with assertions enabled. No constructor or rule generator is imported.
The infinite concatenations and the two periodic bridges are proved in the paper.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement,product
import json
from pathlib import Path
import zlib

PATH = Path(__file__).resolve().parents[1]/'certificates'/'odd_arms.json.z'
DIGITS='0123456789abcdefghijklmnopqrstuvwxyz'


def reduce_pair(x,y):
    # First strip quartets of evens whenever this preserves size >= 3.
    # Then strip pairs of odds. Reinsert the first pair and/or quartet if
    # present. A remaining unbounded increment is signaled by a flag.
    o,e=x,y
    while e>=4 and o+e>=7:
        e-=4
    while o>=2 and o+e>=5:
        o-=2
    if x>o:
        o+=2
    if y>e:
        e+=4
    return (o,e), (x,y)!=(o,e)


def validate_blocks(blocks,terminal):
    assert blocks
    word=''
    cuts=[0]
    for j,(pattern,visits) in enumerate(blocks):
        n=len(pattern)
        assert n>0 and set(pattern)<=set('12')
        assert visits[0]==0 and set(visits)==set(range(n))
        end=terminal and j==len(blocks)-1
        walk=[-1]+visits
        if not end:
            assert visits[-1]==n-1
            walk.append(n)
        assert all((x-y)%2==1 for x,y in zip(walk,walk[1:]))
        charge=Counter()
        for a,b,c in zip(walk,walk[1:],walk[2:]):
            charge[b]+=abs(a-c)//2
        for i,x in enumerate(map(int,pattern)):
            if end and i==visits[-1]:
                assert charge[i]<x
            else:
                assert charge[i]<=x and (x-charge[i])%2==0
        word+=pattern
        if not end:
            cuts.append(len(word))
    return word,cuts


def check_form(form,terminal):
    pos,small,deleted,blocks,marks=form
    n=len(pos)
    assert n in (3,4) and n==len(small)==len(marks)==len(set(pos))
    assert deleted in (0,1) and small[2][deleted]>0
    assert all(min(row)>=0 and sum(row)%2==1 and sum(row)>=3 for row in small)
    word,cuts=validate_blocks(blocks,terminal)
    a,b,c=map(sum,small[:3])
    size=a+b+c-1
    owners=[0]*a+[2,1]+[2]*(c-3)+[1,2]+[1]*(b-2)
    if n==4:
        owners.extend([3]*sum(small[3]))
    assert len(word)==len(owners)
    got=[[0,0] for _ in small]
    for u,w in zip(owners,word):
        got[u][int(w)-1]+=1
    got[2][deleted]+=1
    assert got==small
    zones=[(0,0),(a+c+1,size),(a+2,a+c-1),(size,len(owners))]
    for i,mark in enumerate(marks):
        if mark!=-1:
            lower,upper=zones[i]
            assert 0<=mark<len(cuts) and lower<=cuts[mark]<=upper
    return pos,small,marks


def special(states):
    # These tests must force the pure arms used by the explicit formulas.
    v=[x for x,_ in states]
    if len(v)==4:
        assert v.count([5,0])==2 and all(not a[0] or a==[5,0] or a==[1,6] for a in v)
        assert all(f for a,f in states if a==[5,0])
        pair=[a for a in v if a!=[5,0]]
        if [0,9] in pair:
            assert all(a[1]>=3 for a in pair)
            return "J4"
        assert all(a in ([0,3],[0,7]) for a in pair)
        return "K4"
    assert len(v)==6
    assert all(a in ([0,5],[0,9]) for a in v[2:])
    if v[1][0]==0:
        assert v[1] in ([0,5],[0,9])
        return "tail"
    if v[0][1]==0:
        assert all(x[1]==0 and x[0]>=3 for x in v[:2])
        return "J6"
    assert v[0]==v[1]==[4,1]
    return "pair6"


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    blob=PATH.read_bytes()
    print('odd_arms.json.z sha256',sha256(blob).hexdigest())
    obj=json.loads(zlib.decompress(blob))
    # Adding two odds for o >= 7 or four evens for e >= 13 changes
    # neither the capped pair nor the flag. Include both wraparound bands.
    raw={reduce_pair(x,y) for x,y in product(range(11),range(21)) if x+y>=3 and (x+y)%2}
    for x in range(11):
        for y in range(21):
            if (x+y)%2 and x+y>=3:
                if x>=7:
                    assert reduce_pair(x,y)==reduce_pair(x+2,y)
                if y>=13:
                    assert reduce_pair(x,y)==reduce_pair(x,y+4)
    keys=sorted(raw,key=lambda r:(r[0][0]==0 and r[0][1]%4==1,r))
    assert len(keys)==34 and obj['keys']==[[list(a),b] for a,b in keys]
    forms=obj['forms']
    seen=set()
    used=set()
    summary=Counter()
    def check(v,j,terminal=False):
        assert 1<=j<=len(forms)
        form=forms[j-1]
        if (j,terminal) not in used:
            check_form(form,terminal)
            used.add((j,terminal))
        pos,small,_,_,marks=form
        assert all(0<=i<len(v) for i in pos)
        if terminal:
            assert len(pos)==len(v)==4
        for i,(x,y) in enumerate(small):
            (o,e),growth=keys[v[pos[i]]]
            assert o>=x and e>=y and (o-x)%2==0 and (e-y)%4==0
            if growth or (o,e)!=(x,y):
                assert marks[i]>=0
    pending=list(combinations_with_replacement(range(34),4))
    terminal_keys=set()
    for d in (4,5,6):
        nxt=[]
        for v in pending:
            name=''.join(DIGITS[i] for i in v)
            assert name not in seen
            seen.add(name)
            rule=obj['index'][name]
            if rule:
                check(v,rule)
                summary['closed'+str(d)]+=1
            elif d==6:
                summary[special([obj['keys'][i]for i in v])]+=1
            else:
                nxt.extend(v+(i,) for i in range(v[-1],34))
                if d==4:
                    last=obj['last'][name]
                    terminal_keys.add(name)
                    if last:
                        check(v,last,True)
                        summary['terminal4']+=1
                    else:
                        summary[special([obj['keys'][i]for i in v])]+=1
        print('prefix',d,'checked',len(pending))
        pending=nxt
    assert set(obj['index'])==seen and set(obj['last'])==terminal_keys
    assert {j for j,_ in used}==set(range(1,len(forms)+1))
    print(dict(summary))
    print('PASS',len(forms),'rules,',len(seen),'prefixes')


if __name__=='__main__':
    main()
