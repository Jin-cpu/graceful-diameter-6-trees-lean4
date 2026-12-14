"""Independent finite proof checker. No imports from construction or discovery.

Verifies separated weight intervals, transfer costs, free coordinate growth,
child ownership before and after each possible insertion, and exhaustiveness.
Run from the repository root with python audit/check_lobster.py.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import struct
import zlib

DATA = Path(__file__).resolve().parents[1] / "certificates"


def require(ok):
    if not ok:
        raise ValueError("Failed universal identity")


def digits(s):
    return tuple(int(c) for c in s)


def file(name):
    data = (DATA/("lobster."+name)).read_bytes()
    print("lobster."+name, sha256(data).hexdigest(), flush=True)
    return data


def rows():
    # Ascending three-way root demand, number of odd children, number of even
    # children. A long branch must have at least one child. Include equal pairs.
    types = list(product(range(3), range(6), range(8)))
    arms = [(p, x, y) for p,x,y in types if x+y]
    for r, o, e in types:
        for j, (q, u, v) in enumerate(arms):
            for p, x, y in arms[:j+1]:
                yield (r,p,q,o,e,x,y,u,v)


def split(key, depth):
    # At depth 1 distinguish exactly one, and presence of a one-leaf star.
    # At depth 2 distinguish exactly two, and at least two one-leaf stars.
    for mask in range(8):
        if any(mask>>i & 1 and key[i] != depth for i in range(3)):
            continue
        for star in range(8):
            if any(star>>i & 1 and (key[3+2*i]<depth or
                   (depth == 2 and not key[-1]>>i & 1)) for i in range(3)):
                continue
            yield key[:9]+(mask,star)+key[9:]


def minimum(code, tail):
    """Return the independent lower bound and whether growth is forbidden."""
    values, exact = [], []
    for i, k in enumerate(code[:3]):
        fixed = k == 0 or (k == 1 and len(tail)>=2 and tail[-2]>>i & 1) or (
                          k == 2 and len(tail)>=4 and tail[-4]>>i & 1)
        exact.append(bool(fixed))
        values.append(k+2*int(not fixed and len(tail)>=2*k))
    for i, k in enumerate(code[3:9]):
        axis, even = divmod(i,2)
        if len(tail)>=7:
            require(not k or (i==3 or i==4))
            limit = (len(tail)-1)//2-even
            count = tail[even]
        elif even and len(tail)>=5:
            limit, count = 1, int(tail[-5]>>axis & 1)
        elif not even and tail:
            limit = 1+int(len(tail)>=4)
            count = int(tail[-1]>>axis & 1)+int(len(tail)>=4 and tail[-3]>>axis & 1)
        else:
            limit = count = 0
        for j in range(k):
            exact.append(j<count)
            values.append(1+even+2*int(j>=count and count<limit))
    return values, exact


def identity(code, seams, proof, tail=(), hole="", *, triple_min=None, hubs=3):
    """Check a parameterized walk on the old vertices at all lower bounds."""
    shift = int(triple_min is not None)
    require(hubs in (3,4))
    if hubs==4:
        require(not shift and not hole)
        q = list(code[:4])+[1+i%2 for i,k in enumerate(code[4:12]) for _ in range(k)]
        fixed = [z==0 for z in q]
    else:
        q, fixed = minimum(code, tail) if not shift else triple_min
    if shift:
        require(not hole and q[:4]==[0]*4 and all(fixed[:4]))
    k = len(q)
    parents = [0]*(hubs-1+shift) + [i//2+shift for i,x in enumerate(code[hubs:3*hubs]) for _ in range(x)]
    shape, flags, steps = proof.split(':')
    L,*a = [int(x,16) for x in shape]
    t = len(a)
    require(0<L<t and sorted(a)==list(range(t)))
    for x in flags[:-1]:
        i = int(x,16)
        require(i<k and q[i]>0)
        parents.append(i)
        q[i] -= 1
    require(len(parents)==t-1)
    if flags[-1] != '-':
        i = int(flags[-1],16)
        require(i<k and a[i] in (0,t-1))
        q[i], fixed[i] = 0, True
    small, big = [], []
    for i,p in enumerate(parents,1):
        d = abs(a[i]-a[p])
        (small if (a[i]<L)==(a[p]<L) else big).append(d)
    s = len(small)
    require(sorted(small+big)==list(range(1,t)) and sorted(small)==list(range(1,s+1)))
    path = [int(c,16) for c in steps]
    require(path and max(path)<k and a[path[0]] in (L-s-1, L+s))
    groups = [x//2 for x in code[3*hubs:]]
    parity_word = [x%2 for x in code[3*hubs:]]
    if hole:
        require(len(groups)==2 and len(path)>=3 and path[1] not in groups)
        groups.insert(1,path[1])
        parity_word.insert(1,1)
        q[path[1]] -= 1
    d = len(groups)
    require(0<d<=hubs and len(set(groups))==d and [i+shift for i in groups]==path[:d])
    require(all(0<=i<hubs for i in groups if not hole or i!=path[1]))
    require(all(not x for x in seams[d-1:]))
    # Successive endpoint sums are compressed by the common gap size.
    # The very first new head is across the cut, adjacent to the last old site.
    require(a[path[-1]] in (L-1,L))
    sign = 1 if a[path[-1]]==L else -1
    old_sum = 2*L-1
    parity = 0
    for j, i in enumerate(path):
        if j+1<len(path):
            nxt = a[path[j+1]]
            require((a[i]<L)!=(nxt<L))
        else:
            nxt = a[i]  # new label L or L+gap-1, compressed
        total = a[i]+nxt
        if j<d:
            parity ^= parity_word[j]
            if j<d-1:
                # An overlap of b positions has signed cumulative imbalance
                # -b or b+1, distinguished by the total parity of the prefix.
                b = seams[j]
                balance = sign*(total-(2*L-1))
                if hole:
                    if hole=="l":
                        require(balance == (parity_word[0] if j==0 else 3*parity_word[0]-1))
                    else:
                        require(parity_word[0]==1 and balance==j-1)
                else:
                    require(balance in (-b,b+1) and balance%2==parity)
            else:
                q[i] -= abs(total-(2*L-1)-sign*parity)
        else:
            q[i] -= abs(total-old_sum)
        old_sum = total
    for i,z in enumerate(q):
        require(z>=0 and z%2==0)
        if i not in path[d-1:]:
            require(z==0 and fixed[i])


def atom(word, indices):
    # Coordinates of alternating sites are half their index differences.
    require(set(indices)==set(range(len(word))) and indices[0]==0 and indices[-1]==len(word)-1)
    charges = Counter()
    route = [-1]+list(indices)+[len(word)]
    require(all((a-b)%2 for a,b in zip(route,route[1:])))
    for a,b,c in zip(route,route[1:],route[2:]):
        charges[b] += abs(a-c)//2
    require(all(int(s)>=charges[i] and (int(s)-charges[i])%2==0 for i,s in enumerate(word)))
    return word


WORDS = dict(o=atom("1",[0]), q=atom("2222",[0,1,0,3,2,3]),
             l=atom("2022",[0,1,0,3,2,3]), r=atom("2202",[0,1,0,3,2,3]),
             f=atom("21112",[0,3,2,1,4]), j=atom("212212",[0,3,4,1,2,5]))


def groups_for(key, code, cap=4, ecap=4, hubs=3, growth=None):
    require(key[:hubs]==code[:hubs])
    residual = [x-y for x,y in zip(key[hubs:3*hubs],code[hubs:3*hubs])]
    require(min(residual)>=0)
    groups = code[3*hubs:]
    for i in range(hubs):
        size = residual[2*i]+residual[2*i+1]
        if size:
            require(2*i+(size%2) in groups)
        else:
            require((not growth[i]) if growth is not None else (key[3+2*i]<cap and key[4+2*i]<ecap))
            require(2*i not in groups and 2*i+1 not in groups)
    return residual


def straight(key, code, flags):
    """All extra even groups change run lengths by multiples of four."""
    rem = groups_for(key,code)
    carry = 0
    for c in code[9:]:
        p = c//2
        o,e = rem[2*p:2*p+2]
        # A group with no odds at its minimum can acquire odds later.
        if o or key[3+2*p]>=4:
            e -= (-carry)%4
            carry = 0
            require(e>=0)
        if flags>>p & 1:
            require(o>=3 and e>=2)
            e -= 2
        carry += e


def crossed(key, cap, ecap, line, *, triple_min=None, growth=None):
    spec, pattern, proof = line
    hubs = len(growth) if growth is not None else 3
    hole = spec[:2]=='H0'
    seams, code = (None if hole else digits(spec[:hubs-1])), digits(spec[hubs-1:])
    marker = ("l" if "l" in pattern else "r") if hole else ""
    identity(code, (0,0) if hole else seams, proof, key[9:], marker, triple_min=triple_min, hubs=hubs)
    counts = groups_for(key,code,cap,ecap,hubs,growth)
    owners = []
    zones = {}
    groups = [x//2 for x in code[3*hubs:]]
    if hole:
        a,b = groups
        u,v = sum(counts[2*a:2*a+2]),sum(counts[2*b:2*b+2])
        require(v>=1)
        if "l" in pattern:
            # The first B slot is followed by a leaf of an old parent.
            owners = [a]*u+[b,-1]+[b]*(v-1)
            zones = {a:(0,u),b:(u+2,u+v+1)}
        else:
            # A emitted a head in position u in place of position u-1.
            owners = [a]*(u-1)+[-1,a]+[b]*v
            zones = {a:(0,u-1),b:(u+1,u+v+1)}
        groups_for_walk = []
        widths = []
    else:
        groups_for_walk = groups
        widths = [0]+list(seams[:len(groups)-1])+[0]
    for j, p in enumerate(groups_for_walk):
        m = sum(counts[2*p:2*p+2])-widths[j]-widths[j+1]
        require(m>=0)
        zones[p] = (len(owners),len(owners)+m)
        owners.extend([p]*m)
        if widths[j+1]:
            owners.extend([groups[j+1],p]*widths[j+1])
    pos, marks, terminal = 0, [], False
    for symbol in pattern:
        if symbol in 'abcd'[:hubs]:
            p = ord(symbol)-ord('a')
            lo,hi = zones[p]
            require(not terminal and lo<=pos<=hi)
            marks.append(p)
        else:
            if symbol=='e':
                terminal = True
                word = '2'
            else:
                require(not terminal)
                word = WORDS[symbol]
            for x in word:
                require((x=='0')==(owners[pos]==-1))
                if x!='0':
                    counts[2*owners[pos]+int(x)-1] -= 1
                pos += 1
    require(pos==len(owners) and not any(counts))
    if growth is None:
        growth = [key[3+2*p]>=cap or key[4+2*p]>=ecap for p in range(3)]
    require(marks==[p for p in groups if growth[p]])


def fixed_borders():
    # Ranks below are already reflected so the first new head is low.
    # Independent of the constructor. F old leaves remain at the two ends
    # after the entire sequence of new heads (including one possible hole).
    templates = [
        (3,2,5,[6,0,7,8,5,2,4,3,1],[3],[5,3,4,4,6,5,7]),
        (4,3,7,[8,0,2,10,9,7,3,6,4,1,5],[3],[3,4,4,5,5,6,9,6,7,8]),
        (2,4,8,[0,10,11,1,8,6,4,5,7,2,9,3],[3,3,5],[4,4,8,7]),
    ]
    for e,o,L,a,res,edges in templates:
        n = len(a)
        parents = [0,0]+[1]*e+[2]*o+res
        require(len(parents)==n-1 and sorted(a)==list(range(n)))
        d,small = [],[]
        for i,j in enumerate(parents,1):
            w = abs(a[i]-a[j])
            d.append(w)
            if (a[i]<L)==(a[j]<L):
                small.append(w)
        require(sorted(d)==list(range(1,n)))
        require(sorted(small)==list(range(1,len(small)+1)))
        require(a[2] in (L-1-len(small), L+len(small)))
        paid = Counter(res+edges)
        if e==2:
            require(o==4 and a[2]+a[6]==2*L-1 and a[6]+a[1]==2*L-2)
            require(a[2]>=L and a[6]<L and a[1]>=L)
            paid[6] += 1
            tau, last = 1,1
        else:
            require(a[3]==n-1)
            tau, last = o%2,2
        require(paid==Counter({j:(2 if j<3+e else 1) for j in range(3,3+e+o)}))
        # Offset of the minimum distance to vertex p from alpha, where
        # alpha = number of low slots in the sequence. The maximum has
        # the same offset from alpha + remaining interval length - 1.
        off = [L-x if x<L else x+1-L-tau for x in a]
        t = (len(edges)+1-tau)//2
        u = len(edges)-t
        require(t-u+tau==1 and 0<=off[last]<=t)
        lo,hi = [],[]
        for j,p in enumerate(edges):
            inward = j if j<t else j-t
            if (j<t)==(a[p]<L):
                lo.append(off[p]+inward)
            else:
                hi.append(off[p]-inward)
        require(sorted(lo)==list(range(off[last],t)))
        require(sorted(hi)==list(range(1-u,off[last]+1)))


def main():
    fixed_borders()
    data = zlib.decompress(file('index.z'))
    bank = [None]
    for row in file('rules').decode('ascii').splitlines():
        raw, flags, proof = row.split()
        code, bits = digits(raw),int(flags)
        identity(code,(0,0),proof)
        require(0<=bits<8 and all(not bits>>i & 1 or i in [x//2 for x in code[9:]]
                                 for i in range(3)))
        bank.append((code,bits))
    hand = {}
    for row in file('extra').decode('ascii').splitlines():
        name,*line = row.split()
        label = (name[0] if name[0] in "RS" else "",tuple(int(c,16) for c in name.lstrip("RS")))
        require(label not in hand)
        hand[label] = line
    print("Main rules",len(bank)-1,"refined rules",len(hand),flush=True)
    used, counts = set(), Counter()
    pending = set(hand)

    def check(key, refined=""):
        cap = 6 if refined else 4
        ecap = 8 if refined=="S" else 4
        matched = hand.get((refined,key))
        if matched is not None:
            pending.discard((refined,key))
            try:
                crossed(key,cap,ecap,matched)
            except Exception as exc:
                raise ValueError((refined,key,matched)) from exc
            counts["extra"+str(len(key))+refined] += 1
            return
        if sum(key[3:9])<=8 and max(key[3:9:2])<cap and max(key[4:9:2])<ecap:
            counts['small'] += 1
        elif not any(key[1:5]+key[6:9:2]) and (key[5]+key[7])%2==0:
            counts['mirror'] += 1
        elif len(key)<13:
            for smaller in split(key,1 if len(key)==9 else 2):
                check(smaller)
        elif len(key)==13 and not refined:
            for ev in range(8):
                if not any(ev>>i & 1 and not key[4+2*i] for i in range(3)):
                    check(key[:9]+(ev,)+key[9:])
        elif not refined:
            for a,b,c in product(*[(x,) if x<4 else (x,x+2) for x in key[3:9:2]]):
                check(key[:3]+(a,key[4],b,key[6],c)+key[8:9]+key[10:],"R:"+str(key[9]))
        elif refined.startswith("R:"):
            # The R rule does not depend on the presence of two-leaf stars.
            if ("R",key) in hand:
                check(key,"R")
                return
            for a,b,c in product(*[(x,) if x<4 else (x,x+4) for x in key[4:9:2]]):
                check(key[:4]+(a,key[5],b,key[7],c,int(refined[-1]))+key[9:],"S")
        elif refined=="S" and len(key) in (14,16):
            # Here there is just one pure even and one pure odd branch.
            require(not any(key[:6]+key[8:9]) and key[6]>=2 and key[7]>=3)
            if len(key)==14:
                require(key[9:]==(2,0,4,0,4))
                pairs = product((2,3),(1,2))
            else:
                require(key[9:11]==(3,2))
                pairs = product((3,4),(2,3))
            for a,b in pairs:
                check(key[:9]+(a,b)+key[9:],"S")
        else:
            require(refined=="S" and len(key)==18 and not any(key[:6]+key[8:9]))
            require(key[9:11]==(4,3) and key[7]==6 and key[6] in (3,4,6,8,10))
            counts['border'] += 1

    require(len(data)==2*3*48*141*142//2)
    for pos,key in enumerate(rows()):
        rule = struct.unpack_from('<H',data,2*pos)[0]
        if rule:
            used.add(rule)
            straight(key,*bank[rule])
            counts['main'] += 1
        else:
            check(key)
    require(pos+1 == len(data)//2 and len(used)==len(bank)-1)
    if pending:
        print("Also verifying redundant rows",len(pending))
        for refined,key in pending:
            row = hand[refined,key]
            crossed(key,6 if refined else 4,8 if refined=="S" else 4,row)
    print("PASS",pos+1,"primary classes",dict(counts),flush=True)


if __name__ == "__main__":
    main()
