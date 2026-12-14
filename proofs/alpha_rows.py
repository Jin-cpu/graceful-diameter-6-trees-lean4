"""Insertion into the cut of a bipartite host with specified center rank.

Local blocks have equal size. Each noncentral block has an isomorphic partner.
The label at the local root need not be zero. See Theorem K.
"""
from collections import Counter

if __package__:
    from . import construct_labeling as base
else:
    import construct_labeling as base


def _ext():
    if __package__:
        from . import extended_labeling
    else:
        import extended_labeling
    return extended_labeling


def _mode(b,a):
    """Certify a graceful labeling of the local tree rooted at label a."""
    n=len(b)+sum(b)
    if not 0<=a<=n:
        return None
    if len(b)==1 and b[0] and a:
        # A star with a specified leaf as the root.
        return 'leaf',n
    ext=_ext()
    for val,flip in ((a,False),(n-a,True)):
        if val==1 and len(b)==3 and b[:2]==(1,1) and b[2]%2==0 and b[2]>0:
            return 'two_short',b[2]//2,flip
        if val==0:
            sub=ext._rooted_mode(b)
            if sub:
                return 'local',sub,0,flip
        elif val in b:
            ss=list(b)
            ss.remove(val)
            if not any(ss):
                sub='star',(),len(ss)
            else:
                sub=ext._rooted_mode(tuple(ss))
            if sub:
                return 'local',sub,val,flip
    return None


def _local(mode):
    ext=_ext()
    if mode[0]=='leaf':
        return base._apply_free_leaf_peeling({0:set()},mode[1])[0]
    if mode[0]=='two_short':
        _,k,flip=mode
        n=2*k+5
        g={i:set() for i in range(n+1)}
        for i in (2,n-1,n):
            ext._edge(g,1,i)
        ext._edge(g,2,k+4)
        ext._edge(g,n-1,k+3)
        for j in range(n):
            if j not in (1,2,k+3,k+4,n-1):
                ext._edge(g,n,j)
        if flip:
            return {n-x:{n-y for y in ys} for x,ys in g.items()}
        return g
    _,sub,val,flip=mode
    g=ext._rooted(*sub)
    if val:
        g=base._apply_general_alpha_wrapping(g,val,0,0)[0]
    if not flip:
        return g
    n=len(g)-1
    return {n-x:{n-y for y in ys} for x,ys in g.items()}


def _paired(long,a):
    if not long:
        return None
    w=1+len(long[0])+sum(long[0])
    pairs=[]
    middle=None
    for b,k in Counter(long).items():
        if 1+len(b)+sum(b)!=w:
            return None
        mode=_mode(b,a)
        if not mode:
            return None
        if k%2:
            if middle is not None:
                return None
            middle=mode
        pairs.extend([mode]*(k//2))
    return w,len(long),pairs+([middle] if middle else [])


def two_stars(plan,a,b,r):
    """Insert D rooted trees into an alpha tree with two shallow stars."""
    edge=_ext()._edge
    w,d,rows=plan
    x=r+2
    h=x+w*d
    center=h+a
    g={u:set() for u in range(h+a+b+1)}
    for u in range(x):
        edge(g,center,u)
    for j in range(a):
        edge(g,x-1,h+j)
    for j in range(1,b+1):
        edge(g,0,center+j)
    for i,mode in enumerate(rows):
        local=_local(mode)
        j=d-1-i
        assert len(local)==w and i<=j
        path=[(a,-1,0)]
        while path:
            u,prev,parity=path.pop()
            left,right=(i,j) if not parity else (j,i)
            for v in local[u]:
                if v!=prev:
                    path.append((v,u,1-parity))
                    edge(g,x+left*w+u,x+right*w+v)
                    if i!=j:
                        edge(g,x+right*w+u,x+left*w+v)
        edge(g,center,x+i*w+a)
        if i!=j:
            edge(g,center,x+j*w+a)
    return g,center


def _centered(long):
    ext=_ext()
    z=ext._zero_route(long)
    if z is not None:
        return 'direct',z
    if len(long)>1 and 1+len(long)+sum(sum(s>0 for s in b) for b in long)<=ext.pendant.LIMIT:
        if ext.pendant.center_zero(long):
            return 'internal',long
    return None


def select(bs):
    long=[b for b in bs if any(b)]
    shallow=sorted(len(b) for b in bs if not any(b))
    if len(shallow)==2:
        for a,b in (shallow,shallow[::-1]):
            plan=_paired(long,a)
            if plan:
                return 'paired',(plan,a,b)
    if len(shallow) not in (1,2) or len(long)<2:
        return None
    for i,b in enumerate(long):
        p=b.count(0)
        ss=sorted(s for s in b if s)
        form=None
        if len(shallow)==1 and len(ss)==1 and (ss[0]==shallow[0] or (not p and ss[0]>=shallow[0])):
            form='single'
        if shallow==[2,3] and len(ss) in (3,4,5) and ss[-2]==1 and (not p or ss[-1]==1):
            form='fan'
        if form:
            core=_centered(long[:i]+long[i+1:])
            if core:
                return form,(core,shallow,ss,p)
    return None


def _outside(form,shallow,ss,p):
    """Return low count, high count and edges in separate zero-based ranks."""
    if form=='single':
        t=shallow[0]
        data=[(0,0),(t+1,0),(0,t+1)]
        data.extend((t+1,i) for i in range(1,t+1))
        data.extend((i,t+1) for i in range(1,t+1))
        size=t+2
        h=size
        more=ss[0]-t
    else:
        m=len(ss)
        left,right,stars,short,leaves={
            3:(5,3,(5,6,8),(1,3),(2,4,1)),
            4:(4,6,(4,5,8,9),(2,6),(5,2,1,3)),
            5:(6,7,(1,6,7,9,10),(5,8),(3,1,4,5,2)),
        }[m]
        size=m+3
        h=m+6
        data=[(0,0),(left,0),(right,0)]
        data.extend((0,j) for j in stars)
        data.extend(zip(leaves,stars))
        data.extend((left if j in short else right,j) for j in range(1,h) if j not in stars)
        more=ss[-1]-1
    # Either grow the highest star, or grow the first low vertex.
    assert not (more and p)
    if more:
        data=[(u+more,v) for u,v in data]+[(u,h-1) for u in range(more)]
    data.extend((0,h+j) for j in range(p))
    return size+more,h+p,data


def build(rule,r):
    key,args=rule
    if key=='paired':
        return two_stars(*args,r)
    core,shallow,ss,p=args
    ext=_ext()
    if core[0]=='internal':
        g,c=ext.pendant.build(core[1],0)
        assert c==0
    else:
        g=ext._realize(core[1])
    l,h,edges=_outside(key,shallow,ss,p)
    n=len(g)-1
    center=l+r+n
    out={i:set() for i in range(center+h)}
    for x,y in edges:
        ext._edge(out,x,center+y)
    for x in range(l,l+r):
        ext._edge(out,x,center)
    for x,ys in g.items():
        for y in ys:
            if x<y:
                ext._edge(out,center-x,center-y)
    return out,center
