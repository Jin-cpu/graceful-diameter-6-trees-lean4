"""Universal two-long-arm construction for trees of diameter six.

The index dispatches on the sizes of *classes* of children, with periods
two and four. Each entry identifies an affine transfer rule, never labels
for an instance. See proofs/lobster.md and audit/check_lobster.py.
"""
from functools import lru_cache
from pathlib import Path
import struct
import zlib

if __package__:
    from . import pendant
else:
    import pendant

ROOT = Path(__file__).resolve().parents[1] / "certificates"
# Parity word, followed by the corresponding order of visits.
ATOMS = {
    "o": ("1", (0,)),
    "q": ("2222", (0, 1, 0, 3, 2, 3)),
    "l": ("2022", (0, 1, 0, 3, 2, 3)),
    "r": ("2202", (0, 1, 0, 3, 2, 3)),
    "f": ("21112", (0, 3, 2, 1, 4)),
    "j": ("212212", (0, 3, 4, 1, 2, 5)),
}


@lru_cache(maxsize=1)
def _tables():
    ids = zlib.decompress((ROOT/"lobster.index.z").read_bytes())
    main = [line.split() for line in (ROOT/"lobster.rules").read_text("ascii").splitlines()]
    extra = {}
    for line in (ROOT/"lobster.extra").read_text("ascii").splitlines():
        key, spec, template, proof = line.split()
        extra[key] = spec[2:], template, proof
    return ids, main, extra


def _cap(n, period, start=4):
    return n if n < start else start+(n-start)%period


def _profile(bs, r):
    """Order the two arms by the *reduced* counts. Entry zero is the center."""
    groups = [(r, [len(b) for b in bs if not any(b)])]
    groups.extend((b.count(0), [x for x in b if x]) for b in bs if any(b))
    if len(groups) != 3:
        raise ValueError("Expected two long arms")
    rows = []
    for p, values in groups:
        odd = sorted(x for x in values if x%2)
        even = sorted(x for x in values if not x%2)
        rows.append(((pendant.kind(p), _cap(len(odd), 2), _cap(len(even), 4)), p, odd, even))
    rows[1:] = sorted(rows[1:])
    key = tuple(row[0][0] for row in rows) + sum((row[0][1:] for row in rows), ())
    return key, [row[1] for row in rows], [v for row in rows for v in row[2:]]


def _select(key, leaves, stars):
    r, p, q, o, e, x, y, u, v = key
    a, b = 47*p+8*x+y-1, 47*q+8*u+v-1
    addr = (48*r+8*o+e)*10011 + b*(b+1)//2 + a
    ids, main, extra = _tables()
    rule, = struct.unpack_from("<H", ids, 2*addr)
    if rule:
        code, flags, proof = main[rule-1]
        return code, int(flags), proof, key
    prefix = ''.join(map(str, key))
    if prefix in extra:
        return (*extra[prefix], key)
    # Split only where a whole quota might be spent on reserved leaves.
    one = ''.join(str(sum(1 << i for i in range(3) if flag[i])) for flag in
                  ([p == 1 for p in leaves], [1 in row for row in stars[::2]]))
    if prefix+one in extra:
        return (*extra[prefix+one], key)
    two = ''.join(str(sum(1 << i for i in range(3) if flag[i])) for flag in
                  ([p == 2 for p in leaves], [row.count(1) >= 2 for row in stars[::2]]))
    if prefix+two+one in extra:
        return (*extra[prefix+two+one], key)
    even = str(sum(1 << i for i in range(3) if 2 in stars[2*i+1]))
    if prefix+even+two+one in extra:
        return (*extra[prefix+even+two+one], key)
    # The larger representatives still have periods two and four.
    larger = key[:3] + tuple(_cap(len(values), 2, 6) if not i%2 else key[3+i]
                              for i, values in enumerate(stars))
    refined = "R"+''.join(map(str, larger))+two+one
    if refined in extra:
        return (*extra[refined], larger)
    high = key[:3] + tuple(_cap(len(v), 4, 8) if i%2 else larger[3+i]
                            for i,v in enumerate(stars))
    label = "S"+''.join(format(n,"x") for n in high)
    suffix = even+two+one
    if label+suffix in extra:
        return (*extra[label+suffix], high)
    a, b = stars[4].count(1), stars[3].count(2)
    suffix = str(min(3,a))+str(min(2,b))+suffix
    if label+suffix in extra:
        return (*extra[label+suffix], high)
    suffix = str(min(4,a))+str(min(3,b))+suffix
    if label+suffix in extra:
        return (*extra[label+suffix], high)
    return None


def _blocks(code, recipe, key, stars):
    counts = [len(values)-int(c) for values, c in zip(stars, code[3:9])]
    if isinstance(recipe, int):
        # Complete the preceding run of evens before processing new odds.
        out = []
        pending = 0
        for x in code[9:]:
            i = int(x)//2
            o, e = counts[2*i:2*i+2]
            if not o:
                pending += e
                continue
            pay = (-pending)%4
            assert pay <= e
            out.append("q"*((pending+pay)//4))
            if recipe & (1 << i):
                out.append("f")
                o -= 3
                e -= 2
            out.append("o"*o)
            pending = e-pay
        out.append("e"*pending)
        return ''.join(out)
    # Each marked gap belongs to a single parent. Additional stars at that
    # gap come in closed pairs of odd demands or quartets of even demands.
    for i, marker in enumerate("abc"):
        o, e = (len(stars[2*i+j])-key[3+2*i+j] for j in (0, 1))
        recipe = recipe.replace(marker, "o"*o + "q"*(e//4))
    return recipe


def _chain(blocks):
    word, visits = [], []
    for c in blocks.rstrip("e"):
        part, route = ATOMS[c]
        visits.extend(len(word)+j for j in route)
        word.extend(part)
    n = blocks.count("e")
    a = len(word)
    visits.extend(range(a, a+n))
    visits.extend(range(a+n-2, a-1, -1))
    word.extend("2"*n)
    return word, visits


def _realize(leaves, stars, code, proof, blocks, *, triple=False):
    raw, flags, order = proof.split(":")
    cut, *rank = [int(x, 16) for x in raw]
    reserved = [int(x, 16) for x in flags[:-1]]
    outer = None if flags[-1] == "-" else int(flags[-1], 16)
    old = [int(x, 16) for x in order]
    # G uses hubs consisting of the center and two arms. M has a separate
    # center and uses its three children as hubs, in the same group order.
    hubs = len(leaves)
    parents = [0]*(hubs-1+int(triple))
    todo = [0]*int(triple)+list(leaves)
    new = {}
    for i, c in enumerate(code[hubs:3*hubs]):
        z = int(c)
        parents.extend([i//2+int(triple)]*z)
        todo.extend(stars[i][:z])
        new[i] = iter(stars[i][z:])
    for i in reserved:
        parents.append(i)
        todo[i] -= 1
    outside = 0
    if outer is not None:
        outside, todo[outer] = todo[outer], 0
    word, visits = _chain(blocks)
    batch = [int(c)//2 for c in code[3*hubs:]]
    count = {i:sum(len(stars[j])-int(code[hubs+j]) for j in (2*i, 2*i+1)) for i in batch}
    h = len(word)
    hole = "0" in word
    if hole:
        # The second move deposits a leaf of an old vertex. In the new
        # alternating chain this label is visited on a zero-cost return.
        batch.insert(1, old[1])
        count[old[1]] = 1
        todo[old[1]] -= 1
    gap = sum(todo)+h+sum(sum(row[int(c):]) for row, c in zip(stars, code[hubs:3*hubs]))
    n = len(rank)+gap-1
    label = [x if x < cut else x+gap for x in rank]
    graph = {x:set() for x in range(n+1)}

    def edge(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for i, p in enumerate(parents, 1):
        edge(label[i], label[p])
    low = rank[old[-1]] >= cut
    seq = [cut+j//2 if (j%2==0)==low else cut+gap-1-j//2 for j in range(h)]
    values = dict(zip(label, todo))
    old_path = [label[i] for i in old]
    path = old_path + [seq[i] for i in visits]
    last = {x:i for i,x in enumerate(path)}
    left, right = cut, cut+gap-1
    owner = {}
    for j, x in enumerate(path):
        if j == len(old):
            for z, parity in zip(seq, word):
                values[z] = 0 if parity == "0" else next(new[2*owner[z]+int(parity)-1])
        if j+1 == len(path):
            assert right-left+1 == values[x]
            for t in range(left, right+1):
                edge(x, t)
            break
        delta = x+path[j+1]-left-right
        if j < len(batch):
            i = batch[j]
            d = count[i]
            if j+1 == len(batch):
                # Last batch ends the alternating sequence with total bias 0 or +/-1.
                bias = (h%2)*(1 if low else -1) - (left+right-(2*cut+gap-1))
                pay = values[x] if last[x] == j else abs(delta-bias)
                d += pay
                values[x] -= pay
            assert d >= abs(delta) and (d-delta)%2 == 0
        else:
            d = values[x] if last[x] == j else abs(delta)
            values[x] -= d
        assert abs(delta) <= d <= right-left+1 and (d-delta)%2 == 0
        ll, rr = left+(d+delta)//2, right-(d-delta)//2
        for s in (range(left, ll), range(rr+1, right+1)):
            for t in s:
                edge(x, t)
                if j < len(batch):
                    owner[t] = batch[j]
        left, right = ll, rr
    if not outside:
        return graph, label[0]
    if label[outer] == 0:
        for t in range(n+1, n+1+outside):
            graph[t] = {0}
            graph[0].add(t)
        return graph, label[0]
    assert label[outer] == n
    shifted = {x+outside:{v+outside for v in vs} for x,vs in graph.items()}
    for t in range(outside):
        shifted[t] = {n+outside}
        shifted[n+outside].add(t)
    return shifted, label[0]+outside


def build(bs, r):
    """Input uses one list of child leaf counts per non-pendant L1 vertex."""
    key, leaves, stars = _profile(bs, r)
    if sum(map(len, stars)) <= 8:
        return pendant.build(bs, r)
    if not any(leaves[1:]) and not stars[0] and not stars[1] and not stars[3] and not stars[5]:
        if (len(stars[2])+len(stars[4]))%2 == 0:
            # The centered even-total mirror proof in extensions.md §3.
            if __package__:
                from . import extended_labeling as ext
            else:
                import extended_labeling as ext
            x, y = sorted(bs, key=len, reverse=True)
            k = (len(x)+len(y))//2
            if k%2 == 0 and len(y)%2:
                g, center = ext._run_spine(ext._reserve_mirror(x, y))
                assert center == 0
            else:
                subset = list(range(1, len(y)//2+1)) + list(range(k-len(y)//2+1, k+1))
                if len(y)%2:
                    subset.append((k+1)//2)
                g = ext.base._build_2C_mirror_split(ext._upstream_spec([x, y])[0], 0, 1, subset)
            return ext.base._apply_free_leaf_peeling(g, r)
    plan = _select(key, leaves, stars)
    if plan is None:
        assert not any(leaves) and not any(stars[i] for i in (0,1,2,5))
        return _fixed_border(stars[4], stars[3])
    code, recipe, proof, reduced = plan
    return _realize(leaves, stars, code, proof, _blocks(code, recipe, reduced, stars))


def _fixed_border(odd, even):
    """An explicit assignment of the remaining old leaves at both ends of the gap."""
    e = len(even)
    assert len(odd) >= 6 and len(odd)%2 == 0
    if e == 3:
        a, b = 3, 2
        rank = [2,8,1,0,3,6,4,5,7]
        reserve, boundary = [3], [5,3,4,4,6,5,7]
    elif e == 4:
        a, b = 4, 3
        rank = [2,10,8,0,1,3,7,4,6,9,5]
        reserve, boundary = [3], [3,4,4,5,5,6,9,6,7,8]
    else:
        assert e >= 6 and e%2 == 0
        a, b = 2, 4
        rank = [0,10,11,1,8,6,4,5,7,2,9,3]
        reserve, boundary = [3,3,5], [4,4,8,7]
    assert odd[:b] == [1]*b
    assert even[:a-int(e<=4)] == [2]*(a-int(e<=4))
    # On the small side the first selected even star is the largest one.
    outside = even[-1]-2 if e <= 4 else 0
    parents = [0,0]+[1]*a+[2]*b+reserve
    first, second = odd[b:], even[a:]
    h = len(first)+len(second)+int(e>4)
    gap = h+sum(first)+sum(second)+len(boundary)
    n = len(rank)+gap-1
    cut = 4 if e <= 4 else 8
    label = [x if x<cut else x+gap for x in rank]
    if e <= 4:
        label = [n-x for x in label]
        cut = len(rank)-cut
    g = {i:set() for i in range(n+1)}

    def edge(u,v):
        g[u].add(v)
        g[v].add(u)

    for i,p in enumerate(parents,1):
        edge(label[p],label[i])
    seq = [cut+i//2 if i%2 == 0 else cut+gap-1-i//2 for i in range(h)]
    m = len(first)
    for x in seq[:m]:
        edge(label[2],x)
    quotas = first[:]
    blocks = "o"*m
    if second:
        edge(label[6],seq[m+1])
        for x in [seq[m]]+seq[m+2:]:
            edge(label[1],x)
        quotas += second[:1]+[0]+second[1:]
        blocks += "l"+"e"*(len(second)-3)
    left, right = cut+(h+1)//2, cut+gap-1-h//2
    t = (len(boundary)+1-h%2)//2
    for j,p in enumerate(boundary):
        edge(label[p],left+j if j<t else right-j+t)
    left, right = left+t, right-(len(boundary)-t)
    assert left+right == 2*cut+gap
    _, route = _chain(blocks)
    last = {i:j for j,i in enumerate(route)}
    for j,i in enumerate(route):
        if j+1 == len(route):
            assert quotas[i] == right-left+1
            for x in range(left,right+1):
                edge(seq[i],x)
            break
        delta = seq[i]+seq[route[j+1]]-left-right
        pay = quotas[i] if j == last[i] else abs(delta)
        assert pay >= abs(delta) and (pay-delta)%2 == 0
        quotas[i] -= pay
        ll, rr = left+(pay+delta)//2, right-(pay-delta)//2
        for x in range(left,ll):
            edge(seq[i],x)
        for x in range(rr+1,right+1):
            edge(seq[i],x)
        left, right = ll, rr
    if not outside:
        return g,label[0]
    assert label[3] == n
    shifted = {x+outside:{y+outside for y in row} for x,row in g.items()}
    for x in range(outside):
        shifted[x] = {n+outside}
        shifted[n+outside].add(x)
    return shifted,label[0]+outside


def construct_graceful_labeling(edges):
    """Label a diameter-six lobster directly, without the legacy dispatcher."""
    if __package__:
        from . import construct_labeling as base
    else:
        import construct_labeling as base
    root = base._parse_diameter6_tree(list(edges))
    _, arms, shallow, leaves = root
    if len(arms) != 2:
        raise ValueError("Expected a diameter-six tree with two long arms")
    branches = [tuple(len(xs) for _,xs in row)+(0,)*len(p) for _,p,row in arms]
    branches.extend((0,)*len(xs) for _,xs in shallow)
    return base._map_labeled_adj_to_original(*root,*build(branches,len(leaves)))
