"""Theorem M. All complete diameter-six trees with three arms.

Each arm is a nonempty sequence of positive star sizes. Sorting and at
most eleven lookups select a single parametric rule. See three_arms.md.
"""
from functools import lru_cache
from pathlib import Path
import zlib

if __package__:
    from . import construct_labeling as base, lobster, mixed_arms, odd_arms, pendant
else:
    import construct_labeling as base, lobster, mixed_arms, odd_arms, pendant

DATA = Path(__file__).resolve().parents[1]/"certificates"/"three_arms.txt.z"


@lru_cache(maxsize=1)
def _index():
    result = {}
    for line in zlib.decompress(DATA.read_bytes()).decode('ascii').splitlines():
        key,spec,recipe,proof = line.split()
        # The first two digits give overlaps already implied by the walk.
        result[key] = spec[2:],recipe,proof
    return result


def _caps(stars,large):
    return tuple(lobster._cap(len(b),p,p+4 if large else 4)
                 for b,p in zip(stars,(2,4)*3))


def _prepare(bs):
    groups = []
    for b in bs:
        odd = sorted(s for s in b if s%2)
        even = sorted(s for s in b if s%2==0)
        groups.append((lobster._cap(len(odd),2),lobster._cap(len(even),4),odd,even))
    return [v for _,_,o,e in sorted(groups) for v in (o,e)]


def _keys(stars):
    def encode(t):
        return ''.join(format(x,'x') for x in t)

    small,large = _caps(stars,False),_caps(stars,True)
    yield 'A'+encode(small),small
    prefix = encode(large)
    yield 'B'+prefix,large

    def mask(i,t):
        return str(sum(1<<k for k,row in enumerate(stars[i::2])
                       if len(row)>=t and row[t-1]==1+i))

    suffix = ''
    for t,letter in enumerate('CDEFGHI',1):
        suffix = mask(0,t)+(mask(1,t-2) if t>2 else '')+suffix
        yield letter+prefix+suffix,large
    for t,letter in enumerate('JK',6):
        suffix = mask(1,t)+suffix
        yield letter+prefix+suffix,large


def _select(stars):
    data = _index()
    for key,values in _keys(stars):
        if key in data:
            return key,(0,0,0)+values,data[key]
    raise AssertionError('Incomplete three-arm certificate')


def build(bs):
    """Construct the labeled adjacency sets and the label of the center."""
    if len(bs)!=3 or not all(b and min(b)>0 for b in bs):
        raise ValueError('Three complete arms required')
    if all(len(b)%2 for b in bs):
        return odd_arms.build(bs)
    if all(min(odd_arms.counts(b)) for b in bs):
        return mixed_arms.build(bs)
    if sum(map(len,bs))<=8:
        return pendant.build(bs,0)
    stars = _prepare(bs)
    _,key,(code,recipe,proof) = _select(stars)
    blocks = lobster._blocks(code,recipe,key,stars)
    return lobster._realize([0]*3,stars,code,proof,blocks,triple=True)


def construct_graceful_labeling(edges):
    root = base._parse_diameter6_tree(list(edges))
    _,arms,shallow,leaves = root
    if shallow or leaves or any(p for _,p,_ in arms):
        raise ValueError('Expected a complete tree')
    bs = [tuple(len(xs) for _,xs in row) for _,_,row in arms]
    return base._map_labeled_adj_to_original(*root,*build(bs))
