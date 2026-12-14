"""Independent universal arithmetic checks for three mixed long arms."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import zlib

from check_lobster import crossed,digits,require

TABLE = Path(__file__).resolve().parents[1]/'certificates'/'four_hubs.txt.z'


def read():
    blob = TABLE.read_bytes()
    print(TABLE.name,sha256(blob).hexdigest(),flush=True)
    out = {}
    for row in zlib.decompress(blob).splitlines():
        require(len(row)>14 and row[13:14]==b' ' and row[:13] not in out)
        out[row[:13]] = row[14:]
    return out


def primaries():
    types = list(product(range(3),(1,2),range(1,5)))
    for arms in combinations_with_replacement(types,3):
        for r,o,e in product(range(3),range(6),range(8)):
            yield (r,)+tuple(t[0] for t in arms)+(o,e)+sum((t[1:] for t in arms),())


def refine(k):
    # The possibilities are no increment, a positive odd-star increment,
    # or a positive even-star increment and no odd-star increment.
    for choices in product((0,1,2),repeat=3):
        v = list(k)
        for i,c in enumerate(choices):
            if c:
                v[5+2*i+c] += 2*c
        yield tuple(v)


def check(k,record,wide):
    grow = [max(k[4:6])>=4]
    grow += [not wide or k[i]>2 or k[i+1]>4 for i in (6,8,10)]
    spec,word,proof = record.decode('ascii').split()
    require(len(spec)>=16 and spec.isdecimal() and set(word)<=set('abcdoqfje'))
    crossed(k,4,4,(spec,word,proof),growth=grow)
    return grow


def code(k):
    return bytes(48+x for x in k)


def cases(data):
    count = Counter()
    for k in primaries():
        count['primary'] += 1
        name = b'A'+code(k)
        if name in data:
            count['A'] += 1
            row = data.pop(name)
            yield name,k,row,check(k,row,False)
        else:
            count['splits'] += 1
            for v in refine(k):
                name = b'B'+code(v)
                row = data.pop(name)
                count['B'] += 1
                yield name,v,row,check(v,row,True)
    require(not data and count['primary']==374400 and count['splits']*27==count['B'])
    print('Checked all mixed three-arm records',dict(count),flush=True)


if __name__=='__main__':
    for _ in cases(read()):
        pass
