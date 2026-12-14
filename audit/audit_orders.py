"""Run the four independent verifier checks for each tree on 20 through 22 edges."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
from itertools import islice
from audit_extensions import run, enumerate_diameter6_trees


def batches(n):
    entries=enumerate_diameter6_trees(n)
    start=0
    while True:
        packet=list(islice(entries,1000))
        if not packet:
            return
        yield n,start,packet
        start+=len(packet)


def evaluate(job):
    n,start,packet=job
    for i,t in enumerate(packet,start+1):
        if t.case_id!=f'exh_n{n}_{i:06d}':
            raise ValueError(t.case_id)
    missing=[]
    with redirect_stdout(StringIO()):
        counts,routes=run(str(n),packet,missing,offset=start)
    if missing or counts['verified']!=len(packet):
        raise ValueError((n,missing[:3]))
    return counts,routes


def main():
    total=0
    with ProcessPoolExecutor(max_workers=5) as pool:
        for n in (20,21,22):
            count=Counter()
            routes=Counter()
            for tally,route in pool.map(evaluate,batches(n)):
                count.update(tally)
                routes.update(route)
            if not count['total'] or count['total']!=sum(routes.values()):
                raise ValueError(n)
            print('n',n,'verified',count['verified'],'of',count['total'],
                  'compact dispatch',routes['internal_compact'],flush=True)
            total+=count['verified']
    print('PASS',total,'trees, four checks per input')


if __name__=='__main__':
    main()
