"""Offline regeneration of Theorem L. No particular trees or test inputs are read."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'audit'))
from check_compact import shapes,profiles,PATH


def derive(binary,a):
    rows=list(profiles(a))
    stem=''.join(map(str,a))
    known={}
    for mode in ('compact','compactloose','compactfixed'):
        fixed=mode=='compactfixed'
        queries=[k.split('.')[1] for k,v,j in rows if k not in known and (j is not None)==fixed]
        if not queries:
            continue
        raw='\n'.join([stem]+queries)+'\n'
        result=run([binary,mode],input=raw,text=True,capture_output=True,check=True)
        for line in result.stdout.splitlines():
            name,rule=line.split()
            known[name]=rule
    return [key+' '+known[key]+'\n' for key,v,j in rows]


def main():
    with TemporaryDirectory(dir='.') as tmp:
        dest=Path(tmp).resolve()/'derive'
        run(['g++','-std=c++17','-O3',HERE/'derive.cpp','-o',dest],check=True)
        with ThreadPoolExecutor(max_workers=3) as pool:
            output=pool.map(lambda a:derive(dest,a),shapes())
            raw=''.join(sorted(line for block in output for line in block)).encode('ascii')
        print('Derived',len(raw.splitlines()),'rules, sha256',sha256(raw).hexdigest())
        if raw!=PATH.read_bytes():
            raise ValueError('Regenerated data differ from the supplied proof')
        print('Reproduced exactly')


if __name__=='__main__':
    main()
