"""Optional offline regeneration of the bounded proof table, requiring g++.

No tree examples, benchmark data, IDs or numerical input labelings are used.
The proof verifier and the constructor never import or execute this file.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from hashlib import sha256
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'audit'))
from check_pendant import profiles, shapes, verify, extra_shapes, extra_profiles


def derive(binary, shape):
    extra = sum(shape)+len(shape)+1>11
    profile = list(extra_profiles(shape) if extra else profiles(shape))
    stem = ''.join(str(k) for k in shape)
    known = {}
    # Among general certificates prefer one whose center stays zero.
    modes = ('center','general') if extra else ('general','center','fixed')
    for mode in modes:
        fixed = mode=='fixed'
        requests = [key.split('.')[1] for key,v,ix in profile if (ix is not None)==fixed
                    and (not extra or key not in known)]
        if not requests:
            continue
        result = run([binary,mode],text=True,capture_output=True,
                     input='\n'.join([stem]+requests)+'\n',check=True)
        for line in result.stdout.splitlines():
            key,word=line.split()
            known[key]=word
    for key,v,ix in profile:
        verify(shape,v,ix,known[key])
    return [key+' '+word+'\n' for key,word in known.items()]


def main():
    with TemporaryDirectory(dir='.') as tmp:
        binary = Path(tmp).resolve()/'derive'
        run(['g++','-O3','-std=c++17',HERE/'derive.cpp','-o',binary],check=True)
        for filename,inputs in [('pendant.rules',[a for h in range(5,12) for a in shapes(h)]),
                                ('complete.rules',list(extra_shapes()))]:
            with ThreadPoolExecutor(max_workers=4) as pool:
                rows = pool.map(lambda a:derive(binary,a),inputs)
                data = ''.join(sorted(line for group in rows for line in group)).encode('ascii')
            print(filename,len(data.splitlines()),'rules, sha256',sha256(data).hexdigest())
            if data!=(HERE.parent/filename).read_bytes():
                raise ValueError('The reconstructed table differs from the distributed table.')
        print('Reproduced exactly')


if __name__=='__main__':
    main()
