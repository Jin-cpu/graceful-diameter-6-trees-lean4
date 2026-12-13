"""Prepare a separate low-memory build of the legacy modules. Never edit the originals.

Usage: python audit/staged_lean.py NEW_DIRECTORY
Then run lake build from NEW_DIRECTORY. Only the three modules below are split.
This test is supplemental to checking the new modules against unmodified Basic.
"""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]/'lean'
PARTS = {
    'Stage2': ([936,1635,2128,2651,3003,3418],'fdae8f9b50cc0c1dd90b79b22fcf0e858bbfd14828ada99d08223c52098ab447'),
    'Theorems1': ([351,1137,2841,3297],'2d3b1ace3873dda3d85bf5660b3ff6c3c9b24d33ad00c991e0e3021952b62af0'),
    'Theorems1B': ([661,1298,2364],'647494851d3238d07832bb3308dc745d0a22a6feffafcd12352ffc3fba4919bb')
}


def prepare(dest):
    dest.mkdir(exist_ok=False)
    for name in ('GracefulDiam6.lean','lean-toolchain','lake-manifest.json'):
        if (ROOT/name).is_file():
            shutil.copyfile(ROOT/name,dest/name)
    lake = (ROOT/'lakefile.toml').read_text()
    (dest/'lakefile.toml').write_text(lake.replace('defaultTargets = ',
        'weakLeanArgs = ["-j3", "-DmaxHeartbeats=1600000"]\ndefaultTargets = '))
    folder=dest/'GracefulDiam6'
    folder.mkdir()
    for path in (ROOT/'GracefulDiam6').glob('*.lean'):
        name=path.stem
        if name not in PARTS:
            shutil.copyfile(path,folder/path.name)
            continue
        breaks,expected=PARTS[name]
        text=path.read_text()
        if sha256(text.encode()).hexdigest()!=expected:
            raise ValueError(f'{name} differs from the baseline. Recheck module boundaries.')
        for sym in re.findall(r'^private (?:theorem|def) (\w+)',text,re.M):
            text=re.sub(r'\b'+sym+r'\b',name+'Local_'+sym,text)
        lines=text.replace('private theorem ','theorem ').replace('private def ','def ').splitlines(True)
        prev,hdr=1,''
        for j,end in enumerate(breaks+[len(lines)+1]):
            mod=name+(str(j+1) if j<len(breaks) else '')
            body=hdr+''.join(lines[prev-1:end-1])+('\nend GracefulDiam6\n' if mod!=name else '')
            (folder/(mod+'.lean')).write_text(body)
            prev,hdr=end,'import GracefulDiam6.'+mod+'\nnamespace GracefulDiam6\n'


if __name__=='__main__':
    prepare(Path(sys.argv[1]))
