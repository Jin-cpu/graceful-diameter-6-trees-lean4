"""Build the extension modules, or audit all theorem names in a staged build."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from audit_lean import ALLOWED_AXIOMS, extract_exported_theorems, scan_banned_tokens

ROOT = Path(__file__).resolve().parents[1]
SAFE_LEAN = ROOT/'lean'/'safe_lean.py'
MODULES = [
    'IntervalCover', 'EndpointLift', 'ThreePairs', 'OpenCut',
    'BatchWalk', 'ParityWalk', 'AlphaRows', 'PairedFamily', 'SkipTape',
    'AttainableCalculus', 'Stage2Atoms', 'OddBranchCalculus',
    'Stage1Bridge', 'Superdock62Certs', 'Superdock62', 'KCutClosure',
    'DoubledForest', 'ShiftReflectCore', 'ShiftReflect',
    'TwoCursorCerts', 'TwoCursorWalk', 'TwoCursorStage2', 'TwoCursor',
    'ShiftReflectExt', 'ShiftReflectGap', 'ShiftReflectPin', 'Superdock62Ext', 'AlphaGlue',
    'TwoCursorStretchCerts', 'TwoCursorStretch', 'TwoCursorStretchWm',
    'Superdock62Grid', 'Superdock62OddGap', 'Superdock62TwoDeep', 'Superdock62Check',
    'Superdock62Ranks', 'Superdock62Layers', 'Superdock62Travel', 'Superdock62Blocks',
    'Superdock62Rows', 'Superdock62OddOdd', 'Superdock62Uniform',
    'Superdock62Insert',
    'Superdock62Mixed',
    'Superdock62Pairs',
    'Superdock62MixedRows',
    'Superdock62Phase',
    'Superdock62Cross',
    'Superdock62PhaseRows',
    'Superdock62Fold',
    'Superdock62CrossCounts',
    'Superdock62TwoLane', 'Superdock62Shifted', 'Superdock62Partition',
    'OddDegreeWalk', 'OddDegreeSymbols', 'OddDegreeRows', 'OddDegreeRecipe',
    'OddDegreeTable', 'OddDegreePair', 'OddDegreeTree', 'OddDegreeQuadWalk',
    'OddDegreeColors', 'OddDegreeSwitch', 'OddDegreeSwitchTable', 'OddDegreeSix',
    'OddDegreePeel', 'OddDegreeCover', 'OddDegreeBand', 'OddDegreeSegments',
    'OddDegreePayment', 'OddDegreeTiles', 'OddDegreeTrace', 'OddDegreeExpand',
    'OddDegreeOutline', 'OddDegreeSplit',
    *(f'OddDegreeCases{k:02}' for k in range(8)),
    'OddDegreeNodes', 'OddDegreeComplete', 'OddDegreeEnds', 'OddDegreeReserve', 'OddDegreeFull',
    'OddDegreeEven', 'OddDegreeAnchor', 'Superdock62Reduce',
    'SDOneSegments', *(f'SDOneCases{k:02}' for k in range(10)), 'SDOneNodes',
    'SDOneEntry', 'SDOneComplete0', 'SDOneComplete1', 'Superdock62One',
    'SD62Layout', 'SD62Forest', 'SD62Strip', 'SD62Runs', 'SD62Twin', 'SD62Pin',
    'SD62Routes', 'SDTwoCases', 'SDTwoComplete', 'Superdock62Two',
    'SD62CrossRuns', 'SD62Ranges', 'SD62Arch', 'SD62Merge', 'SDFourRoutes',
    'SDFourSegments', 'SDFourCases', 'SDFourComplete', 'Superdock62Four',
    'SD62DuoRuns', 'SD62DuoEO', 'SD62DuoPin', 'SD62DuoOE', 'SDDuoRoutes',
    'SDDuoCases', 'SDDuoComplete', 'Superdock62Duo',
    'SD62Prefix', 'SD62Fan', 'SD62FanCross', 'SD62RelayEO', 'SD62RelayCross',
    'SD62RelayPin', 'SD62RelayTriple', 'SD62Keep', 'SD62Recall', 'SDRecallSplit',
    'SDRecallGuard', 'SDRecallSpecial', 'SDRecallSegments',
    *(f'SDRecallCases{k}' for k in range(3)), 'SDRecallNodes', 'SDRecallComplete',
    'Superdock62Three', 'SD62Slide', 'SD62Transfer', 'SD62Install', 'SD62Gap', 'SD62GapLift',
    'Superdock62Unified',
]


def _lean_env():
    env = os.environ.copy()
    if shutil.which('lake', path=env.get('PATH')):
        return env
    candidates = []
    if env.get('ELAN_HOME'):
        candidates.append(Path(env['ELAN_HOME'])/'bin')
    candidates.extend([Path.home()/'.elan'/'bin', Path(r'E:\.elan\bin')])
    for bin_dir in candidates:
        if (bin_dir/'lake.exe').is_file() or (bin_dir/'lake').is_file():
            env['PATH'] = str(bin_dir) + os.pathsep + env.get('PATH', '')
            env.setdefault('ELAN_HOME', str(bin_dir.parent))
            break
    return env


def _run_lean(cmd, cwd, max_mb=4096, timeout=180, input_text=None, capture=False):
    full_cmd = cmd
    if os.name == 'nt' and SAFE_LEAN.is_file():
        full_cmd = [
            sys.executable, str(SAFE_LEAN),
            '--max-mb', str(max_mb),
            '--timeout', str(timeout),
            '--', *cmd,
        ]
    kwargs = {'cwd': cwd, 'env': _lean_env()}
    if input_text is not None:
        kwargs['text'] = True
        kwargs['input'] = input_text
    if capture:
        kwargs['stdout'] = subprocess.PIPE
    return subprocess.run(full_cmd, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--staged', type=Path, help='Already-built copy from staged_lean.py')
    parser.add_argument('--max-mb', type=int, default=4096,
                        help='Windows JobObject memory limit in MB via safe_lean.py (default: 4096)')
    opt = parser.parse_args()
    orig = ROOT/'lean'
    folder = orig/'GracefulDiam6'
    names = []
    if opt.staged:
        files = sorted(folder.glob('*.lean'))+[orig/'GracefulDiam6.lean']
        source = 'import GracefulDiam6\n'
        lean = opt.staged
    else:
        files = [folder/(stem+'.lean') for stem in MODULES]
        source = ''.join('import GracefulDiam6.'+stem+'\n' for stem in MODULES)
        lean = orig
    for path in files:
        hits = scan_banned_tokens(path)
        if hits:
            raise ValueError((path, hits))
        names.extend(extract_exported_theorems(path))
    for witness in ('extension_witnesses.lean', 'superdock62_mixed_witnesses.lean'):
        witness_hits = scan_banned_tokens(ROOT/'audit'/witness)
        if witness_hits:
            raise ValueError(('audit/'+witness, witness_hits))
    lean_mem = str(max(2048, opt.max_mb - 512))
    if opt.staged:
        print('Original-layout sources scanned', len(files), 'banned tokens 0')
    else:
        for stem in MODULES:
            res = _run_lean(['lake', 'build', 'GracefulDiam6.'+stem], cwd=lean, max_mb=opt.max_mb)
            res.check_returncode()
        res = _run_lean(
            ['lake', 'env', 'lean', '-M', lean_mem, '-j', '1', '../audit/extension_witnesses.lean'],
            cwd=lean, max_mb=opt.max_mb,
        )
        res.check_returncode()
        res = _run_lean(
            ['lake', 'env', 'lean', '-M', lean_mem, '-j', '1', '../audit/superdock62_mixed_witnesses.lean'],
            cwd=lean, max_mb=opt.max_mb,
        )
        res.check_returncode()
    source += ''.join('#print axioms '+name+'\n' for name in names)
    result = _run_lean(
        ['lake', 'env', 'lean', '-M', lean_mem, '-j', '1', '--stdin'],
        cwd=lean, max_mb=opt.max_mb, input_text=source, capture=True,
    )
    seen, used = set(), set()
    # Lean wraps axiom lists for long generated names. Join only list entries.
    output = re.sub(r',\r?\n[ \t]+(?=[\w.]+[,\]])', ', ', result.stdout)
    for line in output.splitlines():
        if not opt.staged:
            print(line)
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if m:
            actual = {s.strip() for s in m[2].split(',') if s.strip()}
            if actual-ALLOWED_AXIOMS:
                raise ValueError(line)
            seen.add(m[1])
            used.update(actual)
            continue
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if m:
            seen.add(m[1])
        elif opt.staged:
            print(line)
    result.check_returncode()
    if set(names)!=seen or not seen or len(seen)!=len(names):
        raise ValueError(set(names)^seen)
    if opt.staged:
        print('Staged integration (three split legacy modules) verified', len(seen),
              'exported theorems')
        print('Observed axioms', sorted(used))
    else:
        print(f'PASS {len(seen)} exported theorems in {len(MODULES)} modules')


if __name__ == '__main__':
    main()
