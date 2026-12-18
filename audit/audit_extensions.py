"""Strict independent checks of the extended constructor. Unsupported counts stay visible.

Run python audit/audit_extensions.py [--residuals PATH] from the repository root.
There are no skip lists or case identifiers in the constructor.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from adversarial_generator import (build_diameter6_edges, enumerate_diameter6_trees,
                                    generate_adversarial_suite, permute_vertex_ids)
from verify_graceful import verify_graceful_labeling, audit_script_integrity
from proofs import extended_labeling as ext
from proofs import construct_labeling as baseline
from audit_lean import scan_banned_tokens


def check_graph(edges, tag):
    labeling = ext.construct_graceful_labeling(edges)
    if not isinstance(labeling,dict):
        raise ValueError(tag)
    check = verify_graceful_labeling(edges,labeling,expected_diameter=6)
    if not check.valid:
        raise ValueError((tag,check))
    mapped = [(labeling[u],labeling[v]) for u,v in edges]
    check = verify_graceful_labeling(edges,expected_diameter=6,labeled_edges_output=mapped)
    if not check.valid:
        raise ValueError((tag,check))


def run(name,cases,misses,offset=0):
    count = Counter()
    route = Counter()
    for i,t in enumerate(cases,offset):
        x = t.edges
        if len(x)!=t.n_edges:
            raise ValueError(t.case_id)
        count['total']+=1
        original = baseline.classify_theorem_case(x)
        key = ext.classify_theorem_case(x)
        if original:
            count['baseline']+=1
            if original!=key:
                raise ValueError(t.case_id)
        permuted = permute_vertex_ids(x,10001+i,shift=789)
        if ext.is_in_theorem_scope(permuted)!=(key is not None):
            raise ValueError(t.case_id)
        if key is None:
            root,bs = ext._parse(x)
            misses.append(dict(case_id=t.case_id,family=t.family,n=len(x),r=len(root[-1]),
                               branches=bs))
            count['unsupported']+=1
            continue
        check_graph(x,t.case_id)
        check_graph(permuted,t.case_id)
        route[key]+=1
        count['verified']+=1
        count['symbolic' if key.startswith(('internal_', 'lobster_', 'oddarms_', 'mixed_', 'triple_', 'fourhub_', 'skiptape_', 'superdock62_', 'kcut_', 'doubled_', 'shiftreflect_', 'twocursor_', 'superdock62ext_', 'shiftreflectext_', 'twocursorstretch_', 'alphaglue_')) else 'direct']+=1
    print(f"{name:<13} {count['total']:6} {count['baseline']:9} {count['direct']:7}"
          f" {count['symbolic']:9} {count['verified']:9} {count['unsupported']:11}",flush=True)
    return count,route


def examples():
    for bs in (
        [(1,1)]*3,
        [(1,3),(5,7),(9,11)],
        [(2,4),(2,6),(2,8),(2,10)],
        [(2,4,6),(2,4,8),(2,6,8),(4,6,8)],
        [(2,)*m for m in (3,3,4,4,4,4)],
        [(2,4,6),(2,4,6,8,10)],
        [(1,3),(2,4,6)],
        [(1,3,0,0),(2,4,0,0)],
    ):
        edges = build_diameter6_edges(0,[],[(b.count(0),tuple(s for s in b if s)) for b in bs])
        check_graph(edges,repr(bs))
        print(f'n={len(edges):2}  {ext.classify_theorem_case(edges):20}  {bs}')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--residuals',type=Path)
    parser.add_argument('--extra',type=int,choices=range(18,23))
    opt=parser.parse_args()
    for stem in ('construct_labeling','extended_labeling','pendant','lobster','odd_arms','mixed_arms','alpha_rows','three_arms','pendant_loops','four_hubs','skip_tape','superdock62','kcut_closure','doubled_forest','shift_reflect','two_cursor','superdock62_ext','shift_reflect_ext','two_cursor_stretch','alpha_glue'):
        result=audit_script_integrity(ROOT/'proofs'/(stem+'.py'))
        if result.findings:
            raise ValueError(result.findings)
        print(stem,'AST clean')
    print('The supplemental constructors read separately certified rules derived offline.')
    for stem in ('IntervalCover','ThreePairs','EndpointLift','OpenCut','BatchWalk','ParityWalk','AlphaRows','PairedFamily','SkipTape','AttainableCalculus','Stage2Atoms','OddBranchCalculus','Stage1Bridge','Superdock62Certs','Superdock62','KCutClosure','DoubledForest','ShiftReflectCore','ShiftReflect','TwoCursorCerts','TwoCursorWalk','TwoCursorStage2','TwoCursor','ShiftReflectExt','Superdock62Ext','AlphaGlue','TwoCursorStretchCerts','TwoCursorStretch','TwoCursorStretchWm'):
        findings=scan_banned_tokens(ROOT/'lean'/'GracefulDiam6'/(stem+'.lean'))
        if findings:
            raise ValueError(findings)
        print(stem,'Lean token check clean')
    print('direct includes the baseline. symbolic is additional coverage from the pendant, complete, lobster and skip-tile certificates.')
    print('cohort         total  baseline  direct  symbolic  verified unsupported')
    missed=[]
    a,ra=run('exhaustive',(t for n in range(6,18) for t in enumerate_diameter6_trees(n)),missed)
    b,rb=run('adversarial',generate_adversarial_suite(),missed)
    if opt.extra is not None:
        for n in range(18,opt.extra+1):
            other=[]
            count,_=run('extra n='+str(n),enumerate_diameter6_trees(n),other)
            if other:
                print('First extra unsupported tree', other[0])
    if (a['total'],b['total'])!=(21667,1179):
        raise ValueError('unexpected cohort size')
    print('Each covered input passed the map and labeled-edge modes, before and after ID permutation.')
    print('Verified counts by dispatch')
    for key in sorted(ra+rb):
        print(f'{key:<38} {ra[key]:5} {rb[key]:4}')
    print('Additional handoff examples, zero denotes a sibling leaf')
    examples()
    print('Unsupported by family',dict(Counter(m['family'] for m in missed)))
    if opt.residuals:
        opt.residuals.write_text(''.join(json.dumps(t,separators=(',',':'))+'\n' for t in missed))
    if missed:
        print('GLOBAL GATE INCOMPLETE, unsupported inputs',len(missed))
        return 1
    print('All requested instances verified. Universal coverage requires a separate proof.')
    return 0


if __name__=='__main__':
    raise SystemExit(main())
