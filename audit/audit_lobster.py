"""Exercise the two-arm constructor directly on the original audit inputs."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from adversarial_generator import enumerate_diameter6_trees, generate_adversarial_suite, permute_vertex_ids
from verify_graceful import audit_script_integrity, verify_graceful_labeling
from proofs import lobster


def deep_arm_count(edges):
    # Recover the center by simultaneous leaf removal, independently of the
    # constructor's parser. Each arm surviving two rounds is long.
    g = {}
    for x,y in edges:
        g.setdefault(x,set()).add(y)
        g.setdefault(y,set()).add(x)
    for _ in range(2):
        for v in [i for i,row in g.items() if len(row)==1]:
            g[g.pop(v).pop()].remove(v)
    return len(g)-1


def run(items):
    seen = checked = 0
    for i,t in enumerate(items):
        edges = t.edges
        seen += 1
        if deep_arm_count(edges)!=2:
            continue
        for case in (edges,permute_vertex_ids(edges,i+32768,shift=987)):
            f = lobster.construct_graceful_labeling(case)
            labeled = [(f[x],f[y]) for x,y in case]
            for test in (verify_graceful_labeling(case,f,expected_diameter=6),
                         verify_graceful_labeling(case,labeled_edges_output=labeled,expected_diameter=6)):
                if not test.valid:
                    raise ValueError((t.case_id,test))
        checked += 1
    print("input trees",seen,"two-arm trees verified",checked,flush=True)
    return seen,checked


if __name__ == '__main__':
    for name in ("lobster","extended_labeling","pendant","construct_labeling"):
        result = audit_script_integrity(ROOT/"proofs"/(name+".py"))
        if result.findings:
            raise ValueError(result.findings)
    print("Constructor AST checks passed")
    n,a = run(t for m in range(6,18) for t in enumerate_diameter6_trees(m))
    k,b = run(generate_adversarial_suite())
    if (n,k)!=(21667,1179):
        raise ValueError("Unexpected sample size")
    print("PASS",a+b,"two-arm trees, both verification modes and both vertex orders")
