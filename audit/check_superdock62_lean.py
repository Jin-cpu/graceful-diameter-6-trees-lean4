"""Exercise the Lean bridge one protected build at a time, including rejection cases."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit.check_superdock62_seam import rows as six_rows
from audit.export_superdock62_lean import ROOT, source, verify


def cases():
    yield "center", [[1, 2], [1, 1], [2, 2], [2, 2], [1]]
    yield "center", [[], [1, 1], [1, 1], [2, 2], [2]]
    yield "center", [[], [], [1, 1], [2, 2], [1]]
    yield "center", [[], [], [], [1, 1], [2], [2], [2]]
    yield "center", [[], [], [], [1, 1], [2], [2], [2], [2], [2]]
    yield "center", [[], [], [], [1, 1], [2], [2], [2, 2, 2]]
    yield "center", [[], [], [], [2, 2], [1], [1], [1]]
    yield "center", [[], [], [], [], [2], [1, 1, 2], [3]]
    yield "center", [[], [], [], [0, 0, 1], [0, 1]]
    yield "small", [[0], [1, 1], [2, 2], [], []]
    yield "small", [[1, 0]] * 4 + [[1, 1, 0]]
    yield "two", [[2], [1] * 8, [], [], []]
    yield "four", [[], [], [], [], [1, 1, 0], [1], [3, 0, 0]]
    yield "four", [[], [], [], [], [2, 4, 0], [2], [0]]
    yield "four", [[1, 2, 4], [1, 3, 0], [5, 1, 0, 0, 0], [], [], [], []]
    yield "four", [[3, 1, 2], [2, 4, 0], [6, 2, 0, 0, 0], [], [], [], []]
    yield "four", [[1+2*i, 2+2*i, 0] for i in range(5)] + [[], [], [], []]
    yield "cross", [[1, 1, 2], [1, 2, 0], [1, 2, 3, 0, 0], [1, 1, 0], [0]] + [[]]*4
    yield "fold", [[1, 2, 0], [1, 1, 2, 0, 0], [1, 1, 2, 2, 0], [1, 1, 2, 2, 2, 0, 0], [0]] + [[]]*4
    yield "fold", [[2], [1, 1, 2, 2, 0], [1, 1, 2, 2, 0]] + [[]]*4
    yield "turn", [[1, 2, 0], [3], [1, 1, 0], [3, 5, 0, 0, 0], [2, 4, 0],
                   [2, 4, 6, 0, 0], [2, 0, 0], [4, 0, 0], [6, 0, 0, 0, 0]] + [[]]*4
    yield "terminal", [[1, 2, 2, 2, 0, 0, 0], [1], [1, 1, 2, 4, 6], [0], [0, 0, 0]] + [[]]*4
    yield "bridge", [[2], [1, 0, 0], [0]] + [[]]*4
    yield "bridge", [[2], [1], [2, 0, 1]] + [[]]*4
    yield "bridge", [[2, 2, 2], [1], [1, 1, 1, 0, 0]] + [[]]*4
    yield "parity", [[1, 2, 0], [1, 1, 0], [2, 2, 0]] + [[]]*4
    yield "five", [[2, 2, 2], [1, 2, 0, 0, 0], [1, 2, 2, 0, 0, 0, 0]] + [[]]*4
    yield "five", [[2], [1, 1, 1, 0, 0], [1, 2, 0, 0, 0]] + [[]]*4
    yield "one", [[1, 1, 2], [2, 2, 0, 0, 0], [2, 0, 0]] + [[]]*4
    yield "normal", [[1, 2, 2, 2, 0], [1, 1, 0], [2, 0, 0]] + [[]]*4
    yield "open", [[2, 2, 2], [1, 2, 0, 0, 0], [1, 1, 0]] + [[]]*4
    yield "open", [[2, 2, 2], [1, 2, 2, 0, 0], [1, 1, 0]] + [[]]*4
    yield "three", [[1, 1, 2, 2, 2], [1, 2, 2, 0, 0, 0, 0], [1, 1, 1, 0, 0]] + [[]]*4
    yield "four", [[0], [2, 2, 2], [1, 1, 0]] + [[]]*4
    yield "split", [[2, 2, 2], [1, 0, 0], [1, 0, 0]] + [[]]*4
    yield "split", [[2, 2, 2], [1, 1, 0], [1, 0, 0]] + [[]]*4
    yield "split", [[2, 2, 2], [1, 1, 1, 2, 2, 0, 0, 0, 0], [1, 1, 1, 0, 0]] + [[]]*4
    yield "pivots", [[2], [2, 0, 0], [1, 0, 0]] + [[]]*4
    yield "donation", [[2], [1, 1, 0], [1, 0, 0]] + [[]]*4
    yield "rotation", [[1, 0, 0], [1, 1, 0], [2, 0, 0]] + [[]]*4
    yield "shell", [[2, 0, 0], [1, 1, 0], [0]] + [[]]*4
    yield "gap", [[2], [1, 0, 0], [1, 0, 0]] + [[]]*4
    yield "gap", [[1, 2, 3], [4, 5, 0], [3, 0, 0]] + [[]]*4
    yield "gap", [[1, 3, 5, 0, 0, 0, 0], [4], [5, 0, 0, 0, 0]] + [[]]*4
    yield "shell", [[1, 3, 7], [3, 5, 2, 4, 0, 0, 0], [2, 4, 4, 6, 0],
                    [2, 0, 0], [8, 0, 0, 0, 0]] + [[]]*4
    yield "partner", [[1, 1, 2], [1, 1, 0], [1, 2, 0]] + [[]]*4
    yield "partner", [[2, 0, 0], [0, 0, 0], [1]] + [[]]*4
    yield "uniform", [[3, 1], [1, 1], [1, 1], [1, 1], [1]]
    # Same terminal layout with both possible parities, including two shallow rows.
    for k in (1, 2):
        yield "uniform", [[k, k, 0, 0], [k + 2, k, 0, 0], [0, 0], [0, 0], [k, k, 0]]
        # The active version permits independently vanishing zero counts.
        yield "uniform", [[k, k], [k, k, 0, 0], [k + 2, k], [k, k], [k, k, 0], [0], [k]]
    # Two structural loops, then the minimal kernel, interleaved rows and the odd strip.
    for side in ([1, 3, 1, 0], [1, 0, 0, 0]):
        yield "uniform", [side]+[[1, 0]]*3+[[1, 0, 0], [1, 1, 0], [0]]
    yield "uniform", [[1, 0]]*4+[[1, 1, 0]]*3
    yield "uniform", [[2, 0]]*4+[[2, 0, 0], [2, 2, 0], [2]]
    yield "uniform", [[1, 0]]*4+[[1, 0, 0]]*5
    base = list(six_rows(1, 3, 1)) + [[], [], []]
    yield "seam", base
    yield "seam", base[:6] + [[1, 1, 0], [0]] + base[6:]
    yield "mixed", [[4, 3, 3, 4, 0]] + base[1:]


def regression(code):
    # On these inputs, reflecting the nonzero labels preserves their permutation
    # and breaks the edge weights. Require both facts independently in Lean.
    tests = """def reflected (v : H3Vertex tree.toRootedH3Tree) : Nat :=
  let x := labels.eval v
  if x = 0 then 0 else tree.numEdges + 1 - x

example : coversAll tree.toRootedH3Tree reflected = true := by decide +kernel
example : coversAll tree.toRootedH3Tree (IntervalCover.weight reflected) = false :=
  by decide +kernel
"""
    verify(code.replace("#print axioms verified", tests + "#print axioms verified"))


def main():
    for method, rows in cases():
        n = sum(1 + len(r) + sum(r) for r in rows)
        print(f"Checking {method}, n={n}", flush=True)
        regression(source(rows, method, negative_test=True))
    folder = ROOT.parents[1] / "02_standalone_packages" / "superdock62_grid_euler"
    if folder.is_dir():
        for name in ("example.json", "example_center.json"):
            data = json.loads((folder / name).read_text(encoding="utf-8-sig"))
            print(f"Checking {name}", flush=True)
            regression(source(data["profiles"], edges=data["edges"], negative_test=True))


if __name__ == "__main__":
    main()
