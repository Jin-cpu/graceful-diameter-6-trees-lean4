"""Lean regeneration for two deep positive branches with three direct leaves."""

from export_odd_degree_tails import ROOT, TABLE, TILES, ODD, combo, footer, header, kinds, leaf, main, rules
from export_sd62_one import LEAF, EVEN, DATA as ONE, segments


CERT = ROOT / "certificates" / "sd62_duo.txt"
PAY, DATA = rules(CERT)
NS = ".Duo"


def name(i, qs):
    assert not i
    return "f" + "".join(str(x) for q in qs if q != LEAF for x in q)


def start(*modules):
    lines = header(*modules, ns=NS, generator="export_sd62_duo")
    lines.extend(("open Flex", ""))
    return lines


def modules():
    if not PAY.items() <= TILES.items():
        raise ValueError("unknown payment")
    lines = start("SDOneSegments", "SDDuoRoutes", "SDOneEntry")
    lines.extend(("open Segments Tiles OddDegree.One", ""))
    for piece in sorted(segments(DATA)-segments(ONE)-segments(TABLE)):
        lines.extend(piece.proof())
    covered = {}
    for (i, qs), rule in DATA.items():
        lines.extend(leaf(i, qs, rule, naming=name))
        empty = qs.count(LEAF)
        assert empty in (1, 3) and len(qs) == empty + 2
        base = qs[empty:]
        proof = name(i, qs)
        covered[base] = "r"+proof[1:]
        method = f"(Routes.retain (r := {empty}) (qs := {kinds(base)}) {proof})"
        lines.extend((f"theorem {covered[base]} : Routes 3 {kinds(base)} :=",
                      "  "+method+".more"*(3-empty), ""))
    yield "SDDuoCases", footer(lines, NS)

    lines = start("SDDuoCases")
    for x, y in ((EVEN[0], ODD[0]), (EVEN[2], ODD[3])):
        o, e, _ = x
        args = [covered[t, y] for t in ((o, e, 0), (o+2, e, 3), (o, e+4, 3))]
        covered[x, y] = "(Flex.Duo.split "+" ".join(args)+")"
    for x in EVEN[:2]:
        y = ODD[2]
        args = covered[(2, x[1], 3), y], covered[x, (1, 4, 3)]
        covered[x, y] = "(Flex.Duo.fromEO (by decide) "+" ".join(args)+")"
    for y in ODD[:2]:
        x = EVEN[-1]
        args = covered[(2, 4, 3), y], covered[x, (2, y[1], 3)]
        covered[x, y] = "(Flex.Duo.fromOE (by decide) "+" ".join(args)+")"

    def end(es):
        stub = "single_"+str(EVEN.index(es[0]))
        lines.append(f"theorem {stub} : Comb 1 oddAlphabet (fun os => Routes 3 ({kinds(es)} ++ os)) :=")
        lines.append("  "+combo(1, ODD, lambda os: covered[es+os]))
        lines.append("")
        return stub

    tree = combo(1, EVEN, end)
    lines.append("theorem full : Comb 1 One.alphabet (fun es =>")
    lines.append("    Comb 1 oddAlphabet (fun os => Routes 3 (es ++ os))) :=")
    lines.extend(("  "+tree, ""))
    yield "SDDuoComplete", footer(lines, NS)


if __name__ == "__main__":
    main(modules)

