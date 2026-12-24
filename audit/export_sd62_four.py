"""Regenerate the four-row case of the positive one-leaf theorem."""

from export_odd_degree_tails import (
    ROOT, TABLE, TILES, ODD, canonical, combo, footer, header, kinds, leaf, main, rules,
)
from export_sd62_one import LEAF, EVEN, DATA as ONE, segments


CERT = ROOT / "certificates" / "sd62_four.txt"
PAY, DATA = rules(CERT)
NS = ".Four"


def name(i, qs):
    assert not i
    return "f" + "".join(str(x) for q in qs if q != LEAF for x in q)


def start(*modules):
    lines = header(*modules, ns=NS, generator="export_sd62_four")
    lines.extend(("open Flex", ""))
    return lines


def modules():
    if not PAY.items() <= TILES.items():
        raise ValueError("unknown payment")
    lines = header("SDOneSegments", ns=NS, generator="export_sd62_four")
    for piece in sorted(segments(DATA)-segments(ONE)-segments(TABLE)):
        lines.extend(piece.proof())
    yield "SDFourSegments", footer(lines, NS)
    lines = start("SDFourSegments", "SDFourRoutes", "SDOneEntry")
    lines.extend(("open Segments Tiles OddDegree.One", ""))
    covered = {}
    for (i, qs), rule in DATA.items():
        lines.extend(leaf(i, qs, rule, naming=name))
        assert qs[0] == LEAF and len(qs) == 5 and qs[1] != LEAF
        base = qs[1:]
        proof = name(i, qs)
        covered[base] = "r"+proof[1:]
        lines.extend((f"theorem {covered[base]} : Routes 1 {kinds(base)} :=",
                      f"  Routes.retain {proof}", ""))
    yield "SDFourCases", footer(lines, NS)

    lines = start("SDFourCases")

    def route(*args):
        actual = tuple(tuple(map(int, q)) for q in args)
        ordered = tuple(sorted(actual, key=canonical))
        lemma = covered[ordered]
        if actual != ordered:
            return f"({lemma}.perm (ts := {kinds(actual)}) (by decide))"
        return lemma

    lines.append("theorem special : Routes 1 [(0,2,3),(2,0,3),(2,0,3),(0,1,3)] := by")
    lines.append("  apply Routes.perm (qs := [(2,0,3),(2,0,3),(0,2,3),(0,1,3)]) _ (by decide)")
    lines.append("  exact Flex.Four.arch")
    for items in ("203 203 223 013", "203 243 023 013", "203 203 023 213", "203 203 023 053"):
        lines.append("    " + route(*items.split()))
    lines.append("")
    covered[EVEN[:1]+(EVEN[-1],)*2+ODD[:1]] = "special"
    for j in range(2):
        x = "0"+str(2*j+2)+"3"
        h = "2"+str(2*j+2)+"3"
        items = (route(x, h, "203", "103"), route(x, x, "243", "103"),
                 route(x, x, "403", "103"), route(x, x, "203", "303"),
                 route(x, x, "203", "143"))
        covered[(EVEN[j],)*2+(EVEN[-1], ODD[2])] = "(Flex.Four.merge (by decide) "+" ".join(items)+")"
    args = [route("023", "043", q, "103") for q in ("200", "243", "403")]
    covered[EVEN[:2]+(EVEN[-1], ODD[2])] = "(Flex.Four.unequal "+" ".join(args)+")"

    def end(es):
        stub = "triple_"+"".join(str(EVEN.index(q)) for q in es)
        lines.append(f"theorem {stub} : Comb 1 oddAlphabet (fun os => Routes 1 ({kinds(es)} ++ os)) :=")
        lines.append("  "+combo(1, ODD, lambda os: covered[es+os]))
        lines.append("")
        return stub

    tree = combo(3, EVEN, end)
    lines.append("theorem full : Comb 3 One.alphabet (fun es =>")
    lines.append("    Comb 1 oddAlphabet (fun os => Routes 1 (es ++ os))) :=")
    lines.extend(("  "+tree, ""))
    yield "SDFourComplete", footer(lines, NS)


if __name__ == "__main__":
    main(modules)

