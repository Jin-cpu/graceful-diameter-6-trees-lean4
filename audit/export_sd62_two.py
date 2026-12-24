"""Export the bounded three-row reduction using the existing segment library."""

from export_odd_degree_tails import (
    EVEN, ODD, TABLE, TILES, ROOT, Segment, Tail, combo, footer, header, kinds,
    leaf, main, parts, rules,
)


TWO = ROOT / "certificates" / "sd62_two.txt"
PAY, DATA = rules(TWO)
NS = ".Three"
EMPTY = (0, 0, 0)


def name(i, qs):
    assert not i
    return "f" + "".join(str(x) for q in qs if q != EMPTY for x in q)


def start(*modules):
    lines = header(*modules, ns=NS, generator="export_sd62_two")
    lines.extend(("open Flex", ""))
    if "OddDegreeSegments" in modules:
        lines.extend(("open Segments Tiles", ""))
    return lines


def modules():
    if not PAY.items() <= TILES.items():
        raise ValueError("unverified tile")
    available = {s for r in TABLE.values() if isinstance(r, Tail)
                 for s in parts(r) if isinstance(s, Segment)}
    lines = start("OddDegreeSegments", "SD62Routes")
    covered = {}
    for (i, qs), rule in DATA.items():
        used = {s for s in parts(rule) if isinstance(s, Segment)}
        if used - available:
            raise ValueError(used - available)
        lines.extend(leaf(i, qs, rule, naming=name))
        base = tuple(q for q in qs if q != EMPTY)
        method = "lane" if len(qs) == 3 else "retain"
        assert (len(qs), len(base)) in ((3, 3), (5, 3)) and base not in covered
        proof = name(i, qs)
        covered[base] = "r"+proof[1:]
        arg = proof+" 2" if method == "lane" else proof
        lines.extend((f"theorem {covered[base]} : Routes 2 {kinds(base)} :=",
                      f"  Routes.{method} {arg}", ""))
    yield "SDTwoCases", footer(lines, NS)
    lines = start("SDTwoCases")
    base = (EVEN[0], EVEN[-1])
    for a, kind, keys in (
        (ODD[2], "odd", [base+((1, 4, 3),)]),
        (ODD[0], "even", [base+((2, 1, 3),), base+((0, 5, 2),),
                          ((0, 6, 2), EVEN[-1], ODD[0])]),
    ):
        args = " ".join(covered[key] for key in keys)
        covered[base+(a,)] = f"(Flex.Three.{kind}_case {args})"

    def end(es):
        stub = "pair_"+"".join(str(EVEN.index(q)) for q in es)
        lines.append(f"theorem {stub} : Comb 1 oddAlphabet (fun os => Routes 2 ({kinds(es)} ++ os)) :=")
        lines.append("  "+combo(1, ODD, lambda os: covered[es+os]))
        lines.append("")
        return stub

    tree = combo(2, EVEN, end)
    lines.append("theorem full : Comb 2 evenAlphabet (fun es =>")
    lines.append("    Comb 1 oddAlphabet (fun os => Routes 2 (es ++ os))) :=")
    lines.extend(("  "+tree, ""))
    yield "SDTwoComplete", footer(lines, NS)


if __name__ == "__main__":
    main(modules)

