"""Regenerate the one-leaf terminal proof from certificates/sd62_one.txt."""

from string import ascii_lowercase
from export_odd_degree_tails import (
    ODD, TABLE, TILES, Segment, Tail, append_splits, combo, footer,
    header, kinds, leaf, main, parts, rules, yn,
)
from proofs.superdock62_one import CERTIFICATE


PAY, DATA = rules(CERTIFICATE)
EVEN = ((0, 2, 3), (0, 4, 3), (1, 1, 3), (1, 3, 3), (2, 0, 3))
LEAF = (0, 0, 0)
LETTERS = dict(zip(sorted({q for _, qs in DATA for q in qs}), ascii_lowercase))
NS = ".One"


def start(*modules):
    return header(*modules, ns=NS, generator="export_sd62_one")


def naming(i, qs):
    return f"c{i}_" + "".join(LETTERS[q] for q in qs)


def segments(table):
    return {s for rule in table.values() if isinstance(rule, Tail)
            for s in parts(rule) if isinstance(s, Segment)}


def three(i):
    lines = start("SDOneNodes", "SDOneEntry")

    def end(es):
        def inner(os):
            if i and es == (EVEN[-1],)*3 and os == (ODD[2],)*3:
                raised_e = naming(i, (LEAF,)+es[:2]+((2, 4, 3),)+os)
                raised_o = naming(i, (LEAF,)+es+os[:2]+((1, 4, 3),))
                return f"(Entry.wet rfl rfl rfl {raised_e} {raised_o})"
            return f"(Entry.ordinary {naming(i, (LEAF,)+es+os)})"
        stub = f"group_{i}_"+"".join(str(EVEN.index(q)) for q in es)
        lines.append(f"theorem {stub} : Comb 3 oddAlphabet (Entry {yn(i)} {kinds(es)}) :=")
        lines.append("  "+combo(3, ODD, inner))
        lines.append("")
        return stub

    tree = combo(3, EVEN, end)
    lines.extend((f"theorem all_{i} : Full {yn(i)} :=", "  "+tree, ""))
    return footer(lines, NS)


def modules():
    # Import only the existing, already verified payment tiles.
    if not PAY.items() <= TILES.items():
        raise ValueError("payment data differ from OddDegreeTiles")
    if len({naming(i, qs) for i, qs in DATA}) != len(DATA):
        raise ValueError("case name collision")
    lines = start("OddDegreeSegments")
    for part in sorted(segments(DATA) - segments(TABLE)):
        lines.extend(part.proof())
    yield "SDOneSegments", footer(lines, NS)

    leaves = [(i, qs, rule) for (i, qs), rule in DATA.items() if isinstance(rule, Tail)]
    batches = []
    for j in range(0, len(leaves), 150):
        lines = start("SDOneSegments", "OddDegreeOutline")
        lines.extend(("open Segments Tiles", ""))
        for i, qs, rule in leaves[j:j+150]:
            lines.extend(leaf(i, qs, rule, naming=naming))
        batches.append(f"SDOneCases{len(batches):02}")
        yield batches[-1], footer(lines, NS)

    lines = start("OddDegreeSplit", *batches)
    append_splits(lines, DATA, naming)
    yield "SDOneNodes", footer(lines, NS)
    for i in range(2):
        yield f"SDOneComplete{i}", three(i)


if __name__ == "__main__":
    main(modules)

