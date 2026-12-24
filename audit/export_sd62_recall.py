"""Generate all terminal and routing proofs for three leaves, ≥4 deep rows."""
from export_odd_degree_tails import (
    ROOT, TABLE, TILES, ODD, canonical, combo, footer, header, kinds, leaf, main, rules, yn,
)
from export_sd62_one import LEAF, EVEN, DATA as ONE, segments
from export_sd62_four import DATA as FOUR


CERT = ROOT / "certificates" / "sd62_recall.txt"
PAY, DATA = rules(CERT)
NS = ".Recall"


def start(*modules):
    return header(*modules, ns=NS, generator="export_sd62_recall")


def name(i, qs):
    return "r"+str(i)+"_"+"".join(str(x) for q in qs if q != LEAF for x in q)


def node(qs):
    return "n"+"".join(str(x) for q in qs for x in q)


def order(qs):
    return tuple(sorted(qs, key=canonical))


def entry(lines, done, qs, action):
    def arg(i, seq):
        base = order(seq)
        proof = name(i, base)
        if seq == base:
            return proof
        return f"({proof}.perm (cs := {kinds(seq)}) (by decide))"

    tag = node(qs)
    lines.append(f"theorem {tag} : Finish {kinds(qs)} := by")
    if action == "direct":
        lines.append(f"  exact Finish.direct {arg(0, qs)} {arg(1, qs)}")
    elif action == "recall":
        lines.append(f"  exact Finish.recall {arg(0, qs)}")
        for a, b in ((0, 0), (1, 1), (2, 3)):
            lines.append("    "+arg(0, qs+(ODD[a], ODD[b])))
    elif action == "eo":
        lines.append(f"  exact Finish.eo {qs[0][1]} (by decide)")
    elif action == "oe":
        lines.append("  exact Finish.oe")
    elif action in ("triple", "wide"):
        full = qs+((0, 1, 0),)*2
        args = [arg(0, full), arg(1, full)]
        if action == "wide":
            args.insert(0, arg(0, qs))
        lines.append(f"  exact Finish.{action} "+" ".join(args))
    else:
        j = int(action[-1]) if action.startswith("split") else 0
        remaining = qs[:j]+qs[j+1:]
        o, e, flag = qs[j]
        assert flag == 3
        if action == "dry":
            assert (o, e) == (2, 0)
            kids = [(2, 0, 1), (2, 4, 3)]
        elif action == "pure":
            assert o == 0
            kids = [(0, e, 2), (2, e, 3)]
        else:
            assert action == "split"+str(j)
            action = "split"
            kids = [(o, e, 0), (o+2, e, 3), (o, e+4, 2)]
        actual = (qs[j],)+remaining
        if actual != qs:
            lines.append(f"  apply Finish.perm (qs := {kinds(actual)}) _ (by decide)")
        lines.append(f"  apply Finish.{action}")
        for item in kids:
            child = order((item,)+remaining)
            assert child in done, child
            lines.append(f"  · exact {node(child)}.perm (by decide)")
    lines.append("")
    assert qs not in done
    done.add(qs)


def modules():
    assert PAY.items() <= TILES.items()
    lines = start("SDFourSegments")
    for piece in sorted(segments(DATA)-segments(ONE)-segments(TABLE)-segments(FOUR)):
        lines.extend(piece.proof())
    yield "SDRecallSegments", footer(lines, NS)
    batches = []
    leaves = list(DATA.items())
    assert len({name(i, qs) for i, qs in DATA}) == len(leaves)
    for start_at in range(0, len(leaves), 125):
        lines = start("SDRecallSegments", "SD62Recall")
        lines.extend(("open Segments Tiles OddDegree.One OddDegree.Four", ""))
        for (i, qs), rule in leaves[start_at:start_at+125]:
            lines.extend(leaf(i, qs, rule, naming=lambda b, r: "h"+name(b, r)))
            n = qs.count(LEAF)
            assert n in (1, 3) and len(qs)-n in (4, 6)
            proof = name(i, qs)
            lines.extend((f"theorem {proof} : Run {yn(i)} {kinds(qs[n:])} :=",
                          f"  ⟨{n},by decide,h{proof}⟩", ""))
        batches.append(f"SDRecallCases{len(batches)}")
        yield batches[-1], footer(lines, NS)
    lines = start(*batches, "SDRecallSpecial")
    done = set()
    for line in CERT.with_suffix(".plan").read_text(encoding="ascii").splitlines():
        data, action = line.split()
        qs = tuple(tuple(map(int, data[j:j+3])) for j in range(0, len(data), 3))
        assert len(qs) == 4 and order(qs) == qs
        entry(lines, done, qs, action)
    yield "SDRecallNodes", footer(lines, NS)
    lines = start("SDRecallNodes")

    def end(es):
        stub = "single_"+str(EVEN.index(es[0]))
        lines.append(f"theorem {stub} : Comb 3 oddAlphabet (fun os => Finish ({kinds(es)} ++ os)) :=")
        lines.append("  "+combo(3, ODD, lambda os: node(es+os)))
        lines.append("")
        return stub

    tree = combo(1, EVEN, end)
    lines.extend(("theorem complete : Recall.Complete :=", "  "+tree, ""))
    yield "SDRecallComplete", footer(lines, NS)


if __name__ == "__main__":
    main(modules)
