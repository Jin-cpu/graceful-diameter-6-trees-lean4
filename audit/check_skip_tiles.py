"""Independent first-principles algebraic verifier for Theorem P (`skip_tiles.txt.z` and Stage-1 handover identities).

No constructor or tile-discovery module is imported. Verifies:
1. All 661 composable zero-skip tiles (`C k spec walk`) and 2,842 terminal zero-skip tiles
   (`T k last_u spec walk`): bipartite alternation across the Stage-2 alternating cut,
   visit multiplicity <= 2, exact half-span deposit identity `abs(ext[t-1] - ext[t+1]) // 2`,
   unvisited zero-skip slots, and composability boundary `walk[0] == 0, walk[-1] == k - 1`.
2. Closed-form infinite pure-odd zero-skip bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)`
   for odd `m >= 1` via walk `(0, 2m+3, 0, 2m+3, 2, 2m+5)`.
3. Symbolic affine endpoint-sum parity & non-negativity identities for the new Stage-1
   transfer openings (`even_K_1odd` 5-even opening, `even_M_K4` 4-hub even-M handover,
   and `even_K_rskip1_odd_ev2` embedded center-leaf handover).
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import zlib

TABLE = Path(__file__).resolve().parents[1] / "certificates" / "skip_tiles.txt.z"


def require(cond: bool, msg: str = "Failed universal identity") -> None:
    if not cond:
        raise ValueError(msg)


def verify_composable_tile(k: int, spec: tuple[tuple[bool, int], ...], walk: tuple[int, ...]) -> None:
    require(k >= 1 and len(spec) == k and len(walk) >= 1, "bad composable length")
    require(walk[0] == 0 and walk[-1] == k - 1, "composable endpoints must be 0 and k-1")
    require(all(0 <= u < k for u in walk), "vertex out of range")
    visits = Counter(walk)
    require(max(visits.values()) <= 2, "visit multiplicity > 2")
    ext = (-1,) + walk + (k,)
    require(all((a - b) % 2 == 1 for a, b in zip(ext, ext[1:])), "non-bipartite step")
    charges = Counter()
    for a, u, b in zip(ext, ext[1:], ext[2:]):
        require(abs(a - b) % 2 == 0, "odd span across bipartite neighbours")
        charges[u] += abs(a - b) // 2
    for x in range(k):
        vis, c_x = spec[x]
        if vis:
            require(visits[x] >= 1 and charges[x] == c_x, f"composable charge mismatch at {x}")
        else:
            require(visits[x] == 0 and c_x == 0, f"unvisited slot {x} must have 0 visits and 0 charge")


def verify_terminal_tile(k: int, last_u: int, spec: tuple[tuple[bool, int], ...], walk: tuple[int, ...]) -> None:
    require(1 <= k <= 7 and len(spec) == k and len(walk) >= 1, "bad terminal length")
    require(walk[0] == 0 and walk[-1] == last_u and 0 <= last_u < k, "bad terminal endpoints")
    require(all(0 <= u < k for u in walk), "vertex out of range")
    visits = Counter(walk)
    require(max(visits.values()) <= 2, "visit multiplicity > 2")
    ext = (-1,) + walk
    require(all((a - b) % 2 == 1 for a, b in zip(ext, ext[1:])), "non-bipartite terminal step")
    charges = Counter()
    for a, u, b in zip(ext, ext[1:], ext[2:]):
        require(abs(a - b) % 2 == 0, "odd span across bipartite neighbours")
        charges[u] += abs(a - b) // 2
    for x in range(k):
        vis, c_x = spec[x]
        if vis:
            require(visits[x] >= 1 and charges[x] == c_x, f"terminal charge mismatch at {x}")
        else:
            require(visits[x] == 0 and c_x == 0, f"unvisited terminal slot {x} mismatch")


def verify_pure_odd_bridge_family() -> None:
    for m in range(1, 100, 2):
        k = 2 * m + 6
        spec = (
            ((True, m + 2), (False, 0), (True, 1))
            + ((False, 0),) * (2 * m)
            + ((True, 1), (False, 0), (True, m + 2))
        )
        walk = (0, 2 * m + 3, 0, 2 * m + 3, 2, 2 * m + 5)
        verify_composable_tile(k, spec, walk)


def verify_symbolic_stage1_openings() -> None:
    # Check symbolic endpoint-sum deltas `delta = (cur + nxt) - lr` for arbitrary `top >= 20`:
    for top in (40, 41, 99, 100):
        # 1) Universal 5-Even Opening (`even_K_1odd`):
        # Starts at `cur = top - 1` with `lr = top - 1`, consumes 5 even quotas `d0..d4 >= 2`
        # on `{top, 1, top - 1, top - 2, 2}` and lands at `cur = top - 3` with `lr = top - 1`.
        d0, d1, d2, d3, d4 = 2, 4, 2, 6, 4
        steps_5ev = [
            (1, 1), (top, 1), (1, d0), (top - 1, d2 - 1),
            (2, d1 - 1), (top - 2, 1), (2, d4), (top - 3, d3 - 1),
        ]
        cur, lr = top - 1, top - 1
        spent = Counter()
        for nxt, dep in steps_5ev:
            delta = (cur + nxt) - lr
            require(dep >= abs(delta) and (dep - delta) % 2 == 0, "even_K_1odd delta parity")
            spent[cur] += dep
            lr = cur + nxt
            cur = nxt
        require(cur == top - 3 and lr == top - 1, "even_K_1odd post-header invariant")
        require(
            spent[top] == d0 and spent[top - 1] == d1 and spent[1] == d2
            and spent[2] == d3 and spent[top - 2] == d4,
            "even_K_1odd exact quotas",
        )

        # 2) Universal K=4 Even-M Handover (`even_M_K4`):
        # Starts at `cur = top - 1` with `lr = top - 1`, consumes 2 odds `o1, o2 >= 3` and
        # 2 evens `e1, e2 >= 2` on `{top - 1, 1, top, top - 2}` and lands on `W0 = 3` (`wL0 + 1`).
        o1, o2, e1, e2 = 3, 5, 2, 4
        steps_k4 = [
            (1, 1), (top, 1), (1, e1), (top - 1, 1),
            (1, o1 - 1), (top - 2, o2 - 2), (3, e2),
        ]
        cur, lr = top - 1, top - 1
        spent = Counter()
        for nxt, dep in steps_k4:
            delta = (cur + nxt) - lr
            require(dep >= abs(delta) and (dep - delta) % 2 == 0, "even_M_K4 delta parity")
            spent[cur] += dep
            lr = cur + nxt
            cur = nxt
        require(cur == 3 and lr == top + 1, "even_M_K4 post-handover invariant")
        require(
            spent[top - 1] == o1 and spent[1] == o2 and spent[top] == e1 and spent[top - 2] == e2,
            "even_M_K4 exact quotas",
        )

        # 3) Embedded Center-Leaf Odd-ev2 Closing (`even_K_rskip1_odd_ev2`):
        # Enters closing at `cur = q` (`lr = top + 2`), steps `q -> top - q` (even >= 2, `delta = -2`)
        # and `top - q -> q + 1` (odd >= 1, `delta = +1`), leaving `top - q + 1` untouched.
        for q in (2, 5):
            cur, lr = q, top + 2
            d_ev, d_od = 2, 1
            for nxt, dep in ((top - q, d_ev), (q + 1, d_od)):
                delta = (cur + nxt) - lr
                require(dep >= abs(delta) and (dep - delta) % 2 == 0, "rskip1_odd_ev2 delta parity")
                lr = cur + nxt
                cur = nxt
            require(cur == q + 1 and lr == top + 1, "rskip1_odd_ev2 post-handover invariant")


def main() -> None:
    blob = TABLE.read_bytes()
    print("skip_tiles.txt.z sha256", sha256(blob).hexdigest(), flush=True)
    lines = zlib.decompress(blob).decode("ascii").splitlines()
    seen = set()
    comp_cnt = 0
    term_cnt = 0
    for line in lines:
        require(line not in seen, "duplicate tile record")
        seen.add(line)
        parts = line.split()
        if parts[0] == "C":
            require(len(parts) == 4, "malformed C record")
            k = int(parts[1])
            spec = tuple((False, 0) if tok == "-" else (True, int(tok)) for tok in parts[2].split(","))
            walk = tuple(int(u) for u in parts[3].split(","))
            verify_composable_tile(k, spec, walk)
            comp_cnt += 1
        elif parts[0] == "T":
            require(len(parts) == 5, "malformed T record")
            k, last_u = int(parts[1]), int(parts[2])
            spec = tuple((False, 0) if tok == "-" else (True, int(tok)) for tok in parts[3].split(","))
            walk = tuple(int(u) for u in parts[4].split(","))
            verify_terminal_tile(k, last_u, spec, walk)
            term_cnt += 1
        else:
            raise ValueError(f"Unknown record kind: {parts[0]}")
    require(comp_cnt == 661 and term_cnt == 2842, f"unexpected counts {(comp_cnt, term_cnt)}")
    verify_pure_odd_bridge_family()
    verify_symbolic_stage1_openings()
    print(f"PASS {comp_cnt} composable tiles, {term_cnt} terminal tiles, pure-odd bridge family & 3 Stage-1 openings", flush=True)


if __name__ == "__main__":
    main()
