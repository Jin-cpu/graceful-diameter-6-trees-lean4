"""Direct, deterministic tests of the two all-odd constructions."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proofs import kcut_closure as kc
from proofs import shift_reflect as sr
from verify_graceful import verify_graceful_labeling


def check(arms: list[int], r: int, remap: bool = False) -> int:
    if r == 0:
        A, B = sr._last_arm_slots(arms)
        order = sorted(arms, reverse=True)
        order[-1] -= 1
        assert list(map(len, A)) == order[1::2]
        assert list(map(len, B)) == order[::2]
    else:
        A, B = sr._one_gap_slots(arms)
        assert list(map(len, A + B[1:])) == arms and B[0] == []
    assert sr.verify_sr_partition(A, B)
    es = sr.all_odd_d4t2_edges(arms, r)
    n = 2 * sum(arms) + len(arms) + r
    assert len(es) == n
    assert {v for edge in es for v in edge} == set(range(n + 1))
    assert {abs(u - v) for u, v in es} == set(range(1, n + 1))
    branches = tuple((1,) * x for x in arms)
    target = kc.canon_key(r, branches)
    assert kc.adj_to_canon_d6_center(n, es) == (target, int(r == 0))
    if remap:
        raw = kc.build_canonical_edges(r, branches)
        ids = [(f"node{-y}", f"node{-x}") for x, y in reversed(raw)]
        plan = sr.select(branches, r)
        assert plan and plan[0] == ("sr_one_gap" if r else "sr_last_arm")
        labels = sr.construct_graceful_labeling(ids)
        result = verify_graceful_labeling(ids, labels, expected_diameter=6)
        assert result.valid, result.errors
    return n


def main() -> None:
    count = largest = mapped = 0
    for d in (2, 6, 10, 14):
        for i, quotas in enumerate(combinations_with_replacement(range(1, 10, 2), d)):
            # Deliberately interleave small and large entries, including ties.
            arms = list(quotas[::2] + quotas[1::2][::-1])
            for r in (0, 1):
                largest = max(largest, check(arms, r, i % 101 == 0))
                count += 1
                mapped += int(i % 101 == 0)
    print(f"Multisets (both r): {count}, including {mapped} string-ID remaps")
    for t in range(101):
        for r in (0, 1):
            largest = max(largest, check([1] * (4 * t + 2), r))
            count += 1
    for arms in ([3] * 1002, [10001, 1, 1, 1, 1, 1], list(range(1, 204, 2))):
        for r in (0, 1, 7):
            largest = max(largest, check(arms, r))
            count += 1
    print(f"Verified {count} calls, max {largest} edges")


if __name__ == "__main__":
    main()
