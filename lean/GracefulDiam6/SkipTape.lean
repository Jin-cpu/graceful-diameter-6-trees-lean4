import GracefulDiam6.BatchWalk

/-! Theorem P kernel foundations:
    1. Zero-deposit interval reflection turns (`zero_turn_covers`), justifying Layer-1 excursion
       entry (`r0 = lo + hi - W0`) and zero-charge Stage-2 bounces.
    2. Exact half-span deposit law (`tape_revisit_half_span`) on the alternating Stage-2 tape:
       crossing any number of unvisited zero-skip slots from `tapePos a` through `tapePos u`
       to `tapePos b` (`a % 2 = b % 2`) has exact `BatchWalk.cost = natDist a b / 2 + 2 * extra`.
    3. Universal infinite pure-odd zero-skip bridge family `(m+2) 0 1 0^{2m} 1 0 (m+2)` for all `m`.
    4. Universal `BatchWalk` endpoint-sum & interval-reflection invariants for the 5-even Stage-1
       opening (`even_K_1odd`) and 4-hub even-`M` handover (`even_M_K4`). -/

namespace GracefulDiam6.SkipTape
open IntervalCover BatchWalk

variable {T : RootedH3Tree}

/-- A zero-deposit turn across `l + r = u + v` preserves `Covers` without consuming leaves. -/
theorem zero_turn_covers {f : H3Vertex T → Nat} {u v l r : Nat}
    (hs : l + r = u + v) (inner : Covers f v l r) :
    Covers f u l r := by
  refine shrink hs (fun x xl xr h => ?_) inner
  omega

/-- Alternating Stage-2 tape coordinate starting on the low side (`lo0`) at even indices
    and on the high side (`hi0`) at odd indices. -/
def tapePos (lo0 hi0 idx : Nat) : Nat :=
  if idx % 2 = 0 then lo0 + idx / 2 else hi0 - idx / 2

/-- Alternating Stage-2 tape coordinate starting on the high side (`hi0`) at even indices
    and on the low side (`lo0`) at odd indices. -/
def tapePosHi (lo0 hi0 idx : Nat) : Nat :=
  if idx % 2 = 0 then hi0 - idx / 2 else lo0 + idx / 2

/-- Same-parity slots on `tapePos` lie on the same side of the cut and their label distance
    equals half their index distance. -/
theorem tape_same_parity_dist (lo0 hi0 a b : Nat)
    (hpar : a % 2 = b % 2) (ha : a / 2 ≤ hi0) (hb : b / 2 ≤ hi0) :
    natDist (tapePos lo0 hi0 a) (tapePos lo0 hi0 b) = natDist a b / 2 := by
  unfold tapePos natDist
  by_cases he : a % 2 = 0
  · have hbe : b % 2 = 0 := by omega
    simp only [he, hbe, ite_true]
    split <;> split <;> omega
  · have hbo : b % 2 ≠ 0 := by omega
    simp only [he, hbo, ite_false]
    split <;> split <;> omega

/-- Dual half-span distance identity for `tapePosHi`. -/
theorem tapeHi_same_parity_dist (lo0 hi0 a b : Nat)
    (hpar : a % 2 = b % 2) (ha : a / 2 ≤ hi0) (hb : b / 2 ≤ hi0) :
    natDist (tapePosHi lo0 hi0 a) (tapePosHi lo0 hi0 b) = natDist a b / 2 := by
  unfold tapePosHi natDist
  by_cases he : a % 2 = 0
  · have hbe : b % 2 = 0 := by omega
    simp only [he, hbe, ite_true]
    split <;> split <;> omega
  · have hbo : b % 2 ≠ 0 := by omega
    simp only [he, hbo, ite_false]
    split <;> split <;> omega

/-- Exact Stage-2 `BatchWalk` deposit across arbitrary skipped zero-slots:
    entering `tapePos lo0 hi0 u` from predecessor `tapePos lo0 hi0 a` and jumping to
    `tapePos lo0 hi0 b` (`a % 2 = b % 2`) costs `natDist a b / 2 + 2 * extra`. -/
theorem tape_revisit_half_span (lo0 hi0 a b extra : Nat) (s : State)
    (henter : s.lo + s.hi = s.holder + tapePos lo0 hi0 a)
    (hpar : a % 2 = b % 2) (ha : a / 2 ≤ hi0) (hb : b / 2 ≤ hi0) :
    cost s ⟨tapePos lo0 hi0 b, extra⟩ = natDist a b / 2 + 2 * extra := by
  rw [revisit s ⟨tapePos lo0 hi0 b, extra⟩ (tapePos lo0 hi0 a) henter]
  simp only [tape_same_parity_dist lo0 hi0 a b hpar ha hb]

/-! ### Infinite Pure-Odd Zero-Skip Bridge Family `(m+2) 0 1 0^{2m} 1 0 (m+2)`

    We index slots with `+1` shift so virtual left boundary `-1` is `0`,
    active slots `0 .. 2m+5` are `1 .. 2m+6`, and virtual right boundary `2m+6` is `2m+7`. -/

def pureOddBridgeShifted (m : Nat) : List Nat :=
  [1, 2 * m + 4, 1, 2 * m + 4, 3, 2 * m + 6]

def extPureOdd (m : Nat) : List Nat :=
  0 :: (pureOddBridgeShifted m ++ [2 * m + 7])

def BipartiteAlt : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a % 2 ≠ b % 2 ∧ BipartiteAlt (b :: rest)

def halfSpanCharge (u : Nat) : List Nat → Nat
  | a :: x :: b :: rest =>
      (if x = u then natDist a b / 2 else 0) + halfSpanCharge u (x :: b :: rest)
  | _ => 0

theorem pureOddBridge_bipartite (m : Nat) :
    BipartiteAlt (extPureOdd m) := by
  simp only [extPureOdd, pureOddBridgeShifted, List.cons_append, List.nil_append, BipartiteAlt]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

theorem pureOddBridge_endpoints (m : Nat) :
    halfSpanCharge 1 (extPureOdd m) = m + 2 ∧
    halfSpanCharge 3 (extPureOdd m) = 1 ∧
    halfSpanCharge (2 * m + 4) (extPureOdd m) = 1 ∧
    halfSpanCharge (2 * m + 6) (extPureOdd m) = m + 2 := by
  have h24 : 2 * m + 4 ≠ 1 := by omega
  have h26 : 2 * m + 6 ≠ 1 := by omega
  have h24_3 : 2 * m + 4 ≠ 3 := by omega
  have h26_3 : 2 * m + 6 ≠ 3 := by omega
  have h1_24 : 1 ≠ 2 * m + 4 := by omega
  have h3_24 : 3 ≠ 2 * m + 4 := by omega
  have h26_24 : 2 * m + 6 ≠ 2 * m + 4 := by omega
  have h1_26 : 1 ≠ 2 * m + 6 := by omega
  have h24_26 : 2 * m + 4 ≠ 2 * m + 6 := by omega
  have h3_26 : 3 ≠ 2 * m + 6 := by omega
  simp only [extPureOdd, pureOddBridgeShifted, List.cons_append, List.nil_append,
             halfSpanCharge, h24, h26, h24_3, h26_3, h1_24, h3_24, h26_24,
             h1_26, h24_26, h3_26, ite_true, ite_false, natDist]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat (first | split | omega)
  · repeat (first | split | omega)
  · repeat (first | split | omega)
  · repeat (first | split | omega)

theorem pureOddBridge_skipped_zeros (m : Nat) :
    (2 ∉ pureOddBridgeShifted m ∧ halfSpanCharge 2 (extPureOdd m) = 0) ∧
    ((2 * m + 5) ∉ pureOddBridgeShifted m ∧ halfSpanCharge (2 * m + 5) (extPureOdd m) = 0) ∧
    (∀ j, j < 2 * m →
      (4 + j) ∉ pureOddBridgeShifted m ∧ halfSpanCharge (4 + j) (extPureOdd m) = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [pureOddBridgeShifted]
  · have a1 : 1 ≠ 2 := by omega
    have a2 : 2 * m + 4 ≠ 2 := by omega
    have a3 : 3 ≠ 2 := by omega
    have a4 : 2 * m + 6 ≠ 2 := by omega
    simp [extPureOdd, pureOddBridgeShifted, halfSpanCharge, a1, a2, a3, a4]
  · simp [pureOddBridgeShifted]
  · simp [extPureOdd, pureOddBridgeShifted, halfSpanCharge]
  · intro j hj
    have c1 : 1 ≠ 4 + j := by omega
    have c2 : 2 * m + 4 ≠ 4 + j := by omega
    have c3 : 3 ≠ 4 + j := by omega
    have c4 : 2 * m + 6 ≠ 4 + j := by omega
    refine ⟨?_, ?_⟩
    · simp [pureOddBridgeShifted]; omega
    · simp [extPureOdd, pureOddBridgeShifted, halfSpanCharge, c1, c2, c3, c4]

/-! ### Universal Stage-1 `BatchWalk` Openings (`even_K_1odd` and `even_M_K4`) -/

def runMoves : State → List Move → State
  | s, [] => s
  | s, p :: ps => runMoves (advance s p) ps

def fiveEvenMoves (top e0 e1 e2 e3 e4 : Nat) : List Move :=
  [ ⟨1, 0⟩,
    ⟨top, 0⟩,
    ⟨1, e0 + 1⟩,
    ⟨top - 1, e1⟩,
    ⟨2, e2⟩,
    ⟨top - 2, 0⟩,
    ⟨2, e3 + 1⟩,
    ⟨top - 3, e4⟩ ]

/-- Universal 5-Even Stage-1 Opening (`even_K_1odd`):
    From `holder = top - 1` with `lo + hi = top - 1`, the 8-move header lands at
    `holder = top - 3` with `lo + hi = top - 1` and shrinks the interval by the exact sum
    `(2*e0 + 2) + (2*e1 + 2) + (2*e2 + 2) + (2*e3 + 2) + (2*e4 + 2)` of the five even quotas. -/
theorem five_even_opening_state (top lo hi e0 e1 e2 e3 e4 : Nat)
    (htop : 10 ≤ top)
    (hsum : lo + hi = top - 1)
    (hcap : lo + ((2 * e0 + 2) + (2 * e1 + 2) + (2 * e2 + 2) + (2 * e3 + 2) + (2 * e4 + 2)) ≤ hi + 1) :
    let s' := runMoves ⟨top - 1, lo, hi⟩ (fiveEvenMoves top e0 e1 e2 e3 e4)
    s'.holder = top - 3 ∧
    s'.lo + s'.hi = top - 1 ∧
    s'.hi + 1 - s'.lo + ((2 * e0 + 2) + (2 * e1 + 2) + (2 * e2 + 2) + (2 * e3 + 2) + (2 * e4 + 2)) =
      hi + 1 - lo := by
  have h1 : advance ⟨top - 1, lo, hi⟩ ⟨1, 0⟩ = ⟨1, lo + 1, hi⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h2 : advance ⟨1, lo + 1, hi⟩ ⟨top, 0⟩ = ⟨top, lo + 2, hi⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h3 : advance ⟨top, lo + 2, hi⟩ ⟨1, e0 + 1⟩ = ⟨1, lo + 3 + e0, hi - (e0 + 1)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h4 : advance ⟨1, lo + 3 + e0, hi - (e0 + 1)⟩ ⟨top - 1, e1⟩ =
      ⟨top - 1, lo + 3 + e0 + e1, hi - (e0 + e1 + 2)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h5 : advance ⟨top - 1, lo + 3 + e0 + e1, hi - (e0 + e1 + 2)⟩ ⟨2, e2⟩ =
      ⟨2, lo + 4 + e0 + e1 + e2, hi - (e0 + e1 + e2 + 2)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h6 : advance ⟨2, lo + 4 + e0 + e1 + e2, hi - (e0 + e1 + e2 + 2)⟩ ⟨top - 2, 0⟩ =
      ⟨top - 2, lo + 4 + e0 + e1 + e2, hi - (e0 + e1 + e2 + 3)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h7 : advance ⟨top - 2, lo + 4 + e0 + e1 + e2, hi - (e0 + e1 + e2 + 3)⟩ ⟨2, e3 + 1⟩ =
      ⟨2, lo + 5 + e0 + e1 + e2 + e3, hi - (e0 + e1 + e2 + e3 + 4)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h8 : advance ⟨2, lo + 5 + e0 + e1 + e2 + e3, hi - (e0 + e1 + e2 + e3 + 4)⟩ ⟨top - 3, e4⟩ =
      ⟨top - 3, lo + 5 + e0 + e1 + e2 + e3 + e4, hi - (e0 + e1 + e2 + e3 + e4 + 5)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  dsimp only
  rw [fiveEvenMoves]
  dsimp only [runMoves]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨rfl, ?_, ?_⟩ <;> (dsimp only; omega)

def evenMK4Moves (top o1 o2 e1 e2 : Nat) : List Move :=
  [ ⟨1, 0⟩,
    ⟨top, 0⟩,
    ⟨1, e1 + 1⟩,
    ⟨top - 1, 0⟩,
    ⟨1, o1 + 1⟩,
    ⟨top - 2, o2⟩,
    ⟨3, e2⟩ ]

/-- Universal `K = 4` Even-`M` Handover (`even_M_K4`):
    From `holder = top - 1` with `lo + hi = top - 1`, the 7-move header consumes two odd quotas
    `2*o1 + 3, 2*o2 + 3` and two even quotas `2*e1 + 2, 2*e2 + 2`, landing at `W0 = 3` (`wL0 + 1`)
    with `lo + hi = top + 1`. -/
theorem even_M_K4_handover_state (top lo hi o1 o2 e1 e2 : Nat)
    (htop : 8 ≤ top)
    (hsum : lo + hi = top - 1)
    (hcap : lo + ((2 * o1 + 3) + (2 * o2 + 3) + (2 * e1 + 2) + (2 * e2 + 2)) ≤ hi + 1) :
    let s' := runMoves ⟨top - 1, lo, hi⟩ (evenMK4Moves top o1 o2 e1 e2)
    s'.holder = 3 ∧
    s'.lo + s'.hi = top + 1 ∧
    s'.hi + 1 - s'.lo + ((2 * o1 + 3) + (2 * o2 + 3) + (2 * e1 + 2) + (2 * e2 + 2)) =
      hi + 1 - lo := by
  have h1 : advance ⟨top - 1, lo, hi⟩ ⟨1, 0⟩ = ⟨1, lo + 1, hi⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h2 : advance ⟨1, lo + 1, hi⟩ ⟨top, 0⟩ = ⟨top, lo + 2, hi⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h3 : advance ⟨top, lo + 2, hi⟩ ⟨1, e1 + 1⟩ = ⟨1, lo + 3 + e1, hi - (e1 + 1)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h4 : advance ⟨1, lo + 3 + e1, hi - (e1 + 1)⟩ ⟨top - 1, 0⟩ =
      ⟨top - 1, lo + 3 + e1, hi - (e1 + 2)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h5 : advance ⟨top - 1, lo + 3 + e1, hi - (e1 + 2)⟩ ⟨1, o1 + 1⟩ =
      ⟨1, lo + 4 + e1 + o1, hi - (e1 + o1 + 3)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h6 : advance ⟨1, lo + 4 + e1 + o1, hi - (e1 + o1 + 3)⟩ ⟨top - 2, o2⟩ =
      ⟨top - 2, lo + 4 + e1 + o1 + o2, hi - (e1 + o1 + o2 + 4)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  have h7 : advance ⟨top - 2, lo + 4 + e1 + o1 + o2, hi - (e1 + o1 + o2 + 4)⟩ ⟨3, e2⟩ =
      ⟨3, lo + 6 + e1 + o1 + o2 + e2, hi - (e1 + o1 + o2 + e2 + 4)⟩ := by
    simp [advance, takeLow, takeHigh]; omega
  dsimp only
  rw [evenMK4Moves]
  dsimp only [runMoves]
  rw [h1, h2, h3, h4, h5, h6, h7]
  refine ⟨rfl, ?_, ?_⟩ <;> (dsimp only; omega)

end GracefulDiam6.SkipTape
