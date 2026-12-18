import GracefulDiam6.Basic

/-!
# Kernel-Verified Finite Automaton Certificates (`TwoCursorCerts`)

Balanced `O(log N)` decision-tree certificate store and pure `Nat`/`Int` kernel
verifiers (`by decide`, zero `native_decide`) for the 14-state (`S_0`) + entry
state `(-1, 1)` Two-Cursor Automaton at `q_min = 3` (`T1`/`T1b`/`T3`) and
`q_min = 2` (`T2`/`T4`/`T5`).
-/

namespace GracefulDiam6
namespace TwoCursor

/-- Four boundary-preserving moves of a two-cursor contiguous-`(U, M)` walk. -/
inductive CMove where
  | U | D | R | L
deriving DecidableEq, Repr

/-- `L ↔ R` mirror reflection on `CMove`. -/
def CMove.sym : CMove → CMove
  | .U => .R
  | .D => .L
  | .R => .U
  | .L => .D

/-- Frontier state `(cL, cR, cu, cv)` with 1-unit residual carries `cL, cR ∈ {0, 1}`
    and cursor offsets `(cu, cv)` relative to `(iL, iR)`. -/
structure FState where
  cL : Nat
  cR : Nat
  cu : Int
  cv : Int
deriving DecidableEq, Repr

def FState.sym (s : FState) : FState :=
  { cL := s.cR, cR := s.cL, cu := s.cv, cv := s.cu }

/-- Canonical enumeration `0..14` (`0..13` are the 14 states of `S_0`, `14` is `(0, 0, -1, 1)`). -/
def stateOfId : Nat → FState
  | 0 => { cL := 0, cR := 0, cu := -2, cv := 0 }
  | 1 => { cL := 0, cR := 0, cu := -1, cv := 0 }
  | 2 => { cL := 0, cR := 0, cu := 0, cv := -2 }
  | 3 => { cL := 0, cR := 0, cu := 0, cv := -1 }
  | 4 => { cL := 0, cR := 1, cu := -2, cv := 0 }
  | 5 => { cL := 0, cR := 1, cu := -1, cv := 0 }
  | 6 => { cL := 0, cR := 1, cu := 0, cv := -2 }
  | 7 => { cL := 0, cR := 1, cu := 0, cv := -1 }
  | 8 => { cL := 1, cR := 0, cu := -2, cv := 0 }
  | 9 => { cL := 1, cR := 0, cu := -1, cv := 0 }
  | 10 => { cL := 1, cR := 0, cu := 0, cv := -2 }
  | 11 => { cL := 1, cR := 0, cu := 0, cv := -1 }
  | 12 => { cL := 1, cR := 1, cu := -2, cv := 0 }
  | 13 => { cL := 1, cR := 1, cu := 0, cv := -2 }
  | _ => { cL := 0, cR := 0, cu := -1, cv := 1 }

def symStateId : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 10
  | 5 => 11
  | 6 => 8
  | 7 => 9
  | 8 => 6
  | 9 => 7
  | 10 => 4
  | 11 => 5
  | 12 => 13
  | 13 => 12
  | s => s

def isS0Id (sid : Nat) : Bool := sid < 14
def isS0OrEntId (sid : Nat) : Bool := sid < 15
def isQ2FastId (sid : Nat) : Bool := sid ∈ [0, 1, 3, 8, 9, 11, 12, 13]
def isQ2ExtraId (sid : Nat) : Bool := sid ∈ [2, 10]
def isQ2Du3TargetId (sid : Nat) : Bool := sid ∈ [0, 8, 13]
def q3Sh2EntryIds : List Nat := [1, 0, 14, 3]
def q2Sh2EntryIds : List Nat := [1, 0, 14]

/-- Canonical representative `∈ {qm, qm + 1}` with `repVal qm p % 2 = p % 2`. -/
def repVal (qm p : Nat) : Nat :=
  if qm % 2 == p % 2 then qm else qm + 1

/-- Decrement entry `idx` of `xs` by `1` when `idx < xs.length` and `0 < xs[idx]`. -/
def decAt : List Nat → Nat → Option (List Nat)
  | [], _ => none
  | x :: xs, 0 => if 0 < x then some ((x - 1) :: xs) else none
  | x :: xs, i + 1 =>
      match decAt xs i with
      | some xs' => some (x :: xs')
      | none => none

/-- Single two-cursor move step on `(u, v, qL, qR)`. -/
def simStep (u v : Int) (qL qR : List Nat) (m : CMove) :
    Option (Int × Int × List Nat × List Nat) :=
  match m with
  | .U =>
      if 0 ≤ u then
        match decAt qL u.toNat with
        | some qL' => some (u, v + 1, qL', qR)
        | none => none
      else none
  | .D =>
      if 0 ≤ u then
        match decAt qL u.toNat with
        | some qL' => some (u, v - 1, qL', qR)
        | none => none
      else none
  | .R =>
      if 0 ≤ v then
        match decAt qR v.toNat with
        | some qR' => some (u + 1, v, qL, qR')
        | none => none
      else none
  | .L =>
      if 0 ≤ v then
        match decAt qR v.toNat with
        | some qR' => some (u - 1, v, qL, qR')
        | none => none
      else none

/-- Execute a `List CMove` walk on `(u, v, qL, qR)`. -/
def simWalk (u v : Int) (qL qR : List Nat) :
    List CMove → Option (Int × Int × List Nat × List Nat)
  | [] => some (u, v, qL, qR)
  | m :: ms =>
      match simStep u v qL qR m with
      | some (u', v', qL', qR') => simWalk u' v' qL' qR' ms
      | none => none

/-- Weighted index sum `∑_{i=0}^{k-1} q[i] * (off + i)`. -/
def weightedSum : List Nat → Int → Int
  | [], _ => 0
  | q :: qs, off => (Int.ofNat q) * off + weightedSum qs (off + 1)

/-- Exact mod-2 parity invariant `∑ qL[i](i - u0) + ∑ qR[j](j - v0) ≡ QL * QR (mod 2)`. -/
def parOkSeq (qL qR : List Nat) (u0 v0 : Int) : Bool :=
  let lhs := weightedSum qL (-u0) + weightedSum qR (-v0)
  let rhs := (Int.ofNat qL.sum) * (Int.ofNat qR.sum)
  (lhs - rhs) % 2 == 0

/-- Decode `n` LSB-first parity bits (`0` or `1`) from `mask`. -/
def bitsOfMask : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m => (m % 2) :: bitsOfMask n (m / 2)

/-- Encode `List Nat` parity bits (`x % 2`) into an LSB-first bitmask. -/
def maskOfBits : List Nat → Nat
  | [] => 0
  | b :: bs => (b % 2) + 2 * maskOfBits bs

def allZeroList : List Nat → Bool
  | [] => true
  | x :: xs => (x == 0) && allZeroList xs

def strictlyTouched : List Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | x :: xs, x0 :: xs0, k + 1 => (x < x0) && strictlyTouched xs xs0 k
  | _, _, _ + 1 => false

/-- Kernel check of a transition `(du, dv, nsid, path)` from `(sid, pL, pR)` at `qm`. -/
def checkTrans (qm sid : Nat) (pL pR : List Nat) (tr : Nat × Nat × Nat × List CMove) : Bool :=
  let (du, dv, nsid, path) := tr
  let st := stateOfId sid
  let nst := stateOfId nsid
  let qL0 := st.cL :: pL.map (repVal qm)
  let qR0 := st.cR :: pR.map (repVal qm)
  (nsid < 15) &&
  (du ≤ pL.length) && (dv ≤ pR.length) && (0 < du + dv) &&
  match simWalk (st.cu + 1) (st.cv + 1) qL0 qR0 path with
  | none => false
  | some (u, v, qL, qR) =>
      allZeroList (qL.take du) &&
      allZeroList (qR.take dv) &&
      (qL.drop (du + 1) == qL0.drop (du + 1)) &&
      (qR.drop (dv + 1) == qR0.drop (dv + 1)) &&
      strictlyTouched (qL.drop 1) (qL0.drop 1) du &&
      strictlyTouched (qR.drop 1) (qR0.drop 1) dv &&
      (qL.getD du 99 == nst.cL) &&
      (qR.getD dv 99 == nst.cR) &&
      (u == nst.cu + Int.ofNat du + 1) &&
      (v == nst.cv + Int.ofNat dv + 1)

/-- Kernel check of an endgame `path` from `(sid, pL, pR)` at `qm`. -/
def checkEnd (qm sid : Nat) (pL pR : List Nat) (path : List CMove) : Bool :=
  let st := stateOfId sid
  let qL0 := st.cL :: pL.map (repVal qm)
  let qR0 := st.cR :: pR.map (repVal qm)
  match simWalk (st.cu + 1) (st.cv + 1) qL0 qR0 path with
  | none => false
  | some (_, _, qL, qR) => allZeroList qL && allZeroList qR

/-- Exact `S1_Q2_EXTRA` even-`rL` trailing-odd exclusion (`(0,*,0,*)` vs `(0,...,0,1)`). -/
def evenIdxZero : List Nat → Bool
  | [] => true
  | [x] => x % 2 == 0
  | x :: _ :: rest => (x % 2 == 0) && evenIdxZero rest

def oddIdxZero : List Nat → Bool
  | [] => true
  | [_] => true
  | _ :: y :: rest => (y % 2 == 0) && oddIdxZero rest

def allZeroInitLastOne : List Nat → Bool
  | [] => false
  | [x] => x % 2 == 1
  | x :: rest => (x % 2 == 0) && allZeroInitLastOne rest

def isExtraDegen (pL pR : List Nat) : Bool :=
  (pR.length == pL.length + 1) &&
  (4 ≤ pL.length) &&
  (pL.length % 2 == 0) &&
  evenIdxZero pL &&
  allZeroInitLastOne pR

/-- Exact 4-pattern `q_min = 2, kR = kL + 2, kL ≥ 3` odd trailing-odd exclusion (`T2`/`T4`). -/
def isQ2DegenEntry (sid : Nat) (pL pR : List Nat) : Bool :=
  let st := stateOfId sid
  let kL := pL.length
  let kR := pR.length
  if !(kR == kL + 2 && 3 ≤ kL && kL % 2 == 1) then false
  else
    let bL := pL.map (· % 2)
    let bR := pR.map (· % 2)
    if st.cu == -1 && st.cv == 0 then
      oddIdxZero bL && allZeroInitLastOne bR
    else if st.cu == -2 && st.cv == 0 then
      match bR with
      | r0 :: rrest => (r0 == 1) && oddIdxZero bL && allZeroInitLastOne rrest
      | [] => false
    else if st.cu == -1 && st.cv == 1 then
      if kL == 3 && bL == [0, 0, 0] && bR == [1, 1, 0, 1, 1] then true
      else
        match bR with
        | r0 :: r1 :: rrest => (r0 == 1) && (r1 == 1) && oddIdxZero bL && allZeroInitLastOne rrest
        | _ => false
    else false
def lookupEq3Raw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 119 then
    if k < 59 then
      if k < 29 then
        if k < 14 then
          if k < 6 then
            if k < 2 then
              if k == 0 then (1, 1, 7, [.R, .R, .U, .U, .D, .D, .R])
              else if k == 1 then (1, 1, 3, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 3 then
                if k == 2 then (1, 1, 7, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 4 then
                  if k == 3 then (1, 1, 3, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 4 then (1, 1, 1, [.R, .R, .U, .D, .R, .L, .U])
                  else if k == 5 then (1, 1, 5, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
          else
            if k < 9 then
              if k < 7 then
                if k == 6 then (1, 1, 1, [.R, .R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 7 then (1, 1, 5, [.R, .R, .U, .U, .D])
                else if k == 8 then (1, 1, 7, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 11 then
                if k == 9 then (1, 1, 3, [.R, .R, .U, .U, .D, .D, .R])
                else if k == 10 then (1, 1, 7, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 12 then
                  if k == 11 then (1, 1, 3, [.R, .R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 12 then (1, 1, 1, [.R, .R, .U, .D, .R, .L, .U])
                  else if k == 13 then (1, 1, 5, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
        else
          if k < 21 then
            if k < 17 then
              if k < 15 then
                if k == 14 then (1, 1, 1, [.R, .R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 15 then (1, 1, 5, [.R, .R, .U, .U, .D])
                else if k == 16 then (1, 1, 3, [.R, .U, .U, .D, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 18 then
                if k == 17 then (1, 1, 7, [.R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 19 then
                  if k == 18 then (1, 1, 3, [.R, .U, .U, .D, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 19 then (1, 1, 7, [.R, .U, .U, .D, .D, .R])
                  else if k == 20 then (1, 1, 11, [.R, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 24 then
              if k < 22 then
                if k == 21 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 22 then (1, 1, 11, [.R, .U, .D, .R, .R, .L])
                else if k == 23 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 26 then
                if k == 24 then (1, 1, 3, [.R, .U, .U, .D, .D, .R, .R, .L])
                else if k == 25 then (1, 1, 7, [.R, .U, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 27 then
                  if k == 26 then (1, 1, 3, [.R, .U, .U, .D, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 27 then (1, 1, 7, [.R, .U, .U, .D, .D, .R])
                  else if k == 28 then (1, 1, 11, [.R, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 43 then
          if k < 35 then
            if k < 31 then
              if k == 29 then (1, 1, 1, [.R, .U, .D, .R, .L, .U])
              else if k == 30 then (1, 1, 11, [.R, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 32 then
                if k == 31 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 33 then
                  if k == 32 then (1, 1, 9, [.U, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 33 then (1, 1, 3, [.U, .U, .R, .L, .U, .D, .R])
                  else if k == 34 then (1, 1, 9, [.U, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 38 then
              if k < 36 then
                if k == 35 then (1, 1, 3, [.U, .U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k == 36 then (1, 1, 1, [.U, .U, .R, .R, .L, .L, .U])
                else if k == 37 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 40 then
                if k == 38 then (1, 1, 1, [.U, .U, .R, .R, .L, .L, .U])
                else if k == 39 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 41 then
                  if k == 40 then (1, 1, 9, [.U, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 41 then (1, 1, 3, [.U, .U, .R, .L, .U, .D, .R])
                  else if k == 42 then (1, 1, 9, [.U, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
        else
          if k < 50 then
            if k < 46 then
              if k < 44 then
                if k == 43 then (1, 1, 3, [.U, .U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k == 44 then (1, 1, 1, [.U, .U, .R, .R, .L, .L, .U])
                else if k == 45 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 47 then
                if k == 46 then (1, 1, 1, [.U, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 48 then
                  if k == 47 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 48 then (1, 1, 1, [.U, .R, .R, .L, .L, .U, .U, .D])
                  else if k == 49 then (1, 1, 5, [.U, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
          else
            if k < 54 then
              if k < 51 then
                if k == 50 then (1, 1, 1, [.U, .R, .R, .L, .L, .U, .U, .D]) else (0, 0, 0, [])
              else
                if k < 52 then
                  if k == 51 then (1, 1, 5, [.U, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
                else
                  if k == 52 then (1, 1, 9, [.U, .R, .R, .L, .L, .U])
                  else if k == 53 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
            else
              if k < 56 then
                if k == 54 then (1, 1, 9, [.U, .R, .R, .L, .L, .U])
                else if k == 55 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 57 then
                  if k == 56 then (1, 1, 1, [.U, .R, .R, .L, .L, .U, .U, .D]) else (0, 0, 0, [])
                else
                  if k == 57 then (1, 1, 5, [.U, .R, .L, .U, .U, .D])
                  else if k == 58 then (1, 1, 1, [.U, .R, .R, .L, .L, .U, .U, .D]) else (0, 0, 0, [])
    else
      if k < 88 then
        if k < 73 then
          if k < 65 then
            if k < 61 then
              if k == 59 then (1, 1, 5, [.U, .R, .L, .U, .U, .D])
              else if k == 60 then (1, 1, 9, [.U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 62 then
                if k == 61 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 63 then
                  if k == 62 then (1, 1, 9, [.U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 63 then (1, 1, 3, [.U, .R, .L, .U, .D, .R])
                  else if k == 64 then (1, 1, 10, [.R, .R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 68 then
              if k < 66 then
                if k == 65 then (1, 1, 13, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k == 66 then (1, 1, 10, [.R, .R, .U, .D, .R, .L, .D, .R])
                else if k == 67 then (1, 1, 13, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 70 then
                if k == 68 then (1, 1, 2, [.R, .R, .U, .D, .R, .L, .D, .R])
                else if k == 69 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 71 then
                  if k == 70 then (1, 1, 2, [.R, .R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 71 then (1, 1, 6, [.R, .R, .U, .D, .D, .R])
                  else if k == 72 then (1, 1, 10, [.R, .R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 80 then
            if k < 76 then
              if k < 74 then
                if k == 73 then (1, 1, 13, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k == 74 then (1, 1, 10, [.R, .R, .U, .D, .R, .L, .D, .R])
                else if k == 75 then (1, 1, 13, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 77 then
                if k == 76 then (1, 1, 2, [.R, .R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 78 then
                  if k == 77 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 78 then (1, 1, 2, [.R, .R, .U, .D, .R, .L, .D, .R])
                  else if k == 79 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
          else
            if k < 83 then
              if k < 81 then
                if k == 80 then (1, 1, 13, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 81 then (1, 1, 10, [.R, .U, .D, .R, .L, .D, .R])
                else if k == 82 then (1, 1, 13, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 85 then
                if k == 83 then (1, 1, 10, [.R, .U, .D, .R, .L, .D, .R])
                else if k == 84 then (1, 1, 6, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 86 then
                  if k == 85 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 86 then (1, 1, 6, [.R, .U, .D, .R, .L, .D, .R])
                  else if k == 87 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
      else
        if k < 103 then
          if k < 95 then
            if k < 91 then
              if k < 89 then
                if k == 88 then (1, 1, 13, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 89 then (1, 1, 10, [.R, .U, .D, .R, .L, .D, .R])
                else if k == 90 then (1, 1, 13, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 92 then
                if k == 91 then (1, 1, 10, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 93 then
                  if k == 92 then (1, 1, 6, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 93 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R])
                  else if k == 94 then (1, 1, 6, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 98 then
              if k < 96 then
                if k == 95 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 96 then (1, 1, 10, [.U, .U, .R, .R, .L, .L, .D, .R])
                else if k == 97 then (1, 1, 13, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 100 then
                if k == 98 then (1, 1, 10, [.U, .U, .R, .R, .L, .L, .D, .R])
                else if k == 99 then (1, 1, 13, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 101 then
                  if k == 100 then (1, 1, 2, [.U, .U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 101 then (1, 1, 6, [.U, .U, .R, .L, .D, .R])
                  else if k == 102 then (1, 1, 2, [.U, .U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 110 then
            if k < 106 then
              if k < 104 then
                if k == 103 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 104 then (1, 1, 10, [.U, .U, .R, .R, .L, .L, .D, .R])
                else if k == 105 then (1, 1, 13, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 107 then
                if k == 106 then (1, 1, 10, [.U, .U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 108 then
                  if k == 107 then (1, 1, 13, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 108 then (1, 1, 2, [.U, .U, .R, .R, .L, .L, .D, .R])
                  else if k == 109 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 114 then
              if k < 111 then
                if k == 110 then (1, 1, 2, [.U, .U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 112 then
                  if k == 111 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 112 then (1, 1, 2, [.U, .U, .D, .R, .R, .L, .L, .D, .R])
                  else if k == 113 then (1, 1, 6, [.U, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 116 then
                if k == 114 then (1, 1, 2, [.U, .U, .D, .R, .R, .L, .L, .D, .R])
                else if k == 115 then (1, 1, 6, [.U, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 117 then
                  if k == 116 then (1, 1, 10, [.U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 117 then (1, 1, 13, [.U, .R, .L, .D, .R])
                  else if k == 118 then (1, 1, 10, [.U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
  else
    if k < 179 then
      if k < 148 then
        if k < 133 then
          if k < 125 then
            if k < 121 then
              if k == 119 then (1, 1, 13, [.U, .R, .L, .D, .R])
              else if k == 120 then (1, 1, 2, [.U, .U, .D, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 122 then
                if k == 121 then (1, 1, 6, [.U, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 123 then
                  if k == 122 then (1, 1, 2, [.U, .U, .D, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 123 then (1, 1, 6, [.U, .U, .D, .R, .L, .D, .R])
                  else if k == 124 then (1, 1, 10, [.U, .R, .R, .L, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 128 then
              if k < 126 then
                if k == 125 then (1, 1, 13, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 126 then (1, 1, 10, [.U, .R, .R, .L, .L, .D, .R])
                else if k == 127 then (1, 1, 13, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 130 then
                if k == 128 then (1, 1, 4, [.R, .R, .U, .U, .D, .D, .L, .U])
                else if k == 129 then (1, 1, 0, [.R, .R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 131 then
                  if k == 130 then (1, 1, 4, [.R, .R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 131 then (1, 1, 0, [.R, .R, .U, .U, .D, .D, .L, .U])
                  else if k == 132 then (1, 1, 12, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
        else
          if k < 140 then
            if k < 136 then
              if k < 134 then
                if k == 133 then (1, 1, 8, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 134 then (1, 1, 12, [.R, .R, .U, .D, .L, .U])
                else if k == 135 then (1, 1, 8, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 137 then
                if k == 136 then (1, 1, 4, [.R, .R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 138 then
                  if k == 137 then (1, 1, 0, [.R, .R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 138 then (1, 1, 4, [.R, .R, .U, .U, .D, .D, .L, .U])
                  else if k == 139 then (1, 1, 0, [.R, .R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 143 then
              if k < 141 then
                if k == 140 then (1, 1, 12, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 141 then (1, 1, 8, [.R, .R, .U, .D, .L, .U])
                else if k == 142 then (1, 1, 12, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 145 then
                if k == 143 then (1, 1, 8, [.R, .R, .U, .D, .L, .U])
                else if k == 144 then (1, 1, 0, [.R, .R, .L, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 146 then
                  if k == 145 then (1, 1, 4, [.R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 146 then (1, 1, 0, [.R, .R, .L, .U, .U, .D, .D, .L, .U])
                  else if k == 147 then (1, 1, 4, [.R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
      else
        if k < 163 then
          if k < 155 then
            if k < 151 then
              if k < 149 then
                if k == 148 then (1, 1, 8, [.R, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 149 then (1, 1, 12, [.R, .U, .D, .L, .U])
                else if k == 150 then (1, 1, 8, [.R, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 152 then
                if k == 151 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 153 then
                  if k == 152 then (1, 1, 0, [.R, .R, .L, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 153 then (1, 1, 4, [.R, .U, .U, .D, .D, .L, .U])
                  else if k == 154 then (1, 1, 0, [.R, .R, .L, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 158 then
              if k < 156 then
                if k == 155 then (1, 1, 4, [.R, .U, .U, .D, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 156 then (1, 1, 8, [.R, .R, .L, .U, .D, .L, .U])
                else if k == 157 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 160 then
                if k == 158 then (1, 1, 8, [.R, .R, .L, .U, .D, .L, .U])
                else if k == 159 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 161 then
                  if k == 160 then (1, 1, 4, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 161 then (1, 1, 0, [.U, .U, .R, .L, .U, .D, .L, .U])
                  else if k == 162 then (1, 1, 4, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
        else
          if k < 170 then
            if k < 166 then
              if k < 164 then
                if k == 163 then (1, 1, 0, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 164 then (1, 1, 12, [.U, .U, .R, .L, .L, .U])
                else if k == 165 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 167 then
                if k == 166 then (1, 1, 12, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 168 then
                  if k == 167 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 168 then (1, 1, 4, [.U, .U, .R, .L, .U, .D, .L, .U])
                  else if k == 169 then (1, 1, 0, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 174 then
              if k < 171 then
                if k == 170 then (1, 1, 4, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 172 then
                  if k == 171 then (1, 1, 0, [.U, .U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 172 then (1, 1, 12, [.U, .U, .R, .L, .L, .U])
                  else if k == 173 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 176 then
                if k == 174 then (1, 1, 12, [.U, .U, .R, .L, .L, .U])
                else if k == 175 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 177 then
                  if k == 176 then (1, 1, 12, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 177 then (1, 1, 8, [.U, .R, .L, .U, .D, .L, .U])
                  else if k == 178 then (1, 1, 12, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
    else
      if k < 209 then
        if k < 193 then
          if k < 185 then
            if k < 181 then
              if k == 179 then (1, 1, 8, [.U, .R, .L, .U, .D, .L, .U])
              else if k == 180 then (1, 1, 4, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 182 then
                if k == 181 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 183 then
                  if k == 182 then (1, 1, 4, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 183 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U])
                  else if k == 184 then (1, 1, 12, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 188 then
              if k < 186 then
                if k == 185 then (1, 1, 8, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 186 then (1, 1, 12, [.U, .R, .L, .U, .D, .L, .U])
                else if k == 187 then (1, 1, 8, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 190 then
                if k == 188 then (1, 1, 4, [.U, .R, .L, .U, .D, .L, .U])
                else if k == 189 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 191 then
                  if k == 190 then (1, 1, 4, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 191 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U])
                  else if k == 192 then (1, 1, 11, [.R, .D, .R, .U, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 200 then
            if k < 196 then
              if k < 194 then
                if k == 193 then (1, 1, 1, [.R, .D, .R, .U, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 194 then (1, 1, 11, [.R, .D, .R, .U, .U, .D, .R, .R, .L])
                else if k == 195 then (1, 1, 1, [.R, .D, .R, .U, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 197 then
                if k == 196 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 198 then
                  if k == 197 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 198 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R, .R, .L])
                  else if k == 199 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
          else
            if k < 204 then
              if k < 201 then
                if k == 200 then (1, 1, 11, [.R, .D, .R, .U, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 202 then
                  if k == 201 then (1, 1, 1, [.R, .D, .R, .U, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 202 then (1, 1, 11, [.R, .D, .R, .U, .U, .D, .R, .R, .L])
                  else if k == 203 then (1, 1, 1, [.R, .D, .R, .U, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 206 then
                if k == 204 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R, .R, .L])
                else if k == 205 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 207 then
                  if k == 206 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 207 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R])
                  else if k == 208 then (1, 1, 5, [.U, .L, .U, .R, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
      else
        if k < 224 then
          if k < 216 then
            if k < 212 then
              if k < 210 then
                if k == 209 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
              else
                if k == 210 then (1, 1, 5, [.U, .L, .U, .R, .R, .L, .U, .U, .D])
                else if k == 211 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
            else
              if k < 213 then
                if k == 212 then (1, 1, 3, [.U, .L, .U, .R, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 214 then
                  if k == 213 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 214 then (1, 1, 3, [.U, .L, .U, .R, .R, .L, .U, .D, .R])
                  else if k == 215 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 219 then
              if k < 217 then
                if k == 216 then (1, 1, 5, [.U, .L, .U, .R, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
              else
                if k == 217 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U, .U, .D])
                else if k == 218 then (1, 1, 5, [.U, .L, .U, .R, .R, .L, .U, .U, .D]) else (0, 0, 0, [])
            else
              if k < 221 then
                if k == 219 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U, .U, .D])
                else if k == 220 then (1, 1, 3, [.U, .L, .U, .R, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 222 then
                  if k == 221 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 222 then (1, 1, 3, [.U, .L, .U, .R, .R, .L, .U, .D, .R])
                  else if k == 223 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
        else
          if k < 231 then
            if k < 227 then
              if k < 225 then
                if k == 224 then (2, 2, 7, [.R, .U, .U, .D, .D, .R, .U, .D, .D, .R, .R, .L, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k == 225 then (2, 2, 10, [.R, .U, .U, .D, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L])
                else if k == 226 then (2, 2, 3, [.R, .U, .U, .D, .D, .R, .U, .D, .D, .R, .R, .L, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 228 then
                if k == 227 then (2, 2, 13, [.R, .U, .U, .D, .D, .R, .U, .D, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 229 then
                  if k == 228 then (2, 2, 6, [.R, .U, .D, .D, .R, .U, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 229 then (2, 2, 11, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R, .R, .L])
                  else if k == 230 then (2, 2, 2, [.R, .U, .D, .D, .R, .U, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 235 then
              if k < 232 then
                if k == 231 then (2, 2, 1, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 233 then
                  if k == 232 then (2, 2, 1, [.R, .U, .U, .D, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 233 then (2, 2, 2, [.R, .U, .U, .D, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L])
                  else if k == 234 then (2, 2, 5, [.R, .U, .U, .D, .D, .R, .D, .R, .R, .L, .L, .U, .U]) else (0, 0, 0, [])
            else
              if k < 237 then
                if k == 235 then (2, 2, 6, [.R, .U, .U, .D, .D, .R, .U, .D, .D, .R, .R, .L])
                else if k == 236 then (2, 2, 13, [.R, .U, .D, .D, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 238 then
                  if k == 237 then (2, 2, 3, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 238 then (2, 2, 10, [.R, .U, .D, .D, .R, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 239 then (2, 2, 7, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
def lookupSh1_3Raw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 239 then
    if k < 119 then
      if k < 59 then
        if k < 29 then
          if k < 14 then
            if k < 6 then
              if k < 2 then
                if k == 0 then (0, 1, 3, [.R, .R, .R, .L])
                else if k == 1 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 3 then
                  if k == 2 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 4 then
                    if k == 3 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 4 then (0, 1, 3, [.R, .R, .R, .L])
                    else if k == 5 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 9 then
                if k < 7 then
                  if k == 6 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 7 then (0, 1, 7, [.R, .R])
                  else if k == 8 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 11 then
                  if k == 9 then (0, 1, 7, [.R, .R])
                  else if k == 10 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 12 then
                    if k == 11 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 12 then (0, 1, 3, [.R, .R, .R, .L])
                    else if k == 13 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 21 then
              if k < 17 then
                if k < 15 then
                  if k == 14 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 15 then (0, 1, 7, [.R, .R])
                  else if k == 16 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 18 then
                  if k == 17 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 19 then
                    if k == 18 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 19 then (0, 1, 7, [.R, .R])
                    else if k == 20 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 24 then
                if k < 22 then
                  if k == 21 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 22 then (0, 1, 3, [.R, .R, .R, .L])
                  else if k == 23 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 26 then
                  if k == 24 then (0, 1, 3, [.R, .R, .R, .L])
                  else if k == 25 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 27 then
                    if k == 26 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 27 then (0, 1, 7, [.R, .R])
                    else if k == 28 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 43 then
            if k < 35 then
              if k < 31 then
                if k == 29 then (0, 1, 7, [.R, .R])
                else if k == 30 then (0, 1, 3, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 32 then
                  if k == 31 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 33 then
                    if k == 32 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 33 then (0, 1, 3, [.R, .R, .L])
                    else if k == 34 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 38 then
                if k < 36 then
                  if k == 35 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 36 then (0, 1, 7, [.R, .R, .L])
                  else if k == 37 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 40 then
                  if k == 38 then (0, 1, 7, [.R, .R, .L])
                  else if k == 39 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 41 then
                    if k == 40 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 41 then (0, 1, 3, [.R, .R, .L])
                    else if k == 42 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 50 then
              if k < 46 then
                if k < 44 then
                  if k == 43 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 44 then (0, 1, 7, [.R, .R, .L])
                  else if k == 45 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 47 then
                  if k == 46 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 48 then
                    if k == 47 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 48 then (0, 1, 7, [.R, .R, .L])
                    else if k == 49 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 54 then
                if k < 51 then
                  if k == 50 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 52 then
                    if k == 51 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 52 then (0, 1, 7, [.R, .R, .L])
                    else if k == 53 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 56 then
                  if k == 54 then (0, 1, 7, [.R, .R, .L])
                  else if k == 55 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 57 then
                    if k == 56 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 57 then (0, 1, 3, [.R, .R, .L])
                    else if k == 58 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 88 then
          if k < 73 then
            if k < 65 then
              if k < 61 then
                if k == 59 then (0, 1, 3, [.R, .R, .L])
                else if k == 60 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 62 then
                  if k == 61 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 63 then
                    if k == 62 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 63 then (0, 1, 3, [.R, .R, .L])
                    else if k == 64 then (1, 2, 1, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 68 then
                if k < 66 then
                  if k == 65 then (1, 2, 2, [.U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 66 then (1, 2, 11, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 67 then (1, 2, 6, [.U, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 70 then
                  if k == 68 then (1, 2, 1, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                  else if k == 69 then (1, 2, 2, [.U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 71 then
                    if k == 70 then (1, 2, 11, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 71 then (1, 2, 6, [.U, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 72 then (1, 2, 7, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 80 then
              if k < 76 then
                if k < 74 then
                  if k == 73 then (2, 3, 6, [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 74 then (1, 2, 3, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 75 then (2, 3, 11, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 77 then
                  if k == 76 then (1, 2, 7, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 78 then
                    if k == 77 then (2, 3, 2, [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 78 then (1, 2, 3, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                    else if k == 79 then (2, 3, 1, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 83 then
                if k < 81 then
                  if k == 80 then (1, 2, 1, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 81 then (1, 2, 2, [.U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                  else if k == 82 then (1, 2, 11, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 85 then
                  if k == 83 then (1, 2, 6, [.U, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 84 then (1, 2, 1, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 86 then
                    if k == 85 then (1, 2, 2, [.U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 86 then (1, 2, 11, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                    else if k == 87 then (1, 2, 6, [.U, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 103 then
            if k < 95 then
              if k < 91 then
                if k < 89 then
                  if k == 88 then (1, 2, 7, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 89 then (2, 3, 13, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 90 then (1, 2, 3, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 92 then
                  if k == 91 then (2, 3, 3, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 93 then
                    if k == 92 then (1, 2, 7, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 93 then (2, 3, 10, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 94 then (1, 2, 3, [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 98 then
                if k < 96 then
                  if k == 95 then (2, 3, 7, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 96 then (1, 2, 7, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 97 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 100 then
                  if k == 98 then (1, 2, 3, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 99 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 101 then
                    if k == 100 then (1, 2, 7, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 101 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                    else if k == 102 then (1, 2, 3, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 110 then
              if k < 106 then
                if k < 104 then
                  if k == 103 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 104 then (1, 2, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                  else if k == 105 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 107 then
                  if k == 106 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 108 then
                    if k == 107 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 108 then (1, 2, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                    else if k == 109 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 114 then
                if k < 111 then
                  if k == 110 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 112 then
                    if k == 111 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 112 then (1, 2, 7, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                    else if k == 113 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 116 then
                  if k == 114 then (1, 2, 3, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 115 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 117 then
                    if k == 116 then (1, 2, 7, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 117 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                    else if k == 118 then (1, 2, 3, [.U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 178 then
        if k < 148 then
          if k < 133 then
            if k < 125 then
              if k < 121 then
                if k == 119 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 120 then (1, 2, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 122 then
                  if k == 121 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 123 then
                    if k == 122 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 123 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 124 then (1, 2, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 128 then
                if k < 126 then
                  if k == 125 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 126 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 127 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 130 then
                  if k == 128 then (2, 3, 13, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L])
                  else if k == 129 then (2, 3, 10, [.R, .R, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .L, .U, .R, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 131 then
                    if k == 130 then (2, 3, 3, [.R, .R, .U, .U, .R, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 131 then (2, 3, 7, [.R, .R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 132 then (2, 3, 10, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 140 then
              if k < 136 then
                if k < 134 then
                  if k == 133 then (2, 3, 13, [.R, .R, .U, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 134 then (2, 3, 7, [.R, .R, .U, .U, .R, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R])
                  else if k == 135 then (2, 3, 3, [.R, .R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 137 then
                  if k == 136 then (2, 3, 1, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 138 then
                    if k == 137 then (2, 3, 11, [.R, .R, .U, .R, .D, .D, .L, .U, .R, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 138 then (2, 3, 2, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                    else if k == 139 then (2, 3, 6, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 143 then
                if k < 141 then
                  if k == 140 then (2, 3, 11, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 141 then (2, 3, 1, [.R, .R, .U, .R, .D, .D, .L, .U, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 142 then (2, 3, 6, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 145 then
                  if k == 143 then (2, 3, 2, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .U, .R, .R, .L])
                  else if k == 144 then (2, 3, 6, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 146 then
                    if k == 145 then (2, 3, 2, [.R, .R, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .L, .U, .R, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 146 then (2, 3, 11, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 147 then (2, 3, 1, [.R, .R, .U, .D, .D, .R, .U, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
        else
          if k < 162 then
            if k < 154 then
              if k < 150 then
                if k == 148 then (2, 3, 2, [.R, .R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L])
                else if k == 149 then (2, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 151 then
                  if k == 150 then (2, 3, 1, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 152 then
                    if k == 151 then (2, 3, 11, [.R, .R, .U, .D, .D, .R, .U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 152 then (2, 3, 7, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                    else if k == 153 then (2, 3, 3, [.R, .R, .U, .R, .D, .D, .L, .U, .R, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 157 then
                if k < 155 then
                  if k == 154 then (2, 3, 8, [.R, .R, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 155 then (2, 3, 13, [.R, .R, .D, .R, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 156 then (2, 3, 3, [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 159 then
                  if k == 157 then (2, 3, 7, [.R, .R, .U, .R, .D, .D, .L, .U, .R, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 158 then (2, 3, 12, [.R, .R, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 160 then
                    if k == 159 then (2, 3, 10, [.R, .R, .D, .R, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 160 then (2, 3, 10, [.R, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 161 then (2, 3, 13, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 169 then
              if k < 165 then
                if k < 163 then
                  if k == 162 then (2, 3, 7, [.R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 163 then (2, 3, 3, [.R, .U, .U, .R, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                  else if k == 164 then (2, 3, 13, [.R, .U, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 166 then
                  if k == 165 then (2, 3, 10, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 167 then
                    if k == 166 then (2, 3, 3, [.R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 167 then (2, 3, 7, [.R, .U, .U, .R, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R])
                    else if k == 168 then (2, 3, 11, [.R, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 173 then
                if k < 170 then
                  if k == 169 then (2, 3, 1, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 171 then
                    if k == 170 then (2, 3, 6, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 171 then (2, 3, 2, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                    else if k == 172 then (2, 3, 1, [.R, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 175 then
                  if k == 173 then (2, 3, 11, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 174 then (2, 3, 2, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 176 then
                    if k == 175 then (2, 3, 6, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 176 then (2, 3, 2, [.R, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 177 then (2, 3, 6, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 208 then
          if k < 192 then
            if k < 184 then
              if k < 180 then
                if k == 178 then (2, 3, 1, [.R, .U, .D, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U])
                else if k == 179 then (2, 3, 11, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 181 then
                  if k == 180 then (2, 3, 6, [.R, .U, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 182 then
                    if k == 181 then (2, 3, 2, [.R, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 182 then (2, 3, 11, [.R, .U, .D, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 183 then (2, 3, 1, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 187 then
                if k < 185 then
                  if k == 184 then (2, 3, 3, [.R, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 185 then (2, 3, 7, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 186 then (2, 3, 13, [.R, .D, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 189 then
                  if k == 187 then (2, 3, 8, [.R, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                  else if k == 188 then (2, 3, 7, [.R, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 190 then
                    if k == 189 then (2, 3, 3, [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 190 then (2, 3, 10, [.R, .D, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 191 then (2, 3, 12, [.R, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 199 then
              if k < 195 then
                if k < 193 then
                  if k == 192 then (2, 3, 13, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 193 then (2, 3, 10, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                  else if k == 194 then (2, 3, 3, [.U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 196 then
                  if k == 195 then (2, 3, 7, [.U, .U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 197 then
                    if k == 196 then (2, 3, 10, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 197 then (2, 3, 13, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 198 then (2, 3, 7, [.U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 203 then
                if k < 200 then
                  if k == 199 then (2, 3, 3, [.U, .U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 201 then
                    if k == 200 then (2, 3, 1, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 201 then (2, 3, 11, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 202 then (2, 3, 2, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 205 then
                  if k == 203 then (2, 3, 6, [.U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R, .L])
                  else if k == 204 then (2, 3, 11, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 206 then
                    if k == 205 then (2, 3, 1, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 206 then (2, 3, 6, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 207 then (2, 3, 2, [.U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 223 then
            if k < 215 then
              if k < 211 then
                if k < 209 then
                  if k == 208 then (2, 3, 6, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 209 then (2, 3, 2, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                  else if k == 210 then (2, 3, 11, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 212 then
                  if k == 211 then (2, 3, 1, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 213 then
                    if k == 212 then (2, 3, 2, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 213 then (2, 3, 6, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 214 then (2, 3, 1, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 218 then
                if k < 216 then
                  if k == 215 then (2, 3, 11, [.U, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 216 then (2, 3, 7, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                  else if k == 217 then (2, 3, 3, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 220 then
                  if k == 218 then (2, 3, 8, [.U, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                  else if k == 219 then (2, 3, 13, [.U, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 221 then
                    if k == 220 then (2, 3, 3, [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 221 then (2, 3, 7, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R])
                    else if k == 222 then (2, 3, 12, [.U, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 230 then
              if k < 226 then
                if k < 224 then
                  if k == 223 then (2, 3, 10, [.U, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 224 then (2, 3, 1, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                  else if k == 225 then (2, 3, 11, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 227 then
                  if k == 226 then (2, 3, 2, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 228 then
                    if k == 227 then (2, 3, 6, [.U, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 228 then (2, 3, 11, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                    else if k == 229 then (2, 3, 1, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 234 then
                if k < 231 then
                  if k == 230 then (2, 3, 6, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 232 then
                    if k == 231 then (2, 3, 2, [.U, .U, .U, .R, .R, .L, .D, .D, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 232 then (2, 3, 13, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 233 then (2, 3, 10, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 236 then
                  if k == 234 then (2, 3, 3, [.U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L])
                  else if k == 235 then (2, 3, 7, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 237 then
                    if k == 236 then (2, 3, 10, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 237 then (2, 3, 13, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 238 then (2, 3, 7, [.U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
  else
    if k < 359 then
      if k < 298 then
        if k < 268 then
          if k < 253 then
            if k < 245 then
              if k < 241 then
                if k == 239 then (2, 3, 3, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                else if k == 240 then (2, 3, 7, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 242 then
                  if k == 241 then (2, 3, 3, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 243 then
                    if k == 242 then (2, 3, 8, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 243 then (2, 3, 13, [.U, .D, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 244 then (2, 3, 3, [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 248 then
                if k < 246 then
                  if k == 245 then (2, 3, 7, [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 246 then (2, 3, 12, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 247 then (2, 3, 10, [.U, .D, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 250 then
                  if k == 248 then (2, 3, 6, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 249 then (2, 3, 2, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 251 then
                    if k == 250 then (2, 3, 11, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 251 then (2, 3, 1, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U])
                    else if k == 252 then (2, 3, 2, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 260 then
              if k < 256 then
                if k < 254 then
                  if k == 253 then (2, 3, 6, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 254 then (2, 3, 1, [.U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 255 then (2, 3, 11, [.U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 257 then
                  if k == 256 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 258 then
                    if k == 257 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 258 then (0, 1, 11, [.R, .R, .R, .L])
                    else if k == 259 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 263 then
                if k < 261 then
                  if k == 260 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 261 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 262 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 265 then
                  if k == 263 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 264 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 266 then
                    if k == 265 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 266 then (0, 1, 11, [.R, .R, .R, .L])
                    else if k == 267 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
        else
          if k < 282 then
            if k < 274 then
              if k < 270 then
                if k == 268 then (0, 1, 11, [.R, .R, .R, .L])
                else if k == 269 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 271 then
                  if k == 270 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 272 then
                    if k == 271 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 272 then (0, 1, 11, [.R, .R, .R, .L])
                    else if k == 273 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 277 then
                if k < 275 then
                  if k == 274 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 275 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 276 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 279 then
                  if k == 277 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 278 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 280 then
                    if k == 279 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 280 then (0, 1, 11, [.R, .R, .R, .L])
                    else if k == 281 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 289 then
              if k < 285 then
                if k < 283 then
                  if k == 282 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 283 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 284 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 286 then
                  if k == 285 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 287 then
                    if k == 286 then (0, 1, 11, [.R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 287 then (0, 1, 1, [.R, .R, .L, .U])
                    else if k == 288 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 293 then
                if k < 290 then
                  if k == 289 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 291 then
                    if k == 290 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 291 then (0, 1, 11, [.R, .R, .L])
                    else if k == 292 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 295 then
                  if k == 293 then (0, 1, 11, [.R, .R, .L])
                  else if k == 294 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 296 then
                    if k == 295 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 296 then (0, 1, 1, [.R, .R, .L, .L, .U])
                    else if k == 297 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 328 then
          if k < 312 then
            if k < 304 then
              if k < 300 then
                if k == 298 then (0, 1, 1, [.R, .R, .L, .L, .U])
                else if k == 299 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 301 then
                  if k == 300 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 302 then
                    if k == 301 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 302 then (0, 1, 1, [.R, .R, .L, .L, .U])
                    else if k == 303 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 307 then
                if k < 305 then
                  if k == 304 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 305 then (0, 1, 11, [.R, .R, .L])
                  else if k == 306 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 309 then
                  if k == 307 then (0, 1, 11, [.R, .R, .L])
                  else if k == 308 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 310 then
                    if k == 309 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 310 then (0, 1, 1, [.R, .R, .L, .L, .U])
                    else if k == 311 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 319 then
              if k < 315 then
                if k < 313 then
                  if k == 312 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 313 then (0, 1, 11, [.R, .R, .L])
                  else if k == 314 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 316 then
                  if k == 315 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 317 then
                    if k == 316 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 317 then (0, 1, 11, [.R, .R, .L])
                    else if k == 318 then (0, 1, 1, [.R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 323 then
                if k < 320 then
                  if k == 319 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 321 then
                    if k == 320 then (1, 2, 13, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 321 then (1, 2, 3, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 322 then (1, 2, 10, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 325 then
                  if k == 323 then (1, 2, 7, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R])
                  else if k == 324 then (1, 2, 13, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 326 then
                    if k == 325 then (1, 2, 3, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 326 then (1, 2, 10, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 327 then (1, 2, 7, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
        else
          if k < 343 then
            if k < 335 then
              if k < 331 then
                if k < 329 then
                  if k == 328 then (1, 2, 6, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 329 then (1, 2, 11, [.U, .U, .R, .L, .L, .U, .R, .R, .R, .L])
                  else if k == 330 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 332 then
                  if k == 331 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 333 then
                    if k == 332 then (1, 2, 6, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 333 then (1, 2, 11, [.U, .U, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 334 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 338 then
                if k < 336 then
                  if k == 335 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 336 then (1, 2, 13, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 337 then (1, 2, 3, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 340 then
                  if k == 338 then (1, 2, 10, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 339 then (1, 2, 7, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 341 then
                    if k == 340 then (1, 2, 13, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 341 then (1, 2, 3, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 342 then (1, 2, 10, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 350 then
              if k < 346 then
                if k < 344 then
                  if k == 343 then (1, 2, 7, [.U, .U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 344 then (1, 2, 6, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 345 then (1, 2, 11, [.U, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 347 then
                  if k == 346 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 348 then
                    if k == 347 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 348 then (1, 2, 6, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 349 then (1, 2, 11, [.U, .U, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 354 then
                if k < 351 then
                  if k == 350 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 352 then
                    if k == 351 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 352 then (1, 2, 6, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 353 then (1, 2, 11, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 356 then
                  if k == 354 then (1, 2, 2, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 355 then (1, 2, 1, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 357 then
                    if k == 356 then (1, 2, 6, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 357 then (1, 2, 11, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L])
                    else if k == 358 then (1, 2, 2, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 419 then
        if k < 388 then
          if k < 373 then
            if k < 365 then
              if k < 361 then
                if k == 359 then (1, 2, 1, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .U])
                else if k == 360 then (1, 2, 13, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 362 then
                  if k == 361 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 363 then
                    if k == 362 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 363 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 364 then (1, 2, 13, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 368 then
                if k < 366 then
                  if k == 365 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 366 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 367 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 370 then
                  if k == 368 then (1, 2, 6, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 369 then (1, 2, 11, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 371 then
                    if k == 370 then (1, 2, 2, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 371 then (1, 2, 1, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .U])
                    else if k == 372 then (1, 2, 6, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 380 then
              if k < 376 then
                if k < 374 then
                  if k == 373 then (1, 2, 11, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 374 then (1, 2, 2, [.U, .U, .U, .D, .R, .L, .L, .D, .R, .R, .R, .L])
                  else if k == 375 then (1, 2, 1, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 377 then
                  if k == 376 then (1, 2, 13, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 378 then
                    if k == 377 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 378 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L])
                    else if k == 379 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 383 then
                if k < 381 then
                  if k == 380 then (1, 2, 13, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 381 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R, .R, .L])
                  else if k == 382 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 385 then
                  if k == 383 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R])
                  else if k == 384 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 386 then
                    if k == 385 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 386 then (0, 1, 6, [.R, .R, .L, .D, .R])
                    else if k == 387 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 403 then
            if k < 395 then
              if k < 391 then
                if k < 389 then
                  if k == 388 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 389 then (0, 1, 2, [.R, .R, .L, .D, .R])
                  else if k == 390 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 392 then
                  if k == 391 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 393 then
                    if k == 392 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 393 then (0, 1, 2, [.R, .R, .L, .D, .R])
                    else if k == 394 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 398 then
                if k < 396 then
                  if k == 395 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 396 then (0, 1, 6, [.R, .R, .L, .D, .R])
                  else if k == 397 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 400 then
                  if k == 398 then (0, 1, 6, [.R, .R, .L, .D, .R])
                  else if k == 399 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 401 then
                    if k == 400 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 401 then (0, 1, 2, [.R, .R, .L, .D, .R])
                    else if k == 402 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 410 then
              if k < 406 then
                if k < 404 then
                  if k == 403 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 404 then (0, 1, 6, [.R, .R, .L, .D, .R])
                  else if k == 405 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 407 then
                  if k == 406 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 408 then
                    if k == 407 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 408 then (0, 1, 6, [.R, .R, .L, .D, .R])
                    else if k == 409 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 414 then
                if k < 411 then
                  if k == 410 then (0, 1, 6, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 412 then
                    if k == 411 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 412 then (0, 1, 6, [.R, .R, .L, .D, .R])
                    else if k == 413 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 416 then
                  if k == 414 then (0, 1, 6, [.R, .R, .L, .D, .R])
                  else if k == 415 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 417 then
                    if k == 416 then (1, 2, 10, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 417 then (1, 2, 7, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 418 then (1, 2, 13, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 449 then
          if k < 433 then
            if k < 425 then
              if k < 421 then
                if k == 419 then (1, 2, 3, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                else if k == 420 then (1, 2, 10, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 422 then
                  if k == 421 then (1, 2, 7, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 423 then
                    if k == 422 then (1, 2, 13, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 423 then (1, 2, 3, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 424 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 428 then
                if k < 426 then
                  if k == 425 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 426 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 427 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 430 then
                  if k == 428 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                  else if k == 429 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 431 then
                    if k == 430 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 431 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 432 then (1, 2, 10, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 440 then
              if k < 436 then
                if k < 434 then
                  if k == 433 then (1, 2, 7, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 434 then (1, 2, 13, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 435 then (1, 2, 3, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 437 then
                  if k == 436 then (1, 2, 10, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 438 then
                    if k == 437 then (1, 2, 7, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 438 then (1, 2, 13, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 439 then (1, 2, 3, [.U, .U, .D, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 444 then
                if k < 441 then
                  if k == 440 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 442 then
                    if k == 441 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 442 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 443 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 446 then
                  if k == 444 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                  else if k == 445 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 447 then
                    if k == 446 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 447 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                    else if k == 448 then (1, 2, 3, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 464 then
            if k < 456 then
              if k < 452 then
                if k < 450 then
                  if k == 449 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 450 then (1, 2, 7, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R])
                  else if k == 451 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 453 then
                  if k == 452 then (1, 2, 3, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 454 then
                    if k == 453 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 454 then (1, 2, 7, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R])
                    else if k == 455 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 459 then
                if k < 457 then
                  if k == 456 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 457 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                  else if k == 458 then (1, 2, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 461 then
                  if k == 459 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                  else if k == 460 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 462 then
                    if k == 461 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 462 then (1, 2, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 463 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 471 then
              if k < 467 then
                if k < 465 then
                  if k == 464 then (1, 2, 3, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 465 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                  else if k == 466 then (1, 2, 7, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 468 then
                  if k == 467 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 469 then
                    if k == 468 then (1, 2, 3, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 469 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 470 then (1, 2, 7, [.R, .U, .D, .D, .R, .R, .L, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 475 then
                if k < 472 then
                  if k == 471 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 473 then
                    if k == 472 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 473 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 474 then (1, 2, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 477 then
                  if k == 475 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                  else if k == 476 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 478 then
                    if k == 477 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 478 then (1, 2, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 479 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
def lookupSh2_3Raw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 63 then
    if k < 31 then
      if k < 15 then
        if k < 7 then
          if k < 3 then
            if k < 1 then
              if k == 0 then (1, 3, 7, [.R, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 1 then (0, 1, 7, [.R, .R])
              else if k == 2 then (1, 3, 10, [.R, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 4 then
              if k == 3 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 5 then
                if k == 4 then (1, 3, 3, [.R, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 5 then (0, 1, 7, [.R, .R])
                else if k == 6 then (1, 3, 13, [.R, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 10 then
            if k < 8 then
              if k == 7 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k == 8 then (1, 3, 1, [.R, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
              else if k == 9 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 12 then
              if k == 10 then (1, 3, 2, [.R, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
              else if k == 11 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 13 then
                if k == 12 then (1, 3, 11, [.R, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 13 then (0, 1, 7, [.R, .R])
                else if k == 14 then (1, 3, 6, [.R, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 22 then
          if k < 18 then
            if k < 16 then
              if k == 15 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k == 16 then (1, 3, 7, [.R, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
              else if k == 17 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 19 then
              if k == 18 then (1, 3, 10, [.R, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 20 then
                if k == 19 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 20 then (1, 3, 3, [.R, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 21 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
        else
          if k < 26 then
            if k < 23 then
              if k == 22 then (1, 3, 13, [.R, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 24 then
                if k == 23 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 24 then (1, 3, 1, [.R, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
                else if k == 25 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 28 then
              if k == 26 then (1, 3, 2, [.R, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
              else if k == 27 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 29 then
                if k == 28 then (1, 3, 11, [.R, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 29 then (0, 1, 7, [.R, .R])
                else if k == 30 then (1, 3, 6, [.R, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 46 then
        if k < 38 then
          if k < 34 then
            if k < 32 then
              if k == 31 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k == 32 then (0, 1, 7, [.R, .R, .L])
              else if k == 33 then (1, 3, 7, [.R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 35 then
              if k == 34 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 36 then
                if k == 35 then (1, 3, 10, [.R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 36 then (0, 1, 7, [.R, .R, .L])
                else if k == 37 then (1, 3, 3, [.R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 41 then
            if k < 39 then
              if k == 38 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 39 then (1, 3, 13, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
              else if k == 40 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 43 then
              if k == 41 then (1, 3, 1, [.R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
              else if k == 42 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 44 then
                if k == 43 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 44 then (0, 1, 7, [.R, .R, .L])
                else if k == 45 then (1, 3, 11, [.R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 54 then
          if k < 49 then
            if k < 47 then
              if k == 46 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 47 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
              else if k == 48 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 51 then
              if k == 49 then (1, 3, 7, [.R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
              else if k == 50 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 52 then
                if k == 51 then (1, 3, 10, [.R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 52 then (0, 1, 7, [.R, .R, .L])
                else if k == 53 then (1, 3, 3, [.R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 58 then
            if k < 55 then
              if k == 54 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 56 then
                if k == 55 then (1, 3, 13, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 56 then (0, 1, 7, [.R, .R, .L])
                else if k == 57 then (1, 3, 1, [.R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 60 then
              if k == 58 then (0, 1, 7, [.R, .R, .L])
              else if k == 59 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 61 then
                if k == 60 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 61 then (1, 3, 11, [.R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 62 then (0, 1, 7, [.R, .R, .L]) else (0, 0, 0, [])
  else
    if k < 127 then
      if k < 110 then
        if k < 102 then
          if k < 98 then
            if k < 96 then
              if k == 63 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 96 then (1, 3, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U])
              else if k == 97 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 99 then
              if k == 98 then (1, 3, 2, [.U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 100 then
                if k == 99 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 100 then (1, 3, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 101 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 105 then
            if k < 103 then
              if k == 102 then (1, 3, 6, [.U, .R, .R, .L, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 103 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L])
              else if k == 104 then (1, 3, 7, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 107 then
              if k == 105 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
              else if k == 106 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 108 then
                if k == 107 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 108 then (1, 3, 3, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 109 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 118 then
          if k < 113 then
            if k < 111 then
              if k == 110 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 111 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L])
              else if k == 112 then (1, 3, 1, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 115 then
              if k == 113 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
              else if k == 114 then (1, 3, 2, [.U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 116 then
                if k == 115 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 116 then (1, 3, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 117 then (1, 2, 10, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 122 then
            if k < 119 then
              if k == 118 then (1, 3, 6, [.U, .R, .R, .L, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 120 then
                if k == 119 then (1, 2, 13, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 120 then (1, 3, 7, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 121 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 124 then
              if k == 122 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L])
              else if k == 123 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 125 then
                if k == 124 then (1, 3, 3, [.U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 125 then (1, 2, 2, [.U, .U, .R, .R, .L, .L, .D, .R, .R, .L])
                else if k == 126 then (1, 2, 11, [.U, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 463 then
        if k < 454 then
          if k < 450 then
            if k < 448 then
              if k == 127 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 448 then (1, 3, 2, [.R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L])
              else if k == 449 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 451 then
              if k == 450 then (1, 3, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 452 then
                if k == 451 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 452 then (1, 3, 6, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 453 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 458 then
            if k < 455 then
              if k == 454 then (1, 3, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 456 then
                if k == 455 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 456 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L])
                else if k == 457 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 460 then
              if k == 458 then (1, 3, 7, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L])
              else if k == 459 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 461 then
                if k == 460 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 461 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                else if k == 462 then (1, 3, 3, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 471 then
          if k < 466 then
            if k < 464 then
              if k == 463 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k == 464 then (1, 3, 2, [.R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L])
              else if k == 465 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 468 then
              if k == 466 then (1, 3, 1, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U])
              else if k == 467 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 469 then
                if k == 468 then (1, 3, 6, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 469 then (1, 2, 13, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                else if k == 470 then (1, 3, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 475 then
            if k < 472 then
              if k == 471 then (1, 2, 10, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 473 then
                if k == 472 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 473 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                else if k == 474 then (1, 3, 7, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 477 then
              if k == 475 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
              else if k == 476 then (1, 2, 11, [.R, .D, .R, .R, .L, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 478 then
                if k == 477 then (1, 2, 6, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 478 then (1, 3, 3, [.R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L])
                else if k == 479 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
def lookupEnd3_s0 (k : Nat) : List CMove :=
  if k < 8196 then
    if k < 7685 then
      if k < 7202 then
        if k < 3616 then
          if k == 3584 then [.R, .R, .U, .U, .D, .D, .R, .R]
          else if k == 3585 then [.R, .R, .U, .U, .D, .D, .R] else []
        else
          if k < 7168 then
            if k == 3616 then [.R, .R, .U, .D, .R, .L, .U] else []
          else
            if k < 7169 then
              if k == 7168 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .D, .R] else []
            else
              if k == 7169 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U]
              else if k == 7200 then [.R, .R, .U, .U, .D, .R, .U, .D, .D, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7266 then
          if k < 7233 then
            if k == 7202 then [.R, .R, .U, .U, .D, .R, .U, .D, .D, .R, .L, .U, .R, .R] else []
          else
            if k == 7233 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .R]
            else if k == 7235 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .R] else []
        else
          if k < 7680 then
            if k == 7266 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R]
            else if k == 7267 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k < 7681 then
              if k == 7680 then [.R, .R, .U, .U, .U, .D, .R, .D, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 7681 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R]
              else if k == 7684 then [.R, .R, .U, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
    else
      if k < 7748 then
        if k < 7717 then
          if k < 7712 then
            if k == 7685 then [.R, .R, .U, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R] else []
          else
            if k == 7712 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7714 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R] else []
        else
          if k < 7719 then
            if k == 7717 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
          else
            if k < 7745 then
              if k == 7719 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
            else
              if k == 7745 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R]
              else if k == 7747 then [.R, .R, .U, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7779 then
          if k < 7750 then
            if k == 7748 then [.R, .R, .U, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 7750 then [.R, .R, .U, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7778 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R] else []
        else
          if k < 7783 then
            if k == 7779 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R]
            else if k == 7782 then [.R, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 8192 then
              if k == 7783 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
            else
              if k == 8192 then [.R, .R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R]
              else if k == 8193 then [.R, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
  else
    if k < 8257 then
      if k < 8224 then
        if k < 8202 then
          if k == 8196 then [.R, .R, .U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R]
          else if k == 8197 then [.R, .R, .U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R] else []
        else
          if k < 8203 then
            if k == 8202 then [.R, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
          else
            if k < 8206 then
              if k == 8203 then [.R, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R] else []
            else
              if k == 8206 then [.R, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R]
              else if k == 8207 then [.R, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R] else []
      else
        if k < 8231 then
          if k < 8226 then
            if k == 8224 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .R] else []
          else
            if k == 8226 then [.R, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R]
            else if k == 8229 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
        else
          if k < 8234 then
            if k == 8231 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R]
            else if k == 8232 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
          else
            if k < 8237 then
              if k == 8234 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
            else
              if k == 8237 then [.R, .R, .U, .D, .R, .U, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R]
              else if k == 8239 then [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
    else
      if k < 8270 then
        if k < 8262 then
          if k < 8259 then
            if k == 8257 then [.R, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 8259 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R, .R]
            else if k == 8260 then [.R, .R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
        else
          if k < 8265 then
            if k == 8262 then [.R, .R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 8267 then
              if k == 8265 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
            else
              if k == 8267 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R, .R]
              else if k == 8268 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 8295 then
          if k < 8290 then
            if k == 8270 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R] else []
          else
            if k < 8291 then
              if k == 8290 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
            else
              if k == 8291 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R]
              else if k == 8294 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 8297 then
            if k == 8295 then [.R, .R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R]
            else if k == 8296 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
          else
            if k < 8300 then
              if k == 8297 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R] else []
            else
              if k == 8300 then [.R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .R, .R]
              else if k == 8301 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
def lookupEnd3_s1 (k : Nat) : List CMove :=
  if k < 8196 then
    if k < 7685 then
      if k < 7203 then
        if k < 3617 then
          if k == 3584 then [.R, .U, .U, .D, .D, .R, .R, .R]
          else if k == 3585 then [.R, .U, .U, .D, .D, .R, .R] else []
        else
          if k < 7168 then
            if k == 3617 then [.R, .U, .D, .R, .L, .U] else []
          else
            if k < 7169 then
              if k == 7168 then [.R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .D, .R, .R] else []
            else
              if k == 7169 then [.R, .U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .D, .R]
              else if k == 7201 then [.R, .U, .U, .D, .R, .U, .D, .D, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7266 then
          if k < 7232 then
            if k == 7203 then [.R, .U, .U, .D, .R, .U, .D, .D, .R, .L, .U, .R, .R] else []
          else
            if k == 7232 then [.R, .U, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R, .R, .L, .R]
            else if k == 7234 then [.R, .U, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R, .R, .R] else []
        else
          if k < 7680 then
            if k == 7266 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .R]
            else if k == 7267 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
          else
            if k < 7681 then
              if k == 7680 then [.R, .U, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
            else
              if k == 7681 then [.R, .U, .U, .U, .D, .R, .D, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R]
              else if k == 7684 then [.R, .U, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R] else []
    else
      if k < 7749 then
        if k < 7716 then
          if k < 7713 then
            if k == 7685 then [.R, .U, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
          else
            if k == 7713 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7715 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R] else []
        else
          if k < 7718 then
            if k == 7716 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R] else []
          else
            if k < 7744 then
              if k == 7718 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 7744 then [.R, .U, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R]
              else if k == 7746 then [.R, .U, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7779 then
          if k < 7751 then
            if k == 7749 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 7751 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7778 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
        else
          if k < 7783 then
            if k == 7779 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R]
            else if k == 7782 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 8192 then
              if k == 7783 then [.R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k == 8192 then [.R, .U, .U, .D, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R]
              else if k == 8193 then [.R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R] else []
  else
    if k < 8256 then
      if k < 8225 then
        if k < 8202 then
          if k == 8196 then [.R, .U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R]
          else if k == 8197 then [.R, .U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 8203 then
            if k == 8202 then [.R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 8206 then
              if k == 8203 then [.R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
            else
              if k == 8206 then [.R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
              else if k == 8207 then [.R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
      else
        if k < 8230 then
          if k < 8227 then
            if k == 8225 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .R] else []
          else
            if k == 8227 then [.R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R]
            else if k == 8228 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R] else []
        else
          if k < 8235 then
            if k == 8230 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R]
            else if k == 8233 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
          else
            if k < 8236 then
              if k == 8235 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
            else
              if k == 8236 then [.R, .U, .D, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R]
              else if k == 8238 then [.R, .U, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
    else
      if k < 8271 then
        if k < 8263 then
          if k < 8258 then
            if k == 8256 then [.R, .U, .U, .D, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 8258 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R, .R]
            else if k == 8261 then [.R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .L, .R] else []
        else
          if k < 8264 then
            if k == 8263 then [.R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 8266 then
              if k == 8264 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R] else []
            else
              if k == 8266 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R]
              else if k == 8269 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 8295 then
          if k < 8290 then
            if k == 8271 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R] else []
          else
            if k < 8291 then
              if k == 8290 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
            else
              if k == 8291 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R]
              else if k == 8294 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 8297 then
            if k == 8295 then [.R, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R]
            else if k == 8296 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 8300 then
              if k == 8297 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
            else
              if k == 8300 then [.R, .U, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
              else if k == 8301 then [.R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .R, .R] else []
def lookupEnd3_s2 (k : Nat) : List CMove :=
  if k < 7684 then
    if k < 7202 then
      if k < 3616 then
        if k == 3584 then [.U, .U, .R, .R, .L, .L, .U, .U]
        else if k == 3585 then [.U, .U, .R, .L, .U, .D, .R] else []
      else
        if k < 7168 then
          if k == 3616 then [.U, .U, .R, .R, .L, .L, .U] else []
        else
          if k < 7169 then
            if k == 7168 then [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .D, .L, .U] else []
          else
            if k == 7169 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .D, .R, .U, .U, .U]
            else if k == 7200 then [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .D, .R] else []
    else
      if k < 7266 then
        if k < 7233 then
          if k == 7202 then [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .U] else []
        else
          if k == 7233 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .D, .R, .U, .U]
          else if k == 7235 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
      else
        if k < 7267 then
          if k == 7266 then [.U, .U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .U] else []
        else
          if k < 7680 then
            if k == 7267 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
          else
            if k == 7680 then [.U, .U, .U, .U, .R, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 7681 then [.U, .U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
  else
    if k < 7745 then
      if k < 7712 then
        if k == 7684 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .R]
        else if k == 7685 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7714 then
          if k == 7712 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 7717 then
            if k == 7714 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R] else []
          else
            if k == 7717 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7719 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R, .R] else []
    else
      if k < 7750 then
        if k < 7747 then
          if k == 7745 then [.U, .U, .U, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
        else
          if k == 7747 then [.U, .U, .U, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R]
          else if k == 7748 then [.U, .U, .U, .U, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
      else
        if k < 7779 then
          if k == 7750 then [.U, .U, .U, .U, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R]
          else if k == 7778 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 7782 then
            if k == 7779 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k == 7782 then [.U, .U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R]
            else if k == 7783 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
def lookupEnd3_s3 (k : Nat) : List CMove :=
  if k < 8197 then
    if k < 7687 then
      if k < 7201 then
        if k < 3617 then
          if k == 3584 then [.U, .R, .R, .L, .L, .U, .U, .U]
          else if k == 3616 then [.U, .R, .R, .L, .L, .U, .U] else []
        else
          if k < 7168 then
            if k == 3617 then [.U, .R, .L, .U, .D, .R] else []
          else
            if k < 7170 then
              if k == 7168 then [.U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .D, .L, .U, .U] else []
            else
              if k == 7170 then [.U, .R, .R, .L, .L, .U, .R, .L, .U, .D, .R, .U, .U, .D, .U]
              else if k == 7200 then [.U, .R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .D, .L, .U] else []
      else
        if k < 7265 then
          if k < 7234 then
            if k == 7201 then [.U, .R, .R, .L, .U, .R, .L, .L, .U, .D, .R, .U, .U, .U] else []
          else
            if k == 7234 then [.U, .R, .R, .L, .L, .U, .R, .L, .U, .D, .R, .U, .U, .U]
            else if k == 7235 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U, .U] else []
        else
          if k < 7680 then
            if k == 7265 then [.U, .R, .R, .L, .U, .R, .L, .L, .U, .D, .R, .U, .U]
            else if k == 7267 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
          else
            if k < 7682 then
              if k == 7680 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 7682 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R]
              else if k == 7685 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R] else []
    else
      if k < 7750 then
        if k < 7716 then
          if k < 7712 then
            if k == 7687 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
          else
            if k == 7712 then [.U, .U, .U, .R, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 7713 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 7717 then
            if k == 7716 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
          else
            if k < 7746 then
              if k == 7717 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R] else []
            else
              if k == 7746 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .R]
              else if k == 7747 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
      else
        if k < 7779 then
          if k < 7751 then
            if k == 7750 then [.U, .U, .U, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R] else []
          else
            if k == 7751 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R]
            else if k == 7777 then [.U, .U, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 7782 then
            if k == 7779 then [.U, .U, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R]
            else if k == 7780 then [.U, .U, .U, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k < 8192 then
              if k == 7782 then [.U, .U, .U, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 8192 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .L, .L, .U, .R, .R, .R]
              else if k == 8194 then [.U, .U, .U, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
  else
    if k < 8258 then
      if k < 8224 then
        if k < 8200 then
          if k == 8197 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R]
          else if k == 8199 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 8202 then
            if k == 8200 then [.U, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k < 8205 then
              if k == 8202 then [.U, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 8205 then [.U, .U, .D, .R, .U, .D, .R, .L, .U, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .R]
              else if k == 8207 then [.U, .U, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 8229 then
          if k < 8225 then
            if k == 8224 then [.U, .U, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
          else
            if k == 8225 then [.U, .U, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R]
            else if k == 8228 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 8235 then
            if k == 8229 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R]
            else if k == 8234 then [.U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R, .R] else []
          else
            if k < 8238 then
              if k == 8235 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
            else
              if k == 8238 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .L, .R]
              else if k == 8239 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
    else
      if k < 8269 then
        if k < 8263 then
          if k < 8259 then
            if k == 8258 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R] else []
          else
            if k == 8259 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
            else if k == 8262 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
        else
          if k < 8264 then
            if k == 8263 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 8265 then
              if k == 8264 then [.U, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
            else
              if k == 8265 then [.U, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R]
              else if k == 8268 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
      else
        if k < 8294 then
          if k < 8289 then
            if k == 8269 then [.U, .U, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 8291 then
              if k == 8289 then [.U, .U, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
            else
              if k == 8291 then [.U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R, .R]
              else if k == 8292 then [.U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L, .R] else []
        else
          if k < 8299 then
            if k == 8294 then [.U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R, .R]
            else if k == 8297 then [.U, .U, .D, .R, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R] else []
          else
            if k < 8300 then
              if k == 8299 then [.U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 8300 then [.U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R]
              else if k == 8302 then [.U, .U, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
def lookupEnd3_s4 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7233 then
      if k < 7171 then
        if k == 3616 then [.R, .R, .U, .D, .R, .L, .D, .R]
        else if k == 7170 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
      else
        if k < 7200 then
          if k == 7171 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R] else []
        else
          if k == 7200 then [.R, .R, .U, .D, .D, .R, .U, .U, .D, .R, .L, .U, .R, .R, .L, .R]
          else if k == 7202 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R] else []
    else
      if k < 7265 then
        if k < 7235 then
          if k == 7233 then [.R, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R] else []
        else
          if k == 7235 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .L, .D, .R]
          else if k == 7264 then [.R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
      else
        if k < 7682 then
          if k == 7265 then [.R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R] else []
        else
          if k < 7683 then
            if k == 7682 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
          else
            if k == 7683 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R]
            else if k == 7686 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R] else []
  else
    if k < 7747 then
      if k < 7714 then
        if k == 7687 then [.R, .R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .U, .R, .L, .U, .R, .R, .R]
        else if k == 7712 then [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
      else
        if k < 7717 then
          if k == 7714 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
        else
          if k < 7719 then
            if k == 7717 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .L, .D, .R] else []
          else
            if k == 7719 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R]
            else if k == 7745 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .D, .R] else []
    else
      if k < 7776 then
        if k < 7748 then
          if k == 7747 then [.R, .R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .L, .D, .R] else []
        else
          if k == 7748 then [.R, .R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .D, .R]
          else if k == 7750 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
      else
        if k < 7777 then
          if k == 7776 then [.R, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
        else
          if k < 7780 then
            if k == 7777 then [.R, .R, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R] else []
          else
            if k == 7780 then [.R, .R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R]
            else if k == 7781 then [.R, .R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R] else []
def lookupEnd3_s5 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7171 then
        if k == 3617 then [.R, .U, .D, .R, .L, .D, .R]
        else if k == 7170 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
      else
        if k < 7201 then
          if k == 7171 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
        else
          if k == 7201 then [.R, .U, .D, .D, .R, .U, .U, .D, .R, .L, .U, .R, .R, .L, .R]
          else if k == 7203 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R] else []
    else
      if k < 7265 then
        if k < 7234 then
          if k == 7232 then [.R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R] else []
        else
          if k == 7234 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R]
          else if k == 7264 then [.R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7682 then
          if k == 7265 then [.R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 7683 then
            if k == 7682 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
          else
            if k == 7683 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R]
            else if k == 7686 then [.R, .U, .U, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
  else
    if k < 7746 then
      if k < 7715 then
        if k == 7687 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R]
        else if k == 7713 then [.R, .U, .D, .D, .R, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
      else
        if k < 7716 then
          if k == 7715 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
        else
          if k < 7718 then
            if k == 7716 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R] else []
          else
            if k == 7718 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R]
            else if k == 7744 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R] else []
    else
      if k < 7776 then
        if k < 7749 then
          if k == 7746 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
        else
          if k == 7749 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .D, .R]
          else if k == 7751 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
      else
        if k < 7777 then
          if k == 7776 then [.R, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R, .R] else []
        else
          if k < 7780 then
            if k == 7777 then [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 7780 then [.R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R, .R]
            else if k == 7781 then [.R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R] else []
def lookupEnd3_s6 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7233 then
      if k < 7171 then
        if k == 3616 then [.U, .U, .R, .R, .L, .L, .D, .R]
        else if k == 7170 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
      else
        if k < 7200 then
          if k == 7171 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
        else
          if k == 7200 then [.U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R]
          else if k == 7202 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R] else []
    else
      if k < 7265 then
        if k < 7235 then
          if k == 7233 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R] else []
        else
          if k == 7235 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R]
          else if k == 7264 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
      else
        if k < 7682 then
          if k == 7265 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7683 then
            if k == 7682 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
          else
            if k == 7683 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R]
            else if k == 7686 then [.U, .U, .D, .R, .U, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R] else []
  else
    if k < 7747 then
      if k < 7714 then
        if k == 7687 then [.U, .U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R]
        else if k == 7712 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
      else
        if k < 7717 then
          if k == 7714 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R] else []
        else
          if k < 7719 then
            if k == 7717 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 7719 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R]
            else if k == 7745 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R] else []
    else
      if k < 7776 then
        if k < 7748 then
          if k == 7747 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
        else
          if k == 7748 then [.U, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R]
          else if k == 7750 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7777 then
          if k == 7776 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
        else
          if k < 7780 then
            if k == 7777 then [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R, .R] else []
          else
            if k == 7780 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 7781 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R, .R, .R] else []
def lookupEnd3_s7 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7170 then
        if k == 3584 then [.U, .U, .D, .R, .R, .L, .L, .D, .R]
        else if k == 7168 then [.U, .U, .D, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
      else
        if k < 7202 then
          if k == 7170 then [.U, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R] else []
        else
          if k == 7202 then [.U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R]
          else if k == 7203 then [.U, .U, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
    else
      if k < 7267 then
        if k < 7233 then
          if k == 7232 then [.U, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
        else
          if k == 7233 then [.U, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R]
          else if k == 7265 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R] else []
      else
        if k < 7680 then
          if k == 7267 then [.U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
        else
          if k < 7682 then
            if k == 7680 then [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
          else
            if k == 7682 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R]
            else if k == 7685 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R] else []
  else
    if k < 7745 then
      if k < 7715 then
        if k == 7687 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R]
        else if k == 7714 then [.U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R, .R] else []
      else
        if k < 7718 then
          if k == 7715 then [.U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
        else
          if k < 7719 then
            if k == 7718 then [.U, .D, .R, .U, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R] else []
          else
            if k == 7719 then [.U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R]
            else if k == 7744 then [.U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
    else
      if k < 7777 then
        if k < 7748 then
          if k == 7745 then [.U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R, .R] else []
        else
          if k == 7748 then [.U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R, .R, .R]
          else if k == 7749 then [.U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .L, .U, .R, .R, .R] else []
      else
        if k < 7779 then
          if k == 7777 then [.U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R] else []
        else
          if k < 7780 then
            if k == 7779 then [.U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
          else
            if k == 7780 then [.U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .R]
            else if k == 7782 then [.U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
def lookupEnd3_s8 (k : Nat) : List CMove :=
  if k < 7686 then
    if k < 7232 then
      if k < 7171 then
        if k == 3585 then [.R, .R, .U, .U, .D, .D, .L, .U]
        else if k == 7169 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .D, .R, .U, .U, .D, .U] else []
      else
        if k < 7202 then
          if k == 7171 then [.R, .R, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U, .D, .U] else []
        else
          if k == 7202 then [.R, .R, .R, .L, .U, .R, .U, .U, .D, .D, .L, .U, .D, .L, .U]
          else if k == 7203 then [.R, .R, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U, .U] else []
    else
      if k < 7266 then
        if k < 7233 then
          if k == 7232 then [.R, .R, .R, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U, .U] else []
        else
          if k == 7233 then [.R, .R, .R, .U, .R, .L, .U, .D, .L, .U, .U, .D, .D, .L, .U]
          else if k == 7264 then [.R, .R, .R, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
      else
        if k < 7681 then
          if k == 7266 then [.R, .R, .R, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U] else []
        else
          if k < 7683 then
            if k == 7681 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R, .R] else []
          else
            if k == 7683 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .U, .R]
            else if k == 7684 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
  else
    if k < 7745 then
      if k < 7715 then
        if k == 7686 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R]
        else if k == 7714 then [.R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R] else []
      else
        if k < 7718 then
          if k == 7715 then [.R, .U, .R, .U, .U, .D, .R, .D, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
        else
          if k < 7719 then
            if k == 7718 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k == 7719 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R]
            else if k == 7744 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
    else
      if k < 7776 then
        if k < 7748 then
          if k == 7745 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R] else []
        else
          if k == 7748 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R]
          else if k == 7749 then [.R, .U, .R, .U, .U, .D, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7778 then
          if k == 7776 then [.R, .U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.R, .U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
          else
            if k == 7781 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R]
            else if k == 7783 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
def lookupEnd3_s9 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7170 then
        if k == 3584 then [.R, .R, .L, .U, .U, .D, .D, .L, .U]
        else if k == 7168 then [.R, .R, .L, .L, .U, .R, .R, .L, .U, .U, .D, .D, .R, .U, .U, .D, .U] else []
      else
        if k < 7202 then
          if k == 7170 then [.R, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U, .D, .U] else []
        else
          if k == 7202 then [.R, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U, .U]
          else if k == 7203 then [.R, .R, .L, .U, .R, .U, .U, .D, .D, .L, .U, .D, .L, .U] else []
    else
      if k < 7267 then
        if k < 7233 then
          if k == 7232 then [.R, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U, .D, .D, .L, .U] else []
        else
          if k == 7233 then [.R, .R, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U, .U]
          else if k == 7265 then [.R, .R, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
      else
        if k < 7680 then
          if k == 7267 then [.R, .R, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U] else []
        else
          if k < 7682 then
            if k == 7680 then [.U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R] else []
          else
            if k == 7682 then [.U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R]
            else if k == 7685 then [.U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
  else
    if k < 7745 then
      if k < 7715 then
        if k == 7687 then [.U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R]
        else if k == 7714 then [.U, .R, .U, .U, .D, .R, .D, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7718 then
          if k == 7715 then [.U, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R] else []
        else
          if k < 7719 then
            if k == 7718 then [.U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
          else
            if k == 7719 then [.U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R]
            else if k == 7744 then [.U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
    else
      if k < 7777 then
        if k < 7748 then
          if k == 7745 then [.U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
        else
          if k == 7748 then [.U, .R, .U, .U, .D, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R]
          else if k == 7749 then [.U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7779 then
          if k == 7777 then [.U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7780 then
            if k == 7779 then [.U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
          else
            if k == 7780 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 7782 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R] else []
def lookupEnd3_s10 (k : Nat) : List CMove :=
  if k < 7686 then
    if k < 7232 then
      if k < 7171 then
        if k == 3585 then [.U, .U, .R, .L, .U, .D, .L, .U]
        else if k == 7169 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .D, .R, .U, .U, .D, .U] else []
      else
        if k < 7202 then
          if k == 7171 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U] else []
        else
          if k == 7202 then [.U, .U, .R, .R, .L, .L, .U, .R, .U, .U, .D, .D, .L, .L, .U]
          else if k == 7203 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U] else []
    else
      if k < 7266 then
        if k < 7233 then
          if k == 7232 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U] else []
        else
          if k == 7233 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .D, .L, .U]
          else if k == 7264 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U] else []
      else
        if k < 7681 then
          if k == 7266 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
        else
          if k < 7683 then
            if k == 7681 then [.U, .U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .D, .L, .L, .U, .R, .R, .R, .R] else []
          else
            if k == 7683 then [.U, .U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .D, .L, .L, .U, .R, .R, .R]
            else if k == 7684 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R, .R] else []
  else
    if k < 7745 then
      if k < 7715 then
        if k == 7686 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R]
        else if k == 7714 then [.U, .U, .U, .R, .U, .U, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R, .R, .R, .R] else []
      else
        if k < 7718 then
          if k == 7715 then [.U, .U, .U, .R, .U, .U, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7719 then
            if k == 7718 then [.U, .U, .U, .R, .U, .D, .D, .R, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R] else []
          else
            if k == 7719 then [.U, .U, .R, .U, .U, .U, .D, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R]
            else if k == 7744 then [.U, .U, .U, .U, .R, .D, .D, .R, .R, .L, .L, .U, .R, .L, .L, .L, .U, .R, .R, .R] else []
    else
      if k < 7776 then
        if k < 7748 then
          if k == 7745 then [.U, .U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .L, .L, .L, .D, .R, .R] else []
        else
          if k == 7748 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R, .R]
          else if k == 7749 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7778 then
          if k == 7776 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R] else []
          else
            if k == 7781 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R, .R]
            else if k == 7783 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R] else []
def lookupEnd3_s11 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7171 then
        if k == 3617 then [.U, .R, .L, .U, .D, .L, .U]
        else if k == 7170 then [.U, .R, .R, .L, .L, .U, .R, .U, .U, .D, .D, .L, .U, .D, .L, .U] else []
      else
        if k < 7201 then
          if k == 7171 then [.U, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U, .U] else []
        else
          if k == 7201 then [.U, .R, .L, .L, .U, .R, .R, .L, .U, .D, .R, .U, .U, .D, .U]
          else if k == 7203 then [.U, .R, .L, .L, .U, .R, .R, .U, .U, .D, .D, .L, .U, .U] else []
    else
      if k < 7265 then
        if k < 7234 then
          if k == 7232 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
        else
          if k == 7234 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U]
          else if k == 7264 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U] else []
      else
        if k < 7682 then
          if k == 7265 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .D, .L, .U] else []
        else
          if k < 7683 then
            if k == 7682 then [.U, .U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R, .R, .R, .R] else []
          else
            if k == 7683 then [.U, .U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R, .R, .R]
            else if k == 7686 then [.U, .U, .U, .D, .R, .U, .D, .D, .R, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R] else []
  else
    if k < 7746 then
      if k < 7715 then
        if k == 7687 then [.U, .U, .U, .R, .U, .U, .D, .D, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
        else if k == 7713 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .D, .L, .L, .U, .R, .R, .R, .R] else []
      else
        if k < 7716 then
          if k == 7715 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .D, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 7718 then
            if k == 7716 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R, .R] else []
          else
            if k == 7718 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R]
            else if k == 7744 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R, .R] else []
    else
      if k < 7776 then
        if k < 7749 then
          if k == 7746 then [.U, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .L, .L, .L, .U, .R, .R] else []
        else
          if k == 7749 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .L, .U, .R]
          else if k == 7751 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .L, .U] else []
      else
        if k < 7777 then
          if k == 7776 then [.U, .U, .U, .R, .D, .D, .R, .R, .L, .L, .U, .R, .L, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 7780 then
            if k == 7777 then [.U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .L, .L, .L, .D, .R, .R] else []
          else
            if k == 7780 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R, .R]
            else if k == 7781 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R] else []
def lookupEnd3_s12 (k : Nat) : List CMove :=
  if k < 7684 then
    if k < 7201 then
      if k < 3617 then
        if k == 3585 then [.R, .D, .R, .U, .U, .D, .R, .L, .U]
        else if k == 3616 then [.R, .D, .R, .U, .U, .D, .R, .R, .R] else []
      else
        if k < 7169 then
          if k == 3617 then [.R, .D, .R, .U, .U, .D, .R, .R] else []
        else
          if k < 7171 then
            if k == 7169 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R] else []
          else
            if k == 7171 then [.R, .U, .R, .U, .D, .D, .D, .R, .U, .U, .D, .R, .L, .U, .R, .R]
            else if k == 7200 then [.R, .U, .R, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
    else
      if k < 7264 then
        if k < 7234 then
          if k == 7201 then [.R, .U, .R, .U, .D, .R, .U, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
        else
          if k == 7234 then [.R, .U, .R, .U, .D, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
          else if k == 7235 then [.R, .U, .R, .U, .D, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
      else
        if k < 7266 then
          if k == 7264 then [.R, .U, .R, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
        else
          if k < 7681 then
            if k == 7266 then [.R, .U, .R, .U, .D, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
          else
            if k == 7681 then [.R, .U, .R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R]
            else if k == 7683 then [.R, .U, .R, .U, .D, .D, .D, .R, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
  else
    if k < 7746 then
      if k < 7712 then
        if k == 7684 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R]
        else if k == 7686 then [.R, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
      else
        if k < 7713 then
          if k == 7712 then [.R, .U, .R, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
        else
          if k < 7716 then
            if k == 7713 then [.R, .U, .R, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
          else
            if k == 7716 then [.R, .U, .R, .U, .D, .R, .D, .D, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R]
            else if k == 7717 then [.R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R] else []
    else
      if k < 7751 then
        if k < 7747 then
          if k == 7746 then [.R, .U, .R, .U, .D, .R, .U, .R, .R, .L, .L, .D, .L, .D, .D, .R, .U, .R, .R, .R] else []
        else
          if k == 7747 then [.R, .U, .R, .U, .D, .D, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .L, .R]
          else if k == 7750 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
      else
        if k < 7778 then
          if k == 7751 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R]
          else if k == 7776 then [.R, .U, .R, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.R, .U, .R, .U, .D, .R, .U, .R, .R, .L, .L, .D, .L, .D, .R, .R, .L, .D, .R] else []
          else
            if k == 7781 then [.R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R]
            else if k == 7783 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
def lookupEnd3_s13 (k : Nat) : List CMove :=
  if k < 7684 then
    if k < 7201 then
      if k < 3617 then
        if k == 3585 then [.U, .L, .U, .R, .R, .L, .U, .U, .U]
        else if k == 3616 then [.U, .L, .U, .R, .R, .L, .U, .D, .R] else []
      else
        if k < 7169 then
          if k == 3617 then [.U, .L, .U, .R, .R, .L, .U, .U] else []
        else
          if k < 7171 then
            if k == 7169 then [.U, .R, .U, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
          else
            if k == 7171 then [.U, .R, .U, .R, .L, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U]
            else if k == 7200 then [.U, .R, .U, .R, .R, .L, .L, .U, .R, .L, .U, .D, .L, .U, .D, .L, .U] else []
    else
      if k < 7264 then
        if k < 7234 then
          if k == 7201 then [.U, .R, .U, .R, .L, .U, .R, .L, .U, .D, .L, .L, .D, .R, .U, .U] else []
        else
          if k == 7234 then [.U, .R, .U, .R, .L, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U, .U]
          else if k == 7235 then [.U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .U, .D, .L, .U] else []
      else
        if k < 7266 then
          if k == 7264 then [.U, .R, .U, .R, .L, .L, .L, .U, .R, .R, .L, .U, .D, .R, .U, .U] else []
        else
          if k < 7681 then
            if k == 7266 then [.U, .R, .U, .R, .L, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
          else
            if k == 7681 then [.U, .U, .U, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R]
            else if k == 7683 then [.U, .U, .U, .R, .U, .U, .D, .R, .R, .L, .L, .D, .L, .L, .D, .R, .R, .L, .D, .R] else []
  else
    if k < 7746 then
      if k < 7712 then
        if k == 7684 then [.U, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .L, .D, .R]
        else if k == 7686 then [.U, .U, .D, .R, .U, .U, .U, .R, .L, .L, .D, .R, .D, .R, .L, .L, .L, .U, .R, .R] else []
      else
        if k < 7713 then
          if k == 7712 then [.U, .U, .D, .R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R, .R] else []
        else
          if k < 7716 then
            if k == 7713 then [.U, .U, .D, .R, .U, .U, .U, .R, .R, .L, .L, .D, .R, .L, .L, .L, .D, .R, .R, .R] else []
          else
            if k == 7716 then [.U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .L, .U, .R, .L, .L, .L, .U, .R, .R, .R]
            else if k == 7717 then [.U, .R, .U, .U, .U, .D, .R, .L, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
    else
      if k < 7751 then
        if k < 7747 then
          if k == 7746 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .L, .U, .R] else []
        else
          if k == 7747 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .L, .U]
          else if k == 7750 then [.U, .U, .D, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
      else
        if k < 7778 then
          if k == 7751 then [.U, .U, .U, .R, .D, .D, .L, .U, .R, .R, .L, .U, .L, .L, .U, .R, .R, .R]
          else if k == 7776 then [.U, .U, .D, .R, .U, .R, .R, .L, .L, .U, .U, .R, .L, .L, .L, .D, .R, .R, .R, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.U, .U, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .L, .D, .R] else []
          else
            if k == 7781 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R, .R]
            else if k == 7783 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
def lookupEnd3_s14 (k : Nat) : List CMove :=
  if k < 8207 then
    if k < 7749 then
      if k < 7715 then
        if k < 7685 then
          if k == 7680 then [.R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R]
          else if k == 7682 then [.R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R] else []
        else
          if k < 7687 then
            if k == 7685 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
          else
            if k == 7687 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R]
            else if k == 7714 then [.R, .U, .U, .D, .R, .D, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7719 then
          if k == 7715 then [.R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R]
          else if k == 7718 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 7744 then
            if k == 7719 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 7745 then
              if k == 7744 then [.R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
            else
              if k == 7745 then [.R, .U, .U, .D, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 7748 then [.R, .U, .U, .D, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R] else []
    else
      if k < 8192 then
        if k < 7779 then
          if k == 7749 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R]
          else if k == 7777 then [.R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7780 then
            if k == 7779 then [.R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R] else []
          else
            if k == 7780 then [.R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 7782 then [.R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R] else []
      else
        if k < 8199 then
          if k < 8194 then
            if k == 8192 then [.R, .U, .U, .D, .D, .R, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 8194 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .L, .L, .U, .R]
            else if k == 8197 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 8200 then
            if k == 8199 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
          else
            if k < 8202 then
              if k == 8200 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k == 8202 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R]
              else if k == 8205 then [.R, .U, .U, .D, .R, .D, .D, .R, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
  else
    if k < 8261 then
      if k < 8232 then
        if k < 8227 then
          if k == 8207 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R]
          else if k == 8226 then [.R, .U, .U, .R, .R, .L, .L, .D, .R, .D, .D, .R, .R, .L, .L, .U, .R, .L, .U, .R, .R, .R] else []
        else
          if k < 8230 then
            if k == 8227 then [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .R] else []
          else
            if k == 8230 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .L, .R]
            else if k == 8231 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
      else
        if k < 8237 then
          if k < 8233 then
            if k == 8232 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
          else
            if k == 8233 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R]
            else if k == 8236 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 8256 then
            if k == 8237 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8257 then
              if k == 8256 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .L, .R] else []
            else
              if k == 8257 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
              else if k == 8260 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R, .R] else []
    else
      if k < 8291 then
        if k < 8267 then
          if k == 8261 then [.R, .U, .U, .D, .R, .U, .R, .R, .L, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R, .R]
          else if k == 8266 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .L, .R] else []
        else
          if k < 8270 then
            if k == 8267 then [.R, .U, .U, .U, .D, .R, .R, .L, .D, .R, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8271 then
              if k == 8270 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R, .R] else []
            else
              if k == 8271 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 8289 then [.R, .U, .R, .U, .R, .R, .L, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 8297 then
          if k < 8292 then
            if k == 8291 then [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .L, .U, .R, .R, .L, .R] else []
          else
            if k == 8292 then [.R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R, .R]
            else if k == 8294 then [.R, .U, .U, .R, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .R, .L, .L, .U, .R, .R] else []
        else
          if k < 8299 then
            if k == 8297 then [.R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R, .R] else []
          else
            if k < 8300 then
              if k == 8299 then [.R, .U, .U, .R, .R, .L, .D, .R, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k == 8300 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .L, .L, .U, .R, .R]
              else if k == 8302 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .L, .L, .U, .R] else []
def lookupEq2Raw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 119 then
    if k < 59 then
      if k < 29 then
        if k < 14 then
          if k < 6 then
            if k < 2 then
              if k == 0 then (1, 1, 9, [.R, .R, .U])
              else if k == 1 then (1, 1, 3, [.R, .R, .U, .D, .R]) else (0, 0, 0, [])
            else
              if k < 3 then
                if k == 2 then (1, 1, 9, [.R, .R, .U]) else (0, 0, 0, [])
              else
                if k < 4 then
                  if k == 3 then (1, 1, 3, [.R, .R, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 4 then (1, 1, 1, [.R, .R, .U, .U, .D])
                  else if k == 5 then (1, 1, 5, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
          else
            if k < 9 then
              if k < 7 then
                if k == 6 then (1, 1, 1, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
              else
                if k == 7 then (1, 1, 5, [.R, .R, .U, .U, .D])
                else if k == 8 then (1, 1, 9, [.R, .R, .U]) else (0, 0, 0, [])
            else
              if k < 11 then
                if k == 9 then (1, 1, 3, [.R, .R, .U, .D, .R])
                else if k == 10 then (1, 1, 9, [.R, .R, .U]) else (0, 0, 0, [])
              else
                if k < 12 then
                  if k == 11 then (1, 1, 3, [.R, .R, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 12 then (1, 1, 1, [.R, .R, .U, .U, .D])
                  else if k == 13 then (1, 1, 5, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
        else
          if k < 21 then
            if k < 17 then
              if k < 15 then
                if k == 14 then (1, 1, 1, [.R, .R, .U, .U, .D]) else (0, 0, 0, [])
              else
                if k == 15 then (1, 1, 5, [.R, .R, .U, .U, .D])
                else if k == 16 then (1, 1, 3, [.R, .U, .D, .R]) else (0, 0, 0, [])
            else
              if k < 18 then
                if k == 17 then (1, 1, 7, [.R, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 19 then
                  if k == 18 then (1, 1, 3, [.R, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 19 then (1, 1, 7, [.R, .U, .D, .R])
                  else if k == 20 then (1, 1, 5, [.R, .U, .U, .D]) else (0, 0, 0, [])
          else
            if k < 24 then
              if k < 22 then
                if k == 21 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 22 then (1, 1, 5, [.R, .U, .U, .D])
                else if k == 23 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 26 then
                if k == 24 then (1, 1, 3, [.R, .U, .D, .R])
                else if k == 25 then (1, 1, 7, [.R, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 27 then
                  if k == 26 then (1, 1, 3, [.R, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 27 then (1, 1, 7, [.R, .U, .D, .R])
                  else if k == 28 then (1, 1, 5, [.R, .U, .U, .D]) else (0, 0, 0, [])
      else
        if k < 43 then
          if k < 35 then
            if k < 31 then
              if k == 29 then (1, 1, 1, [.R, .U, .D, .R, .L, .U])
              else if k == 30 then (1, 1, 5, [.R, .U, .U, .D]) else (0, 0, 0, [])
            else
              if k < 32 then
                if k == 31 then (1, 1, 1, [.R, .U, .D, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 33 then
                  if k == 32 then (1, 1, 7, [.U, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 33 then (1, 1, 3, [.U, .U, .R, .R, .L])
                  else if k == 34 then (1, 1, 7, [.U, .U, .R]) else (0, 0, 0, [])
          else
            if k < 38 then
              if k < 36 then
                if k == 35 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 36 then (1, 1, 1, [.U, .U, .R, .L, .U])
                else if k == 37 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 40 then
                if k == 38 then (1, 1, 1, [.U, .U, .R, .L, .U])
                else if k == 39 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 41 then
                  if k == 40 then (1, 1, 7, [.U, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 41 then (1, 1, 3, [.U, .U, .R, .R, .L])
                  else if k == 42 then (1, 1, 7, [.U, .U, .R]) else (0, 0, 0, [])
        else
          if k < 50 then
            if k < 46 then
              if k < 44 then
                if k == 43 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 44 then (1, 1, 1, [.U, .U, .R, .L, .U])
                else if k == 45 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 47 then
                if k == 46 then (1, 1, 1, [.U, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 48 then
                  if k == 47 then (1, 1, 11, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 48 then (1, 1, 1, [.U, .R, .L, .U])
                  else if k == 49 then (1, 1, 11, [.U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 54 then
              if k < 51 then
                if k == 50 then (1, 1, 1, [.U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 52 then
                  if k == 51 then (1, 1, 11, [.U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 52 then (1, 1, 9, [.U, .R, .L, .U])
                  else if k == 53 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
            else
              if k < 56 then
                if k == 54 then (1, 1, 9, [.U, .R, .L, .U])
                else if k == 55 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 57 then
                  if k == 56 then (1, 1, 1, [.U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 57 then (1, 1, 11, [.U, .R, .R, .L])
                  else if k == 58 then (1, 1, 1, [.U, .R, .L, .U]) else (0, 0, 0, [])
    else
      if k < 88 then
        if k < 73 then
          if k < 65 then
            if k < 61 then
              if k == 59 then (1, 1, 11, [.U, .R, .R, .L])
              else if k == 60 then (1, 1, 9, [.U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 62 then
                if k == 61 then (1, 1, 3, [.U, .R, .L, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 63 then
                  if k == 62 then (1, 1, 9, [.U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 63 then (1, 1, 3, [.U, .R, .L, .U, .D, .R])
                  else if k == 64 then (1, 1, 10, [.R, .R, .D, .R]) else (0, 0, 0, [])
          else
            if k < 68 then
              if k < 66 then
                if k == 65 then (1, 1, 13, [.R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 66 then (1, 1, 10, [.R, .R, .D, .R])
                else if k == 67 then (1, 1, 13, [.R, .R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 70 then
                if k == 68 then (1, 1, 2, [.R, .R, .U, .D, .D, .R])
                else if k == 69 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 71 then
                  if k == 70 then (1, 1, 2, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 71 then (1, 1, 6, [.R, .R, .U, .D, .D, .R])
                  else if k == 72 then (1, 1, 10, [.R, .R, .D, .R]) else (0, 0, 0, [])
        else
          if k < 80 then
            if k < 76 then
              if k < 74 then
                if k == 73 then (1, 1, 13, [.R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 74 then (1, 1, 10, [.R, .R, .D, .R])
                else if k == 75 then (1, 1, 13, [.R, .R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 77 then
                if k == 76 then (1, 1, 2, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 78 then
                  if k == 77 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 78 then (1, 1, 2, [.R, .R, .U, .D, .D, .R])
                  else if k == 79 then (1, 1, 6, [.R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
          else
            if k < 83 then
              if k < 81 then
                if k == 80 then (1, 1, 13, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 81 then (1, 1, 10, [.R, .R, .L, .D, .R])
                else if k == 82 then (1, 1, 13, [.R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 85 then
                if k == 83 then (1, 1, 10, [.R, .R, .L, .D, .R])
                else if k == 84 then (1, 1, 6, [.R, .U, .D, .D, .R]) else (0, 0, 0, [])
              else
                if k < 86 then
                  if k == 85 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 86 then (1, 1, 6, [.R, .U, .D, .D, .R])
                  else if k == 87 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
      else
        if k < 103 then
          if k < 95 then
            if k < 91 then
              if k < 89 then
                if k == 88 then (1, 1, 13, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 89 then (1, 1, 10, [.R, .R, .L, .D, .R])
                else if k == 90 then (1, 1, 13, [.R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 92 then
                if k == 91 then (1, 1, 10, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 93 then
                  if k == 92 then (1, 1, 6, [.R, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 93 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R])
                  else if k == 94 then (1, 1, 6, [.R, .U, .D, .D, .R]) else (0, 0, 0, [])
          else
            if k < 98 then
              if k < 96 then
                if k == 95 then (1, 1, 2, [.R, .U, .D, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 96 then (2, 2, 6, [.U, .R, .U, .U, .L, .D, .R, .R])
                else if k == 97 then (2, 2, 5, [.U, .R, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
            else
              if k < 100 then
                if k == 98 then (2, 2, 2, [.U, .R, .U, .U, .R, .L, .L, .D, .R, .R])
                else if k == 99 then (2, 2, 1, [.U, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 101 then
                  if k == 100 then (1, 1, 2, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 101 then (1, 1, 6, [.U, .U, .R, .L, .D, .R])
                  else if k == 102 then (1, 1, 2, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 110 then
            if k < 106 then
              if k < 104 then
                if k == 103 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 104 then (2, 2, 13, [.U, .R, .U, .U, .L, .D, .R, .R])
                else if k == 105 then (2, 2, 3, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 107 then
                if k == 106 then (2, 2, 10, [.U, .R, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 108 then
                  if k == 107 then (2, 2, 7, [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 108 then (1, 1, 2, [.U, .U, .R, .L, .D, .R])
                  else if k == 109 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 114 then
              if k < 111 then
                if k == 110 then (1, 1, 2, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 112 then
                  if k == 111 then (1, 1, 6, [.U, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 112 then (1, 1, 2, [.U, .R, .L, .D, .R])
                  else if k == 113 then (1, 1, 6, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 116 then
                if k == 114 then (1, 1, 2, [.U, .R, .L, .D, .R])
                else if k == 115 then (1, 1, 6, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 117 then
                  if k == 116 then (1, 1, 10, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 117 then (1, 1, 13, [.U, .R, .L, .D, .R])
                  else if k == 118 then (1, 1, 10, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
  else
    if k < 179 then
      if k < 148 then
        if k < 133 then
          if k < 125 then
            if k < 121 then
              if k == 119 then (1, 1, 13, [.U, .R, .L, .D, .R])
              else if k == 120 then (1, 1, 2, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 122 then
                if k == 121 then (1, 1, 6, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 123 then
                  if k == 122 then (1, 1, 2, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 123 then (1, 1, 6, [.U, .R, .L, .D, .R])
                  else if k == 124 then (1, 1, 10, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 128 then
              if k < 126 then
                if k == 125 then (1, 1, 13, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 126 then (1, 1, 10, [.U, .R, .L, .D, .R])
                else if k == 127 then (1, 1, 13, [.U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 130 then
                if k == 128 then (2, 2, 8, [.R, .U, .R, .R, .D, .L, .U, .U])
                else if k == 129 then (1, 1, 0, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 131 then
                  if k == 130 then (2, 2, 12, [.R, .U, .R, .R, .D, .L, .U, .U]) else (0, 0, 0, [])
                else
                  if k == 131 then (1, 1, 0, [.R, .R, .U, .D, .L, .U])
                  else if k == 132 then (2, 2, 11, [.R, .U, .R, .U, .D, .D, .R, .U, .R]) else (0, 0, 0, [])
        else
          if k < 140 then
            if k < 136 then
              if k < 134 then
                if k == 133 then (1, 1, 8, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 134 then (2, 2, 1, [.R, .U, .R, .R, .L, .U, .D, .D, .R, .U, .U])
                else if k == 135 then (1, 1, 8, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 137 then
                if k == 136 then (2, 2, 0, [.R, .U, .R, .R, .U, .D, .D, .L, .U, .U]) else (0, 0, 0, [])
              else
                if k < 138 then
                  if k == 137 then (1, 1, 0, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 138 then (2, 2, 4, [.R, .U, .R, .R, .U, .D, .D, .L, .U, .U])
                  else if k == 139 then (1, 1, 0, [.R, .R, .U, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 143 then
              if k < 141 then
                if k == 140 then (2, 2, 3, [.R, .U, .R, .U, .D, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k == 141 then (1, 1, 8, [.R, .R, .U, .D, .L, .U])
                else if k == 142 then (2, 2, 9, [.R, .U, .R, .R, .L, .U, .D, .D, .R, .U, .U]) else (0, 0, 0, [])
            else
              if k < 145 then
                if k == 143 then (1, 1, 8, [.R, .R, .U, .D, .L, .U])
                else if k == 144 then (1, 1, 0, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 146 then
                  if k == 145 then (1, 1, 4, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 146 then (1, 1, 0, [.R, .U, .D, .L, .U])
                  else if k == 147 then (1, 1, 4, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
      else
        if k < 163 then
          if k < 155 then
            if k < 151 then
              if k < 149 then
                if k == 148 then (1, 1, 8, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 149 then (1, 1, 12, [.R, .U, .D, .L, .U])
                else if k == 150 then (1, 1, 8, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 152 then
                if k == 151 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 153 then
                  if k == 152 then (1, 1, 0, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 153 then (1, 1, 4, [.R, .U, .D, .L, .U])
                  else if k == 154 then (1, 1, 0, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
          else
            if k < 158 then
              if k < 156 then
                if k == 155 then (1, 1, 4, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k == 156 then (1, 1, 8, [.R, .U, .D, .L, .U])
                else if k == 157 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 160 then
                if k == 158 then (1, 1, 8, [.R, .U, .D, .L, .U])
                else if k == 159 then (1, 1, 12, [.R, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 161 then
                  if k == 160 then (1, 1, 4, [.U, .U, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 161 then (1, 1, 0, [.U, .U, .R, .L, .L, .U])
                  else if k == 162 then (1, 1, 4, [.U, .U, .L, .U]) else (0, 0, 0, [])
        else
          if k < 170 then
            if k < 166 then
              if k < 164 then
                if k == 163 then (1, 1, 0, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k == 164 then (1, 1, 12, [.U, .U, .L, .U])
                else if k == 165 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 167 then
                if k == 166 then (1, 1, 12, [.U, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 168 then
                  if k == 167 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 168 then (1, 1, 4, [.U, .U, .L, .U])
                  else if k == 169 then (1, 1, 0, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 174 then
              if k < 171 then
                if k == 170 then (1, 1, 4, [.U, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 172 then
                  if k == 171 then (1, 1, 0, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 172 then (1, 1, 12, [.U, .U, .L, .U])
                  else if k == 173 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 176 then
                if k == 174 then (1, 1, 12, [.U, .U, .L, .U])
                else if k == 175 then (1, 1, 8, [.U, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 177 then
                  if k == 176 then (1, 1, 12, [.U, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 177 then (1, 1, 8, [.U, .R, .L, .L, .U])
                  else if k == 178 then (1, 1, 12, [.U, .L, .U]) else (0, 0, 0, [])
    else
      if k < 209 then
        if k < 193 then
          if k < 185 then
            if k < 181 then
              if k == 179 then (1, 1, 8, [.U, .R, .L, .L, .U])
              else if k == 180 then (1, 1, 4, [.U, .U, .D, .L, .U]) else (0, 0, 0, [])
            else
              if k < 182 then
                if k == 181 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 183 then
                  if k == 182 then (1, 1, 4, [.U, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 183 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U])
                  else if k == 184 then (1, 1, 12, [.U, .L, .U]) else (0, 0, 0, [])
          else
            if k < 188 then
              if k < 186 then
                if k == 185 then (1, 1, 8, [.U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k == 186 then (1, 1, 12, [.U, .L, .U])
                else if k == 187 then (1, 1, 8, [.U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 190 then
                if k == 188 then (1, 1, 4, [.U, .U, .D, .L, .U])
                else if k == 189 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U]) else (0, 0, 0, [])
              else
                if k < 191 then
                  if k == 190 then (1, 1, 4, [.U, .U, .D, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 191 then (1, 1, 0, [.U, .R, .L, .U, .D, .L, .U])
                  else if k == 192 then (1, 1, 5, [.R, .D, .R, .U, .U]) else (0, 0, 0, [])
        else
          if k < 200 then
            if k < 196 then
              if k < 194 then
                if k == 193 then (1, 1, 1, [.R, .D, .R, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 194 then (1, 1, 5, [.R, .D, .R, .U, .U])
                else if k == 195 then (1, 1, 1, [.R, .D, .R, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 197 then
                if k == 196 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 198 then
                  if k == 197 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 198 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R])
                  else if k == 199 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
          else
            if k < 204 then
              if k < 201 then
                if k == 200 then (1, 1, 5, [.R, .D, .R, .U, .U]) else (0, 0, 0, [])
              else
                if k < 202 then
                  if k == 201 then (1, 1, 1, [.R, .D, .R, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 202 then (1, 1, 5, [.R, .D, .R, .U, .U])
                  else if k == 203 then (1, 1, 1, [.R, .D, .R, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 206 then
                if k == 204 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R])
                else if k == 205 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 207 then
                  if k == 206 then (1, 1, 3, [.R, .D, .R, .U, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 207 then (1, 1, 7, [.R, .D, .R, .U, .U, .D, .R])
                  else if k == 208 then (1, 1, 11, [.U, .L, .U, .R, .R]) else (0, 0, 0, [])
      else
        if k < 224 then
          if k < 216 then
            if k < 212 then
              if k < 210 then
                if k == 209 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 210 then (1, 1, 11, [.U, .L, .U, .R, .R])
                else if k == 211 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 213 then
                if k == 212 then (1, 1, 3, [.U, .L, .U, .R, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 214 then
                  if k == 213 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 214 then (1, 1, 3, [.U, .L, .U, .R, .U, .D, .R])
                  else if k == 215 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 219 then
              if k < 217 then
                if k == 216 then (1, 1, 11, [.U, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k == 217 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U])
                else if k == 218 then (1, 1, 11, [.U, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 221 then
                if k == 219 then (1, 1, 1, [.U, .L, .U, .R, .R, .L, .U])
                else if k == 220 then (1, 1, 3, [.U, .L, .U, .R, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 222 then
                  if k == 221 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 222 then (1, 1, 3, [.U, .L, .U, .R, .U, .D, .R])
                  else if k == 223 then (1, 1, 9, [.U, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
        else
          if k < 231 then
            if k < 227 then
              if k < 225 then
                if k == 224 then (2, 2, 9, [.R, .D, .R, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k == 225 then (2, 2, 10, [.R, .U, .D, .R, .D, .R, .R, .L])
                else if k == 226 then (2, 2, 3, [.R, .U, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 228 then
                if k == 227 then (2, 2, 13, [.R, .U, .D, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 229 then
                  if k == 228 then (2, 2, 6, [.R, .U, .D, .D, .R, .U, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 229 then (2, 2, 5, [.R, .U, .D, .D, .R, .R, .L, .U, .U])
                  else if k == 230 then (2, 2, 2, [.R, .U, .D, .D, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 235 then
              if k < 232 then
                if k == 231 then (2, 2, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 233 then
                  if k == 232 then (2, 2, 1, [.R, .U, .D, .R, .D, .R, .L, .U, .U]) else (0, 0, 0, [])
                else
                  if k == 233 then (2, 2, 2, [.R, .U, .D, .R, .U, .D, .D, .R, .R, .L])
                  else if k == 234 then (2, 2, 5, [.R, .U, .D, .R, .D, .R, .L, .U, .U]) else (0, 0, 0, [])
            else
              if k < 237 then
                if k == 235 then (2, 2, 6, [.R, .U, .D, .R, .U, .D, .D, .R, .R, .L])
                else if k == 236 then (2, 2, 13, [.R, .U, .D, .D, .R, .U, .D, .R]) else (0, 0, 0, [])
              else
                if k < 238 then
                  if k == 237 then (2, 2, 3, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 238 then (2, 2, 10, [.R, .U, .D, .D, .R, .U, .R, .L, .D, .R])
                  else if k == 239 then (2, 2, 7, [.R, .U, .D, .D, .R, .U, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
def lookupSh1_2FastRaw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 287 then
    if k < 63 then
      if k < 31 then
        if k < 15 then
          if k < 7 then
            if k < 3 then
              if k < 1 then
                if k == 0 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 1 then (0, 1, 7, [.R, .R])
                else if k == 2 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 4 then
                if k == 3 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 5 then
                  if k == 4 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 5 then (0, 1, 7, [.R, .R])
                  else if k == 6 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 10 then
              if k < 8 then
                if k == 7 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 8 then (0, 1, 3, [.R, .R])
                else if k == 9 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 12 then
                if k == 10 then (0, 1, 3, [.R, .R])
                else if k == 11 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 13 then
                  if k == 12 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 13 then (0, 1, 7, [.R, .R])
                  else if k == 14 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
        else
          if k < 22 then
            if k < 18 then
              if k < 16 then
                if k == 15 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 16 then (0, 1, 3, [.R, .R])
                else if k == 17 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 19 then
                if k == 18 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 20 then
                  if k == 19 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 20 then (0, 1, 3, [.R, .R])
                  else if k == 21 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 26 then
              if k < 23 then
                if k == 22 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 24 then
                  if k == 23 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 24 then (0, 1, 3, [.R, .R])
                  else if k == 25 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 28 then
                if k == 26 then (0, 1, 3, [.R, .R])
                else if k == 27 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 29 then
                  if k == 28 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 29 then (0, 1, 7, [.R, .R])
                  else if k == 30 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
      else
        if k < 46 then
          if k < 38 then
            if k < 34 then
              if k < 32 then
                if k == 31 then (0, 1, 7, [.R, .R]) else (0, 0, 0, [])
              else
                if k == 32 then (0, 1, 7, [.R])
                else if k == 33 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 35 then
                if k == 34 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k < 36 then
                  if k == 35 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 36 then (0, 1, 7, [.R])
                  else if k == 37 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 41 then
              if k < 39 then
                if k == 38 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k == 39 then (0, 1, 3, [.R, .R, .L])
                else if k == 40 then (0, 1, 7, [.R]) else (0, 0, 0, [])
            else
              if k < 43 then
                if k == 41 then (0, 1, 3, [.R, .R, .L])
                else if k == 42 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k < 44 then
                  if k == 43 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 44 then (0, 1, 7, [.R])
                  else if k == 45 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 54 then
            if k < 49 then
              if k < 47 then
                if k == 46 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k == 47 then (0, 1, 3, [.R, .R, .L])
                else if k == 48 then (0, 1, 7, [.R]) else (0, 0, 0, [])
            else
              if k < 51 then
                if k == 49 then (0, 1, 3, [.R, .R, .L])
                else if k == 50 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k < 52 then
                  if k == 51 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 52 then (0, 1, 7, [.R])
                  else if k == 53 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 58 then
              if k < 55 then
                if k == 54 then (0, 1, 7, [.R]) else (0, 0, 0, [])
              else
                if k < 56 then
                  if k == 55 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 56 then (0, 1, 7, [.R])
                  else if k == 57 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 60 then
                if k == 58 then (0, 1, 7, [.R])
                else if k == 59 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 61 then
                  if k == 60 then (0, 1, 7, [.R]) else (0, 0, 0, [])
                else
                  if k == 61 then (0, 1, 3, [.R, .R, .L])
                  else if k == 62 then (0, 1, 7, [.R]) else (0, 0, 0, [])
    else
      if k < 126 then
        if k < 110 then
          if k < 102 then
            if k < 98 then
              if k < 96 then
                if k == 63 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 96 then (1, 2, 7, [.U, .R, .L, .U, .R])
                else if k == 97 then (2, 3, 6, [.U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 99 then
                if k == 98 then (1, 2, 3, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 100 then
                  if k == 99 then (2, 3, 5, [.U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
                else
                  if k == 100 then (1, 2, 7, [.U, .R, .L, .U, .R])
                  else if k == 101 then (2, 3, 2, [.U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 105 then
              if k < 103 then
                if k == 102 then (1, 2, 3, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 103 then (2, 3, 1, [.U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                else if k == 104 then (1, 2, 1, [.U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 107 then
                if k == 105 then (1, 2, 2, [.U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 106 then (1, 2, 11, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 108 then
                  if k == 107 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 108 then (1, 2, 1, [.U, .R, .L, .U, .R, .L, .U])
                  else if k == 109 then (1, 2, 2, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 117 then
            if k < 113 then
              if k < 111 then
                if k == 110 then (1, 2, 11, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 111 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 112 then (1, 2, 7, [.U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 114 then
                if k == 113 then (2, 3, 13, [.U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 115 then
                  if k == 114 then (1, 2, 3, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 115 then (2, 3, 3, [.U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 116 then (1, 2, 7, [.U, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 121 then
              if k < 118 then
                if k == 117 then (2, 3, 10, [.U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 119 then
                  if k == 118 then (1, 2, 3, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 119 then (2, 3, 7, [.U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 120 then (1, 2, 1, [.U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 123 then
                if k == 121 then (1, 2, 2, [.U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 122 then (1, 2, 11, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 124 then
                  if k == 123 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 124 then (1, 2, 1, [.U, .R, .L, .U, .R, .L, .U])
                  else if k == 125 then (1, 2, 2, [.U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 270 then
          if k < 261 then
            if k < 257 then
              if k < 127 then
                if k == 126 then (1, 2, 11, [.U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 127 then (1, 2, 6, [.U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 256 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
            else
              if k < 258 then
                if k == 257 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 259 then
                  if k == 258 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
                else
                  if k == 259 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 260 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
          else
            if k < 265 then
              if k < 262 then
                if k == 261 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 263 then
                  if k == 262 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
                else
                  if k == 263 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 264 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
            else
              if k < 267 then
                if k == 265 then (0, 1, 1, [.R, .R, .L, .U])
                else if k == 266 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
              else
                if k < 268 then
                  if k == 267 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 268 then (0, 1, 5, [.R, .U])
                  else if k == 269 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
        else
          if k < 278 then
            if k < 273 then
              if k < 271 then
                if k == 270 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
              else
                if k == 271 then (0, 1, 1, [.R, .R, .L, .U])
                else if k == 272 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
            else
              if k < 275 then
                if k == 273 then (0, 1, 1, [.R, .R, .L, .U])
                else if k == 274 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
              else
                if k < 276 then
                  if k == 275 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 276 then (0, 1, 5, [.R, .U])
                  else if k == 277 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 282 then
              if k < 279 then
                if k == 278 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
              else
                if k < 280 then
                  if k == 279 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 280 then (0, 1, 5, [.R, .U])
                  else if k == 281 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 284 then
                if k == 282 then (0, 1, 5, [.R, .U])
                else if k == 283 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 285 then
                  if k == 284 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
                else
                  if k == 285 then (0, 1, 1, [.R, .R, .L, .U])
                  else if k == 286 then (0, 1, 5, [.R, .U]) else (0, 0, 0, [])
  else
    if k < 383 then
      if k < 318 then
        if k < 302 then
          if k < 294 then
            if k < 290 then
              if k < 288 then
                if k == 287 then (0, 1, 1, [.R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 288 then (0, 1, 1, [.R, .L, .U])
                else if k == 289 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 291 then
                if k == 290 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 292 then
                  if k == 291 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 292 then (0, 1, 1, [.R, .L, .U])
                  else if k == 293 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 297 then
              if k < 295 then
                if k == 294 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 295 then (0, 1, 11, [.R, .R, .L])
                else if k == 296 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 299 then
                if k == 297 then (0, 1, 11, [.R, .R, .L])
                else if k == 298 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 300 then
                  if k == 299 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 300 then (0, 1, 1, [.R, .L, .U])
                  else if k == 301 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 309 then
            if k < 305 then
              if k < 303 then
                if k == 302 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 303 then (0, 1, 11, [.R, .R, .L])
                else if k == 304 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 306 then
                if k == 305 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 307 then
                  if k == 306 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 307 then (0, 1, 11, [.R, .R, .L])
                  else if k == 308 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 313 then
              if k < 310 then
                if k == 309 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 311 then
                  if k == 310 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 311 then (0, 1, 11, [.R, .R, .L])
                  else if k == 312 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 315 then
                if k == 313 then (0, 1, 11, [.R, .R, .L])
                else if k == 314 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 316 then
                  if k == 315 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 316 then (0, 1, 1, [.R, .L, .U])
                  else if k == 317 then (0, 1, 11, [.R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 366 then
          if k < 357 then
            if k < 353 then
              if k < 319 then
                if k == 318 then (0, 1, 1, [.R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 319 then (0, 1, 11, [.R, .R, .L])
                else if k == 352 then (1, 2, 6, [.U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 354 then
                if k == 353 then (1, 2, 5, [.U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 355 then
                  if k == 354 then (1, 2, 2, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 355 then (1, 2, 1, [.U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 356 then (1, 2, 6, [.U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 361 then
              if k < 358 then
                if k == 357 then (1, 2, 5, [.U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 359 then
                  if k == 358 then (1, 2, 2, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 359 then (1, 2, 1, [.U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 360 then (1, 2, 13, [.U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 363 then
                if k == 361 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R])
                else if k == 362 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 364 then
                  if k == 363 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 364 then (1, 2, 13, [.U, .U, .L, .D, .R, .R])
                  else if k == 365 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
        else
          if k < 374 then
            if k < 369 then
              if k < 367 then
                if k == 366 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k == 367 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R])
                else if k == 368 then (1, 2, 6, [.U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 371 then
                if k == 369 then (1, 2, 5, [.U, .R, .L, .L, .U, .R, .U])
                else if k == 370 then (1, 2, 2, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 372 then
                  if k == 371 then (1, 2, 1, [.U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 372 then (1, 2, 6, [.U, .U, .L, .D, .R, .R])
                  else if k == 373 then (1, 2, 5, [.U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
          else
            if k < 378 then
              if k < 375 then
                if k == 374 then (1, 2, 2, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 376 then
                  if k == 375 then (1, 2, 1, [.U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 376 then (1, 2, 13, [.U, .U, .L, .D, .R, .R])
                  else if k == 377 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 380 then
                if k == 378 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R])
                else if k == 379 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 381 then
                  if k == 380 then (1, 2, 13, [.U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 381 then (1, 2, 3, [.U, .U, .D, .R, .L, .L, .U, .R, .R])
                  else if k == 382 then (1, 2, 10, [.U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
    else
      if k < 415 then
        if k < 398 then
          if k < 390 then
            if k < 386 then
              if k < 384 then
                if k == 383 then (1, 2, 7, [.U, .U, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k == 384 then (0, 1, 6, [.R, .D, .R])
                else if k == 385 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 387 then
                if k == 386 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 388 then
                  if k == 387 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 388 then (0, 1, 6, [.R, .D, .R])
                  else if k == 389 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 393 then
              if k < 391 then
                if k == 390 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 391 then (0, 1, 2, [.R, .R, .L, .D, .R])
                else if k == 392 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 395 then
                if k == 393 then (0, 1, 2, [.R, .R, .L, .D, .R])
                else if k == 394 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 396 then
                  if k == 395 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 396 then (0, 1, 6, [.R, .D, .R])
                  else if k == 397 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 406 then
            if k < 401 then
              if k < 399 then
                if k == 398 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 399 then (0, 1, 2, [.R, .R, .L, .D, .R])
                else if k == 400 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 403 then
                if k == 401 then (0, 1, 2, [.R, .R, .L, .D, .R])
                else if k == 402 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 404 then
                  if k == 403 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 404 then (0, 1, 6, [.R, .D, .R])
                  else if k == 405 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 410 then
              if k < 407 then
                if k == 406 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 408 then
                  if k == 407 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 408 then (0, 1, 6, [.R, .D, .R])
                  else if k == 409 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 412 then
                if k == 410 then (0, 1, 6, [.R, .D, .R])
                else if k == 411 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 413 then
                  if k == 412 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 413 then (0, 1, 2, [.R, .R, .L, .D, .R])
                  else if k == 414 then (0, 1, 6, [.R, .D, .R]) else (0, 0, 0, [])
      else
        if k < 431 then
          if k < 422 then
            if k < 418 then
              if k < 416 then
                if k == 415 then (0, 1, 2, [.R, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 416 then (2, 3, 4, [.U, .R, .U, .R, .L, .U, .L, .L, .U, .R, .U])
                else if k == 417 then (1, 2, 7, [.U, .L, .U, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 419 then
                if k == 418 then (2, 3, 5, [.U, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 420 then
                  if k == 419 then (1, 2, 3, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 420 then (2, 3, 0, [.U, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 421 then (1, 2, 7, [.U, .L, .U, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 426 then
              if k < 423 then
                if k == 422 then (2, 3, 1, [.U, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 424 then
                  if k == 423 then (1, 2, 3, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 424 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 425 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 428 then
                if k == 426 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R])
                else if k == 427 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 429 then
                  if k == 428 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 429 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .L, .U])
                  else if k == 430 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
        else
          if k < 439 then
            if k < 434 then
              if k < 432 then
                if k == 431 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 432 then (2, 3, 12, [.U, .R, .U, .R, .L, .U, .L, .L, .U, .R, .U])
                else if k == 433 then (1, 2, 7, [.U, .L, .U, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 436 then
                if k == 434 then (2, 3, 3, [.U, .R, .U, .U, .D, .L, .L, .U, .R, .R, .L, .U, .R, .R])
                else if k == 435 then (1, 2, 3, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 437 then
                  if k == 436 then (2, 3, 8, [.U, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 437 then (1, 2, 7, [.U, .L, .U, .R, .R, .L, .U, .R])
                  else if k == 438 then (2, 3, 7, [.U, .R, .U, .U, .D, .L, .L, .U, .R, .R, .L, .U, .R, .R]) else (0, 0, 0, [])
          else
            if k < 443 then
              if k < 440 then
                if k == 439 then (1, 2, 3, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 441 then
                  if k == 440 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 441 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .L, .U])
                  else if k == 442 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 445 then
                if k == 443 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L])
                else if k == 444 then (1, 2, 2, [.U, .L, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 446 then
                  if k == 445 then (1, 2, 1, [.U, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 446 then (1, 2, 6, [.U, .L, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 447 then (1, 2, 11, [.U, .L, .U, .R, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
def lookupSh1_2ExtraRaw (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 383 then
    if k < 319 then
      if k < 287 then
        if k < 271 then
          if k < 263 then
            if k < 259 then
              if k < 257 then
                if k == 256 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 257 then (2, 3, 7, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R])
                else if k == 258 then (3, 4, 5, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .U]) else (0, 0, 0, [])
            else
              if k < 260 then
                if k == 259 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 261 then
                  if k == 260 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 261 then (2, 3, 3, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 262 then (3, 4, 6, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 266 then
              if k < 264 then
                if k == 263 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 264 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R])
                else if k == 265 then (2, 3, 7, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 268 then
                if k == 266 then (3, 4, 1, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .U])
                else if k == 267 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 269 then
                  if k == 268 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 269 then (2, 3, 3, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 270 then (3, 4, 2, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 278 then
            if k < 274 then
              if k < 272 then
                if k == 271 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 272 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                else if k == 273 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 275 then
                if k == 274 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 276 then
                  if k == 275 then (2, 3, 5, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
                else
                  if k == 276 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 277 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 282 then
              if k < 279 then
                if k == 278 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 280 then
                  if k == 279 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 280 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 281 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 284 then
                if k == 282 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L])
                else if k == 283 then (2, 3, 5, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 285 then
                  if k == 284 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 285 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R])
                  else if k == 286 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 302 then
          if k < 294 then
            if k < 290 then
              if k < 288 then
                if k == 287 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 288 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R])
                else if k == 289 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 291 then
                if k == 290 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 292 then
                  if k == 291 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 292 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 293 then (2, 3, 11, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 297 then
              if k < 295 then
                if k == 294 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 295 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 296 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 299 then
                if k == 297 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                else if k == 298 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 300 then
                  if k == 299 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 300 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 301 then (2, 3, 11, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 310 then
            if k < 305 then
              if k < 303 then
                if k == 302 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 303 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 304 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 307 then
                if k == 305 then (2, 3, 13, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R])
                else if k == 306 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 308 then
                  if k == 307 then (2, 3, 3, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 308 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 309 then (2, 3, 10, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 314 then
              if k < 311 then
                if k == 310 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 312 then
                  if k == 311 then (2, 3, 7, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 312 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 313 then (2, 3, 13, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 316 then
                if k == 314 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L])
                else if k == 315 then (2, 3, 3, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 317 then
                  if k == 316 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 317 then (2, 3, 10, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R])
                  else if k == 318 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 350 then
        if k < 334 then
          if k < 326 then
            if k < 322 then
              if k < 320 then
                if k == 319 then (2, 3, 7, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k == 320 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R])
                else if k == 321 then (2, 3, 7, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 323 then
                if k == 322 then (3, 4, 3, [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 324 then
                  if k == 323 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 324 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 325 then (2, 3, 3, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 329 then
              if k < 327 then
                if k == 326 then (3, 4, 13, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 327 then (1, 1, 3, [.U, .U, .R, .R, .L])
                else if k == 328 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 331 then
                if k == 329 then (2, 3, 7, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R])
                else if k == 330 then (3, 4, 7, [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 332 then
                  if k == 331 then (1, 1, 3, [.U, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 332 then (2, 2, 2, [.U, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 333 then (2, 3, 3, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 341 then
            if k < 337 then
              if k < 335 then
                if k == 334 then (3, 4, 10, [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 335 then (1, 1, 3, [.U, .U, .R, .R, .L])
                else if k == 336 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 338 then
                if k == 337 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 339 then
                  if k == 338 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 339 then (2, 3, 5, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U])
                  else if k == 340 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 345 then
              if k < 342 then
                if k == 341 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 343 then
                  if k == 342 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 343 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 344 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 347 then
                if k == 345 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R])
                else if k == 346 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 348 then
                  if k == 347 then (2, 3, 5, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
                else
                  if k == 348 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 349 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
      else
        if k < 366 then
          if k < 357 then
            if k < 353 then
              if k < 351 then
                if k == 350 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k == 351 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                else if k == 352 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 354 then
                if k == 353 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 355 then
                  if k == 354 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 355 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 356 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 361 then
              if k < 358 then
                if k == 357 then (2, 3, 11, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 359 then
                  if k == 358 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 359 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 360 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 363 then
                if k == 361 then (2, 3, 1, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                else if k == 362 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 364 then
                  if k == 363 then (2, 3, 2, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 364 then (2, 2, 10, [.U, .U, .R, .U, .R, .L, .D, .R])
                  else if k == 365 then (2, 3, 11, [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 374 then
            if k < 369 then
              if k < 367 then
                if k == 366 then (2, 2, 13, [.U, .U, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k == 367 then (2, 3, 6, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                else if k == 368 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 371 then
                if k == 369 then (2, 3, 13, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R])
                else if k == 370 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 372 then
                  if k == 371 then (2, 3, 3, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 372 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 373 then (2, 3, 10, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 378 then
              if k < 375 then
                if k == 374 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 376 then
                  if k == 375 then (2, 3, 7, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 376 then (1, 2, 7, [.U, .U, .R, .L, .U, .R])
                  else if k == 377 then (2, 3, 13, [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 380 then
                if k == 378 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L])
                else if k == 379 then (2, 3, 3, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 381 then
                  if k == 380 then (1, 2, 7, [.U, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 381 then (2, 3, 10, [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R])
                  else if k == 382 then (1, 2, 3, [.U, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
  else
    if k < 1343 then
      if k < 1310 then
        if k < 1294 then
          if k < 1286 then
            if k < 1282 then
              if k < 1280 then
                if k == 383 then (2, 3, 7, [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k == 1280 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                else if k == 1281 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1283 then
                if k == 1282 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 1284 then
                  if k == 1283 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1284 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                  else if k == 1285 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
          else
            if k < 1289 then
              if k < 1287 then
                if k == 1286 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 1287 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1288 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 1291 then
                if k == 1289 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1290 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 1292 then
                  if k == 1291 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1292 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                  else if k == 1293 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
        else
          if k < 1301 then
            if k < 1297 then
              if k < 1295 then
                if k == 1294 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 1295 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1296 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1298 then
                if k == 1297 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 1299 then
                  if k == 1298 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1299 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 1300 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 1305 then
              if k < 1302 then
                if k == 1301 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
              else
                if k < 1303 then
                  if k == 1302 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1303 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                  else if k == 1304 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1307 then
                if k == 1305 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                else if k == 1306 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1308 then
                  if k == 1307 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 1308 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                  else if k == 1309 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
      else
        if k < 1326 then
          if k < 1317 then
            if k < 1313 then
              if k < 1311 then
                if k == 1310 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k == 1311 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                else if k == 1312 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 1314 then
                if k == 1313 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1315 then
                  if k == 1314 then (3, 4, 5, [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .U]) else (0, 0, 0, [])
                else
                  if k == 1315 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 1316 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
          else
            if k < 1321 then
              if k < 1318 then
                if k == 1317 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1319 then
                  if k == 1318 then (3, 4, 6, [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 1319 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 1320 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
            else
              if k < 1323 then
                if k == 1321 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1322 then (3, 4, 1, [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .U]) else (0, 0, 0, [])
              else
                if k < 1324 then
                  if k == 1323 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1324 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R])
                  else if k == 1325 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
        else
          if k < 1334 then
            if k < 1329 then
              if k < 1327 then
                if k == 1326 then (3, 4, 2, [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 1327 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1328 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1331 then
                if k == 1329 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                else if k == 1330 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1332 then
                  if k == 1331 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 1332 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                  else if k == 1333 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
          else
            if k < 1338 then
              if k < 1335 then
                if k == 1334 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1336 then
                  if k == 1335 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 1336 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                  else if k == 1337 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
            else
              if k < 1340 then
                if k == 1338 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R])
                else if k == 1339 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 1341 then
                  if k == 1340 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1341 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                  else if k == 1342 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
    else
      if k < 1375 then
        if k < 1358 then
          if k < 1350 then
            if k < 1346 then
              if k < 1344 then
                if k == 1343 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 1344 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                else if k == 1345 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1347 then
                if k == 1346 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 1348 then
                  if k == 1347 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1348 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                  else if k == 1349 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
          else
            if k < 1353 then
              if k < 1351 then
                if k == 1350 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 1351 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1352 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
            else
              if k < 1355 then
                if k == 1353 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1354 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 1356 then
                  if k == 1355 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1356 then (2, 2, 10, [.U, .U, .L, .U, .R, .R, .D, .R])
                  else if k == 1357 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
        else
          if k < 1366 then
            if k < 1361 then
              if k < 1359 then
                if k == 1358 then (2, 2, 13, [.U, .U, .L, .U, .R, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k == 1359 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R])
                else if k == 1360 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1363 then
                if k == 1361 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                else if k == 1362 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1364 then
                  if k == 1363 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 1364 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                  else if k == 1365 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
          else
            if k < 1370 then
              if k < 1367 then
                if k == 1366 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1368 then
                  if k == 1367 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 1368 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                  else if k == 1369 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
            else
              if k < 1372 then
                if k == 1370 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R])
                else if k == 1371 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 1373 then
                  if k == 1372 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1373 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                  else if k == 1374 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
      else
        if k < 1391 then
          if k < 1382 then
            if k < 1378 then
              if k < 1376 then
                if k == 1375 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k == 1376 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R])
                else if k == 1377 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1379 then
                if k == 1378 then (3, 4, 3, [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1380 then
                  if k == 1379 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1380 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R])
                  else if k == 1381 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
          else
            if k < 1386 then
              if k < 1383 then
                if k == 1382 then (3, 4, 13, [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R]) else (0, 0, 0, [])
              else
                if k < 1384 then
                  if k == 1383 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1384 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R])
                  else if k == 1385 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1388 then
                if k == 1386 then (3, 4, 7, [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R])
                else if k == 1387 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1389 then
                  if k == 1388 then (2, 2, 2, [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 1389 then (1, 2, 3, [.U, .U, .R, .L, .L, .U, .R, .R])
                  else if k == 1390 then (3, 4, 10, [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R]) else (0, 0, 0, [])
        else
          if k < 1399 then
            if k < 1394 then
              if k < 1392 then
                if k == 1391 then (1, 2, 7, [.U, .U, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k == 1392 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R])
                else if k == 1393 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
            else
              if k < 1396 then
                if k == 1394 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R])
                else if k == 1395 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 1397 then
                  if k == 1396 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1397 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                  else if k == 1398 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 1403 then
              if k < 1400 then
                if k == 1399 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 1401 then
                  if k == 1400 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 1401 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U])
                  else if k == 1402 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R]) else (0, 0, 0, [])
            else
              if k < 1405 then
                if k == 1403 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U])
                else if k == 1404 then (1, 2, 6, [.U, .U, .U, .L, .D, .R, .R]) else (0, 0, 0, [])
              else
                if k < 1406 then
                  if k == 1405 then (1, 2, 5, [.U, .U, .R, .L, .L, .U, .R, .U]) else (0, 0, 0, [])
                else
                  if k == 1406 then (1, 2, 2, [.U, .U, .U, .R, .L, .L, .D, .R, .R])
                  else if k == 1407 then (1, 2, 1, [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U]) else (0, 0, 0, [])
def lookupSh2_2_s1 (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 255 then
    if k < 127 then
      if k < 63 then
        if k < 31 then
          if k < 15 then
            if k < 7 then
              if k < 3 then
                if k < 1 then
                  if k == 0 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 1 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 2 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 4 then
                  if k == 3 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 5 then
                    if k == 4 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 5 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 6 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 10 then
                if k < 8 then
                  if k == 7 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 8 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                  else if k == 9 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 12 then
                  if k == 10 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 11 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 13 then
                    if k == 12 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 13 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 14 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
          else
            if k < 22 then
              if k < 18 then
                if k < 16 then
                  if k == 15 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 16 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                  else if k == 17 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 19 then
                  if k == 18 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 20 then
                    if k == 19 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 20 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 21 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 26 then
                if k < 23 then
                  if k == 22 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 24 then
                    if k == 23 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 24 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                    else if k == 25 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 28 then
                  if k == 26 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 27 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 29 then
                    if k == 28 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 29 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 30 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
        else
          if k < 46 then
            if k < 38 then
              if k < 34 then
                if k < 32 then
                  if k == 31 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 32 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                  else if k == 33 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 35 then
                  if k == 34 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 36 then
                    if k == 35 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 36 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 37 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 41 then
                if k < 39 then
                  if k == 38 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 39 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 40 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 43 then
                  if k == 41 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 42 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 44 then
                    if k == 43 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 44 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 45 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 54 then
              if k < 49 then
                if k < 47 then
                  if k == 46 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 47 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 48 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 51 then
                  if k == 49 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 50 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 52 then
                    if k == 51 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 52 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 53 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 58 then
                if k < 55 then
                  if k == 54 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 56 then
                    if k == 55 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 56 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                    else if k == 57 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 60 then
                  if k == 58 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 59 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 61 then
                    if k == 60 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 61 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 62 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
      else
        if k < 94 then
          if k < 78 then
            if k < 70 then
              if k < 66 then
                if k < 64 then
                  if k == 63 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 64 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 65 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 67 then
                  if k == 66 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 68 then
                    if k == 67 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 68 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 69 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 73 then
                if k < 71 then
                  if k == 70 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 71 then (0, 1, 3, [.R, .R, .L])
                  else if k == 72 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 75 then
                  if k == 73 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 74 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 76 then
                    if k == 75 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 76 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 77 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 85 then
              if k < 81 then
                if k < 79 then
                  if k == 78 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 79 then (0, 1, 3, [.R, .R, .L])
                  else if k == 80 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 82 then
                  if k == 81 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 83 then
                    if k == 82 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 83 then (0, 1, 3, [.R, .R, .L])
                    else if k == 84 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 89 then
                if k < 86 then
                  if k == 85 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 87 then
                    if k == 86 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 87 then (0, 1, 3, [.R, .R, .L])
                    else if k == 88 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 91 then
                  if k == 89 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 90 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 92 then
                    if k == 91 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 92 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 93 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 110 then
            if k < 101 then
              if k < 97 then
                if k < 95 then
                  if k == 94 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 95 then (0, 1, 3, [.R, .R, .L])
                  else if k == 96 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 98 then
                  if k == 97 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 99 then
                    if k == 98 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 99 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 100 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 105 then
                if k < 102 then
                  if k == 101 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 103 then
                    if k == 102 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 103 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 104 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 107 then
                  if k == 105 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 106 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 108 then
                    if k == 107 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 108 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 109 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 118 then
              if k < 113 then
                if k < 111 then
                  if k == 110 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 111 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 112 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 115 then
                  if k == 113 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 114 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 116 then
                    if k == 115 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 116 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 117 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 122 then
                if k < 119 then
                  if k == 118 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 120 then
                    if k == 119 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 120 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                    else if k == 121 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 124 then
                  if k == 122 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 123 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 125 then
                    if k == 124 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 125 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 126 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
    else
      if k < 190 then
        if k < 158 then
          if k < 142 then
            if k < 134 then
              if k < 130 then
                if k < 128 then
                  if k == 127 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 128 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                  else if k == 129 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 131 then
                  if k == 130 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 132 then
                    if k == 131 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 132 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 133 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 137 then
                if k < 135 then
                  if k == 134 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 135 then (0, 1, 3, [.R, .R, .L])
                  else if k == 136 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 139 then
                  if k == 137 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 138 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 140 then
                    if k == 139 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 140 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 141 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 149 then
              if k < 145 then
                if k < 143 then
                  if k == 142 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 143 then (0, 1, 3, [.R, .R, .L])
                  else if k == 144 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 146 then
                  if k == 145 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 147 then
                    if k == 146 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 147 then (0, 1, 3, [.R, .R, .L])
                    else if k == 148 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 153 then
                if k < 150 then
                  if k == 149 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 151 then
                    if k == 150 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 151 then (0, 1, 3, [.R, .R, .L])
                    else if k == 152 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 155 then
                  if k == 153 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 154 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 156 then
                    if k == 155 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 156 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 157 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 173 then
            if k < 165 then
              if k < 161 then
                if k < 159 then
                  if k == 158 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 159 then (0, 1, 3, [.R, .R, .L])
                  else if k == 160 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 162 then
                  if k == 161 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 163 then
                    if k == 162 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 163 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 164 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 168 then
                if k < 166 then
                  if k == 165 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 166 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 167 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 170 then
                  if k == 168 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                  else if k == 169 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 171 then
                    if k == 170 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 171 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 172 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 181 then
              if k < 176 then
                if k < 174 then
                  if k == 173 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 174 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 175 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 178 then
                  if k == 176 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                  else if k == 177 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 179 then
                    if k == 178 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 179 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 180 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 185 then
                if k < 182 then
                  if k == 181 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 183 then
                    if k == 182 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 183 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 184 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 187 then
                  if k == 185 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 186 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 188 then
                    if k == 187 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 188 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 189 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 222 then
          if k < 205 then
            if k < 197 then
              if k < 193 then
                if k < 191 then
                  if k == 190 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 191 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 192 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 194 then
                  if k == 193 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 195 then
                    if k == 194 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 195 then (0, 1, 3, [.R, .R, .L])
                    else if k == 196 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 200 then
                if k < 198 then
                  if k == 197 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 198 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                  else if k == 199 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 202 then
                  if k == 200 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 201 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 203 then
                    if k == 202 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 203 then (0, 1, 3, [.R, .R, .L])
                    else if k == 204 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 213 then
              if k < 208 then
                if k < 206 then
                  if k == 205 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 206 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 207 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 210 then
                  if k == 208 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 209 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 211 then
                    if k == 210 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 211 then (0, 1, 3, [.R, .R, .L])
                    else if k == 212 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 217 then
                if k < 214 then
                  if k == 213 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 215 then
                    if k == 214 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 215 then (0, 1, 3, [.R, .R, .L])
                    else if k == 216 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 219 then
                  if k == 217 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 218 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 220 then
                    if k == 219 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 220 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 221 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 238 then
            if k < 229 then
              if k < 225 then
                if k < 223 then
                  if k == 222 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 223 then (0, 1, 3, [.R, .R, .L])
                  else if k == 224 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 226 then
                  if k == 225 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 227 then
                    if k == 226 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 227 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 228 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 233 then
                if k < 230 then
                  if k == 229 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 231 then
                    if k == 230 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 231 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 232 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 235 then
                  if k == 233 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 234 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 236 then
                    if k == 235 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 236 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 237 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 246 then
              if k < 241 then
                if k < 239 then
                  if k == 238 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 239 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 240 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 243 then
                  if k == 241 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 242 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 244 then
                    if k == 243 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 244 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 245 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 250 then
                if k < 247 then
                  if k == 246 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 248 then
                    if k == 247 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 248 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                    else if k == 249 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 252 then
                  if k == 250 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 251 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 253 then
                    if k == 252 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 253 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 254 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
  else
    if k < 383 then
      if k < 318 then
        if k < 286 then
          if k < 270 then
            if k < 262 then
              if k < 258 then
                if k < 256 then
                  if k == 255 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 256 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                  else if k == 257 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 259 then
                  if k == 258 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 260 then
                    if k == 259 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 260 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 261 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 265 then
                if k < 263 then
                  if k == 262 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 263 then (0, 1, 3, [.R, .R, .L])
                  else if k == 264 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 267 then
                  if k == 265 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 266 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 268 then
                    if k == 267 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 268 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 269 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 277 then
              if k < 273 then
                if k < 271 then
                  if k == 270 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 271 then (0, 1, 3, [.R, .R, .L])
                  else if k == 272 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 274 then
                  if k == 273 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 275 then
                    if k == 274 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 275 then (0, 1, 3, [.R, .R, .L])
                    else if k == 276 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 281 then
                if k < 278 then
                  if k == 277 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 279 then
                    if k == 278 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 279 then (0, 1, 3, [.R, .R, .L])
                    else if k == 280 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 283 then
                  if k == 281 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 282 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 284 then
                    if k == 283 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 284 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 285 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 301 then
            if k < 293 then
              if k < 289 then
                if k < 287 then
                  if k == 286 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 287 then (0, 1, 3, [.R, .R, .L])
                  else if k == 288 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 290 then
                  if k == 289 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 291 then
                    if k == 290 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 291 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 292 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 296 then
                if k < 294 then
                  if k == 293 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 294 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 295 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 298 then
                  if k == 296 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                  else if k == 297 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 299 then
                    if k == 298 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 299 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 300 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 309 then
              if k < 304 then
                if k < 302 then
                  if k == 301 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 302 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 303 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 306 then
                  if k == 304 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                  else if k == 305 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 307 then
                    if k == 306 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 307 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 308 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 313 then
                if k < 310 then
                  if k == 309 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 311 then
                    if k == 310 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 311 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 312 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 315 then
                  if k == 313 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 314 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 316 then
                    if k == 315 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 316 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 317 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 350 then
          if k < 333 then
            if k < 325 then
              if k < 321 then
                if k < 319 then
                  if k == 318 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 319 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 320 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 322 then
                  if k == 321 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 323 then
                    if k == 322 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 323 then (0, 1, 3, [.R, .R, .L])
                    else if k == 324 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 328 then
                if k < 326 then
                  if k == 325 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 326 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                  else if k == 327 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 330 then
                  if k == 328 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 329 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 331 then
                    if k == 330 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 331 then (0, 1, 3, [.R, .R, .L])
                    else if k == 332 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 341 then
              if k < 336 then
                if k < 334 then
                  if k == 333 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 334 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 335 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 338 then
                  if k == 336 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 337 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 339 then
                    if k == 338 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 339 then (0, 1, 3, [.R, .R, .L])
                    else if k == 340 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 345 then
                if k < 342 then
                  if k == 341 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 343 then
                    if k == 342 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 343 then (0, 1, 3, [.R, .R, .L])
                    else if k == 344 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 347 then
                  if k == 345 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 346 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 348 then
                    if k == 347 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 348 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 349 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 366 then
            if k < 357 then
              if k < 353 then
                if k < 351 then
                  if k == 350 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 351 then (0, 1, 3, [.R, .R, .L])
                  else if k == 352 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 354 then
                  if k == 353 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 355 then
                    if k == 354 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 355 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 356 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 361 then
                if k < 358 then
                  if k == 357 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 359 then
                    if k == 358 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 359 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 360 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 363 then
                  if k == 361 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 362 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 364 then
                    if k == 363 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 364 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 365 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 374 then
              if k < 369 then
                if k < 367 then
                  if k == 366 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 367 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 368 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 371 then
                  if k == 369 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 370 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 372 then
                    if k == 371 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 372 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 373 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 378 then
                if k < 375 then
                  if k == 374 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 376 then
                    if k == 375 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 376 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                    else if k == 377 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 380 then
                  if k == 378 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 379 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 381 then
                    if k == 380 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 381 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 382 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
    else
      if k < 447 then
        if k < 414 then
          if k < 398 then
            if k < 390 then
              if k < 386 then
                if k < 384 then
                  if k == 383 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 384 then (1, 2, 2, [.R, .U, .R, .L, .D, .R])
                  else if k == 385 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 387 then
                  if k == 386 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 388 then
                    if k == 387 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 388 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 389 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 393 then
                if k < 391 then
                  if k == 390 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 391 then (0, 1, 3, [.R, .R, .L])
                  else if k == 392 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 395 then
                  if k == 393 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 394 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 396 then
                    if k == 395 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 396 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 397 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 405 then
              if k < 401 then
                if k < 399 then
                  if k == 398 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 399 then (0, 1, 3, [.R, .R, .L])
                  else if k == 400 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 402 then
                  if k == 401 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 403 then
                    if k == 402 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 403 then (0, 1, 3, [.R, .R, .L])
                    else if k == 404 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 409 then
                if k < 406 then
                  if k == 405 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 407 then
                    if k == 406 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 407 then (0, 1, 3, [.R, .R, .L])
                    else if k == 408 then (1, 2, 2, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 411 then
                  if k == 409 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 410 then (2, 3, 8, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 412 then
                    if k == 411 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 412 then (2, 3, 3, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 413 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 430 then
            if k < 421 then
              if k < 417 then
                if k < 415 then
                  if k == 414 then (2, 3, 12, [.R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 415 then (0, 1, 3, [.R, .R, .L])
                  else if k == 416 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 418 then
                  if k == 417 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 419 then
                    if k == 418 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 419 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 420 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 425 then
                if k < 422 then
                  if k == 421 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 423 then
                    if k == 422 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 423 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 424 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 427 then
                  if k == 425 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 426 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 428 then
                    if k == 427 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 428 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 429 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 438 then
              if k < 433 then
                if k < 431 then
                  if k == 430 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 431 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 432 then (1, 2, 10, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 435 then
                  if k == 433 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 434 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 436 then
                    if k == 435 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 436 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 437 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 442 then
                if k < 439 then
                  if k == 438 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 440 then
                    if k == 439 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 440 then (1, 2, 10, [.R, .U, .R, .L, .D, .R])
                    else if k == 441 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 444 then
                  if k == 442 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 443 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 445 then
                    if k == 444 then (2, 3, 0, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 445 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 446 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
      else
        if k < 479 then
          if k < 462 then
            if k < 454 then
              if k < 450 then
                if k < 448 then
                  if k == 447 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 448 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 449 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 451 then
                  if k == 450 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 452 then
                    if k == 451 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 452 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 453 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 457 then
                if k < 455 then
                  if k == 454 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 455 then (0, 1, 3, [.R, .R, .L])
                  else if k == 456 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 459 then
                  if k == 457 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 458 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 460 then
                    if k == 459 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 460 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 461 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 470 then
              if k < 465 then
                if k < 463 then
                  if k == 462 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 463 then (0, 1, 3, [.R, .R, .L])
                  else if k == 464 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 467 then
                  if k == 465 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 466 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 468 then
                    if k == 467 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 468 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 469 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 474 then
                if k < 471 then
                  if k == 470 then (2, 4, 13, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 472 then
                    if k == 471 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 472 then (2, 3, 1, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 473 then (1, 3, 7, [.R, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 476 then
                  if k == 474 then (2, 3, 0, [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 475 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 477 then
                    if k == 476 then (2, 3, 11, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 477 then (1, 3, 3, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 478 then (2, 4, 10, [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 495 then
            if k < 486 then
              if k < 482 then
                if k < 480 then
                  if k == 479 then (0, 1, 3, [.R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 480 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 481 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 483 then
                  if k == 482 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 484 then
                    if k == 483 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 484 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 485 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 490 then
                if k < 487 then
                  if k == 486 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 488 then
                    if k == 487 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 488 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                    else if k == 489 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 492 then
                  if k == 490 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 491 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 493 then
                    if k == 492 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 493 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 494 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
          else
            if k < 503 then
              if k < 498 then
                if k < 496 then
                  if k == 495 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 496 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 497 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 500 then
                  if k == 498 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                  else if k == 499 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 501 then
                    if k == 500 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 501 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 502 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
            else
              if k < 507 then
                if k < 504 then
                  if k == 503 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 505 then
                    if k == 504 then (2, 3, 13, [.R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 505 then (1, 3, 1, [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 506 then (1, 2, 13, [.R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 509 then
                  if k == 507 then (1, 3, 2, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 508 then (2, 3, 8, [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 510 then
                    if k == 509 then (1, 3, 11, [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 510 then (1, 2, 13, [.R, .U, .R, .L, .D, .R])
                    else if k == 511 then (1, 3, 6, [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
def lookupSh2_2_s0 (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 255 then
    if k < 127 then
      if k < 63 then
        if k < 31 then
          if k < 15 then
            if k < 7 then
              if k < 3 then
                if k < 1 then
                  if k == 0 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 1 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 2 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
              else
                if k < 4 then
                  if k == 3 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 5 then
                    if k == 4 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 5 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 6 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
            else
              if k < 10 then
                if k < 8 then
                  if k == 7 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 8 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 9 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 12 then
                  if k == 10 then (0, 1, 3, [.R, .R])
                  else if k == 11 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 13 then
                    if k == 12 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 13 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 14 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
          else
            if k < 22 then
              if k < 18 then
                if k < 16 then
                  if k == 15 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 16 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 17 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 19 then
                  if k == 18 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 20 then
                    if k == 19 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 20 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 21 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 26 then
                if k < 23 then
                  if k == 22 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 24 then
                    if k == 23 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 24 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                    else if k == 25 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 28 then
                  if k == 26 then (0, 1, 3, [.R, .R])
                  else if k == 27 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 29 then
                    if k == 28 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 29 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 30 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
        else
          if k < 46 then
            if k < 38 then
              if k < 34 then
                if k < 32 then
                  if k == 31 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 32 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 33 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 35 then
                  if k == 34 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 36 then
                    if k == 35 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 36 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 37 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 41 then
                if k < 39 then
                  if k == 38 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 39 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 40 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 43 then
                  if k == 41 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 42 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 44 then
                    if k == 43 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 44 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 45 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 54 then
              if k < 49 then
                if k < 47 then
                  if k == 46 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 47 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 48 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 51 then
                  if k == 49 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 50 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 52 then
                    if k == 51 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 52 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 53 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 58 then
                if k < 55 then
                  if k == 54 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 56 then
                    if k == 55 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 56 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 57 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 60 then
                  if k == 58 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 59 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 61 then
                    if k == 60 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 61 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 62 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 94 then
          if k < 78 then
            if k < 70 then
              if k < 66 then
                if k < 64 then
                  if k == 63 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 64 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 65 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 67 then
                  if k == 66 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 68 then
                    if k == 67 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 68 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 69 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 73 then
                if k < 71 then
                  if k == 70 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 71 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                  else if k == 72 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 75 then
                  if k == 73 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 74 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 76 then
                    if k == 75 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 76 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 77 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 85 then
              if k < 81 then
                if k < 79 then
                  if k == 78 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 79 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 80 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 82 then
                  if k == 81 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 83 then
                    if k == 82 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 83 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 84 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 89 then
                if k < 86 then
                  if k == 85 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 87 then
                    if k == 86 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 87 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                    else if k == 88 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 91 then
                  if k == 89 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 90 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 92 then
                    if k == 91 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 92 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 93 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 110 then
            if k < 101 then
              if k < 97 then
                if k < 95 then
                  if k == 94 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 95 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 96 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 98 then
                  if k == 97 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 99 then
                    if k == 98 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 99 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 100 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 105 then
                if k < 102 then
                  if k == 101 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 103 then
                    if k == 102 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 103 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 104 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 107 then
                  if k == 105 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 106 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 108 then
                    if k == 107 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 108 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 109 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 118 then
              if k < 113 then
                if k < 111 then
                  if k == 110 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 111 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 112 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 115 then
                  if k == 113 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 114 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 116 then
                    if k == 115 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 116 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 117 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 122 then
                if k < 119 then
                  if k == 118 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 120 then
                    if k == 119 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 120 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 121 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 124 then
                  if k == 122 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 123 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 125 then
                    if k == 124 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 125 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 126 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 190 then
        if k < 158 then
          if k < 142 then
            if k < 134 then
              if k < 130 then
                if k < 128 then
                  if k == 127 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 128 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 129 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 131 then
                  if k == 130 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 132 then
                    if k == 131 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 132 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 133 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 137 then
                if k < 135 then
                  if k == 134 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 135 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 136 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 139 then
                  if k == 137 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 138 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 140 then
                    if k == 139 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 140 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 141 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 149 then
              if k < 145 then
                if k < 143 then
                  if k == 142 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 143 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 144 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 146 then
                  if k == 145 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 147 then
                    if k == 146 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 147 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 148 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 153 then
                if k < 150 then
                  if k == 149 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 151 then
                    if k == 150 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 151 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 152 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 155 then
                  if k == 153 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 154 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 156 then
                    if k == 155 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 156 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 157 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 173 then
            if k < 165 then
              if k < 161 then
                if k < 159 then
                  if k == 158 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 159 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 160 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 162 then
                  if k == 161 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 163 then
                    if k == 162 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 163 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 164 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 168 then
                if k < 166 then
                  if k == 165 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 166 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 167 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 170 then
                  if k == 168 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 169 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 171 then
                    if k == 170 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 171 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 172 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 181 then
              if k < 176 then
                if k < 174 then
                  if k == 173 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 174 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 175 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 178 then
                  if k == 176 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 177 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 179 then
                    if k == 178 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 179 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 180 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 185 then
                if k < 182 then
                  if k == 181 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 183 then
                    if k == 182 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 183 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 184 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 187 then
                  if k == 185 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 186 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 188 then
                    if k == 187 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 188 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 189 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
      else
        if k < 222 then
          if k < 205 then
            if k < 197 then
              if k < 193 then
                if k < 191 then
                  if k == 190 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 191 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 192 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 194 then
                  if k == 193 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 195 then
                    if k == 194 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 195 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 196 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 200 then
                if k < 198 then
                  if k == 197 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 198 then (0, 1, 3, [.R, .R])
                  else if k == 199 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 202 then
                  if k == 200 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 201 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 203 then
                    if k == 202 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 203 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 204 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 213 then
              if k < 208 then
                if k < 206 then
                  if k == 205 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 206 then (0, 1, 3, [.R, .R])
                  else if k == 207 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 210 then
                  if k == 208 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 209 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 211 then
                    if k == 210 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 211 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 212 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 217 then
                if k < 214 then
                  if k == 213 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 215 then
                    if k == 214 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 215 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                    else if k == 216 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 219 then
                  if k == 217 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 218 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 220 then
                    if k == 219 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 220 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 221 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 238 then
            if k < 229 then
              if k < 225 then
                if k < 223 then
                  if k == 222 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 223 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 224 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 226 then
                  if k == 225 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 227 then
                    if k == 226 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 227 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 228 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 233 then
                if k < 230 then
                  if k == 229 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 231 then
                    if k == 230 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 231 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 232 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 235 then
                  if k == 233 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 234 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 236 then
                    if k == 235 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 236 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 237 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 246 then
              if k < 241 then
                if k < 239 then
                  if k == 238 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 239 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 240 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 243 then
                  if k == 241 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 242 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 244 then
                    if k == 243 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 244 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 245 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 250 then
                if k < 247 then
                  if k == 246 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 248 then
                    if k == 247 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 248 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 249 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 252 then
                  if k == 250 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 251 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 253 then
                    if k == 252 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 253 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 254 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
  else
    if k < 383 then
      if k < 318 then
        if k < 286 then
          if k < 270 then
            if k < 262 then
              if k < 258 then
                if k < 256 then
                  if k == 255 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 256 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 257 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 259 then
                  if k == 258 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 260 then
                    if k == 259 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 260 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 261 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 265 then
                if k < 263 then
                  if k == 262 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 263 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 264 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 267 then
                  if k == 265 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 266 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 268 then
                    if k == 267 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 268 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 269 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 277 then
              if k < 273 then
                if k < 271 then
                  if k == 270 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 271 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 272 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 274 then
                  if k == 273 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 275 then
                    if k == 274 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 275 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 276 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 281 then
                if k < 278 then
                  if k == 277 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 279 then
                    if k == 278 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 279 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 280 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 283 then
                  if k == 281 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 282 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 284 then
                    if k == 283 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 284 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 285 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 301 then
            if k < 293 then
              if k < 289 then
                if k < 287 then
                  if k == 286 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 287 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 288 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 290 then
                  if k == 289 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 291 then
                    if k == 290 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 291 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 292 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 296 then
                if k < 294 then
                  if k == 293 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 294 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 295 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 298 then
                  if k == 296 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 297 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 299 then
                    if k == 298 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 299 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 300 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 309 then
              if k < 304 then
                if k < 302 then
                  if k == 301 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 302 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 303 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 306 then
                  if k == 304 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 305 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 307 then
                    if k == 306 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 307 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 308 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 313 then
                if k < 310 then
                  if k == 309 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 311 then
                    if k == 310 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 311 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 312 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 315 then
                  if k == 313 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 314 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 316 then
                    if k == 315 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 316 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 317 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
      else
        if k < 350 then
          if k < 333 then
            if k < 325 then
              if k < 321 then
                if k < 319 then
                  if k == 318 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 319 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 320 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 322 then
                  if k == 321 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 323 then
                    if k == 322 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 323 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 324 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 328 then
                if k < 326 then
                  if k == 325 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 326 then (0, 1, 3, [.R, .R])
                  else if k == 327 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 330 then
                  if k == 328 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 329 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 331 then
                    if k == 330 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 331 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 332 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 341 then
              if k < 336 then
                if k < 334 then
                  if k == 333 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 334 then (0, 1, 3, [.R, .R])
                  else if k == 335 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 338 then
                  if k == 336 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 337 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 339 then
                    if k == 338 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 339 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 340 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 345 then
                if k < 342 then
                  if k == 341 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 343 then
                    if k == 342 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 343 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                    else if k == 344 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 347 then
                  if k == 345 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 346 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 348 then
                    if k == 347 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 348 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 349 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 366 then
            if k < 357 then
              if k < 353 then
                if k < 351 then
                  if k == 350 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 351 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 352 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 354 then
                  if k == 353 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 355 then
                    if k == 354 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 355 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 356 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 361 then
                if k < 358 then
                  if k == 357 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 359 then
                    if k == 358 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 359 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 360 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 363 then
                  if k == 361 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 362 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 364 then
                    if k == 363 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 364 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 365 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 374 then
              if k < 369 then
                if k < 367 then
                  if k == 366 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 367 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 368 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 371 then
                  if k == 369 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                  else if k == 370 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 372 then
                    if k == 371 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 372 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 373 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 378 then
                if k < 375 then
                  if k == 374 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 376 then
                    if k == 375 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 376 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 377 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 380 then
                  if k == 378 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 379 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 381 then
                    if k == 380 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 381 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 382 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 447 then
        if k < 414 then
          if k < 398 then
            if k < 390 then
              if k < 386 then
                if k < 384 then
                  if k == 383 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 384 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 385 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 387 then
                  if k == 386 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 388 then
                    if k == 387 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 388 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 389 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 393 then
                if k < 391 then
                  if k == 390 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 391 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 392 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 395 then
                  if k == 393 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 394 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 396 then
                    if k == 395 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 396 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 397 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 405 then
              if k < 401 then
                if k < 399 then
                  if k == 398 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 399 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 400 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 402 then
                  if k == 401 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 403 then
                    if k == 402 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 403 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 404 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 409 then
                if k < 406 then
                  if k == 405 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 407 then
                    if k == 406 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                  else
                    if k == 407 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                    else if k == 408 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 411 then
                  if k == 409 then (1, 2, 2, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 410 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 412 then
                    if k == 411 then (2, 3, 8, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 412 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 413 then (2, 3, 3, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 430 then
            if k < 421 then
              if k < 417 then
                if k < 415 then
                  if k == 414 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 415 then (2, 3, 12, [.R, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U])
                  else if k == 416 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 418 then
                  if k == 417 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 419 then
                    if k == 418 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 419 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 420 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 425 then
                if k < 422 then
                  if k == 421 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 423 then
                    if k == 422 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 423 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                    else if k == 424 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 427 then
                  if k == 425 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 426 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 428 then
                    if k == 427 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 428 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 429 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
          else
            if k < 438 then
              if k < 433 then
                if k < 431 then
                  if k == 430 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 431 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 432 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 435 then
                  if k == 433 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 434 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 436 then
                    if k == 435 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 436 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 437 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 442 then
                if k < 439 then
                  if k == 438 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 440 then
                    if k == 439 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 440 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 441 then (1, 2, 10, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
              else
                if k < 444 then
                  if k == 442 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 443 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 445 then
                    if k == 444 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 445 then (2, 3, 0, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 446 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 479 then
          if k < 462 then
            if k < 454 then
              if k < 450 then
                if k < 448 then
                  if k == 447 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 448 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                  else if k == 449 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 451 then
                  if k == 450 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 452 then
                    if k == 451 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 452 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 453 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 457 then
                if k < 455 then
                  if k == 454 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 455 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L])
                  else if k == 456 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 459 then
                  if k == 457 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 458 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 460 then
                    if k == 459 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 460 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 461 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 470 then
              if k < 465 then
                if k < 463 then
                  if k == 462 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k == 463 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                  else if k == 464 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 467 then
                  if k == 465 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 466 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 468 then
                    if k == 467 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 468 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 469 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 474 then
                if k < 471 then
                  if k == 470 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
                else
                  if k < 472 then
                    if k == 471 then (2, 4, 13, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 472 then (1, 3, 7, [.R, .R, .U, .R, .L, .U, .R])
                    else if k == 473 then (2, 3, 1, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 476 then
                  if k == 474 then (0, 1, 3, [.R, .R])
                  else if k == 475 then (2, 3, 0, [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 477 then
                    if k == 476 then (1, 3, 3, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 477 then (2, 3, 11, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 478 then (0, 1, 3, [.R, .R]) else (0, 0, 0, [])
        else
          if k < 495 then
            if k < 486 then
              if k < 482 then
                if k < 480 then
                  if k == 479 then (2, 4, 10, [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 480 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 481 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 483 then
                  if k == 482 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 484 then
                    if k == 483 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 484 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 485 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
            else
              if k < 490 then
                if k < 487 then
                  if k == 486 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 488 then
                    if k == 487 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                  else
                    if k == 488 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 489 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 492 then
                  if k == 490 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 491 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 493 then
                    if k == 492 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 493 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 494 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 503 then
              if k < 498 then
                if k < 496 then
                  if k == 495 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k == 496 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 497 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R]) else (0, 0, 0, [])
              else
                if k < 500 then
                  if k == 498 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                  else if k == 499 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 501 then
                    if k == 500 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 501 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 502 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 507 then
                if k < 504 then
                  if k == 503 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
                else
                  if k < 505 then
                    if k == 504 then (1, 3, 1, [.R, .R, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 505 then (2, 3, 13, [.R, .R, .U, .U, .R, .D, .D, .L, .U, .R, .R])
                    else if k == 506 then (1, 3, 2, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 509 then
                  if k == 507 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R])
                  else if k == 508 then (1, 3, 11, [.R, .R, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 510 then
                    if k == 509 then (2, 3, 8, [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 510 then (1, 3, 6, [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L])
                    else if k == 511 then (1, 2, 13, [.R, .R, .U, .R, .L, .D, .R]) else (0, 0, 0, [])
def lookupSh2_2_s14 (k : Nat) : Nat × Nat × Nat × List CMove :=
  if k < 255 then
    if k < 127 then
      if k < 63 then
        if k < 31 then
          if k < 15 then
            if k < 7 then
              if k < 3 then
                if k < 1 then
                  if k == 0 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 1 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 2 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 4 then
                  if k == 3 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 5 then
                    if k == 4 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 5 then (1, 2, 13, [.R, .D, .R, .R, .L])
                    else if k == 6 then (3, 4, 8, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
            else
              if k < 10 then
                if k < 8 then
                  if k == 7 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 8 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 9 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 12 then
                  if k == 10 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 11 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 13 then
                    if k == 12 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 13 then (1, 2, 13, [.R, .D, .R, .R, .L])
                    else if k == 14 then (3, 4, 13, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R]) else (0, 0, 0, [])
          else
            if k < 22 then
              if k < 18 then
                if k < 16 then
                  if k == 15 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 16 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 17 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 19 then
                  if k == 18 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 20 then
                    if k == 19 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 20 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 21 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 26 then
                if k < 23 then
                  if k == 22 then (3, 4, 8, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 24 then
                    if k == 23 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 24 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 25 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 28 then
                  if k == 26 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 27 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 29 then
                    if k == 28 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 29 then (1, 2, 13, [.R, .D, .R, .R, .L])
                    else if k == 30 then (3, 4, 13, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R]) else (0, 0, 0, [])
        else
          if k < 46 then
            if k < 38 then
              if k < 34 then
                if k < 32 then
                  if k == 31 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 32 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 33 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 35 then
                  if k == 34 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 36 then
                    if k == 35 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 36 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 37 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 41 then
                if k < 39 then
                  if k == 38 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 39 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 40 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 43 then
                  if k == 41 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 42 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 44 then
                    if k == 43 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 44 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 45 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 54 then
              if k < 49 then
                if k < 47 then
                  if k == 46 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 47 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 48 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 51 then
                  if k == 49 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 50 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 52 then
                    if k == 51 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 52 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 53 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 58 then
                if k < 55 then
                  if k == 54 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 56 then
                    if k == 55 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 56 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 57 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 60 then
                  if k == 58 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 59 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 61 then
                    if k == 60 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 61 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R])
                    else if k == 62 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 94 then
          if k < 78 then
            if k < 70 then
              if k < 66 then
                if k < 64 then
                  if k == 63 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 64 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 65 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 67 then
                  if k == 66 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 68 then
                    if k == 67 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 68 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 69 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 73 then
                if k < 71 then
                  if k == 70 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 71 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 72 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 75 then
                  if k == 73 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 74 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 76 then
                    if k == 75 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 76 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 77 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 85 then
              if k < 81 then
                if k < 79 then
                  if k == 78 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 79 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 80 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 82 then
                  if k == 81 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 83 then
                    if k == 82 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 83 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 84 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 89 then
                if k < 86 then
                  if k == 85 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 87 then
                    if k == 86 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 87 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 88 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 91 then
                  if k == 89 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 90 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 92 then
                    if k == 91 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 92 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 93 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 110 then
            if k < 101 then
              if k < 97 then
                if k < 95 then
                  if k == 94 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 95 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 96 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 98 then
                  if k == 97 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 99 then
                    if k == 98 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 99 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 100 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 105 then
                if k < 102 then
                  if k == 101 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 103 then
                    if k == 102 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 103 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 104 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 107 then
                  if k == 105 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 106 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 108 then
                    if k == 107 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 108 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 109 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 118 then
              if k < 113 then
                if k < 111 then
                  if k == 110 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 111 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 112 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 115 then
                  if k == 113 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 114 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 116 then
                    if k == 115 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 116 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 117 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 122 then
                if k < 119 then
                  if k == 118 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 120 then
                    if k == 119 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 120 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 121 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 124 then
                  if k == 122 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 123 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 125 then
                    if k == 124 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 125 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 126 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 190 then
        if k < 158 then
          if k < 142 then
            if k < 134 then
              if k < 130 then
                if k < 128 then
                  if k == 127 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 128 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 129 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 131 then
                  if k == 130 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 132 then
                    if k == 131 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 132 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 133 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 137 then
                if k < 135 then
                  if k == 134 then (3, 4, 0, [.R, .U, .D, .R, .R, .D, .R, .L, .U, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 135 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 136 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 139 then
                  if k == 137 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 138 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 140 then
                    if k == 139 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 140 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 141 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 149 then
              if k < 145 then
                if k < 143 then
                  if k == 142 then (3, 5, 13, [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .L, .D, .R, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 143 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 144 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 146 then
                  if k == 145 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 147 then
                    if k == 146 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 147 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L])
                    else if k == 148 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 153 then
                if k < 150 then
                  if k == 149 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 151 then
                    if k == 150 then (3, 4, 0, [.R, .U, .D, .R, .R, .D, .R, .L, .U, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 151 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 152 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 155 then
                  if k == 153 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 154 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 156 then
                    if k == 155 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 156 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 157 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 173 then
            if k < 165 then
              if k < 161 then
                if k < 159 then
                  if k == 158 then (3, 5, 10, [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 159 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 160 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 162 then
                  if k == 161 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 163 then
                    if k == 162 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 163 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 164 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 168 then
                if k < 166 then
                  if k == 165 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 166 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 167 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 170 then
                  if k == 168 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 169 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 171 then
                    if k == 170 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 171 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 172 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 181 then
              if k < 176 then
                if k < 174 then
                  if k == 173 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 174 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 175 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 178 then
                  if k == 176 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 177 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 179 then
                    if k == 178 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 179 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 180 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 185 then
                if k < 182 then
                  if k == 181 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 183 then
                    if k == 182 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 183 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 184 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 187 then
                  if k == 185 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 186 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 188 then
                    if k == 187 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 188 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 189 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
      else
        if k < 222 then
          if k < 205 then
            if k < 197 then
              if k < 193 then
                if k < 191 then
                  if k == 190 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 191 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 192 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 194 then
                  if k == 193 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 195 then
                    if k == 194 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 195 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 196 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 200 then
                if k < 198 then
                  if k == 197 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 198 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R])
                  else if k == 199 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 202 then
                  if k == 200 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 201 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 203 then
                    if k == 202 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 203 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 204 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 213 then
              if k < 208 then
                if k < 206 then
                  if k == 205 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 206 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R])
                  else if k == 207 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 210 then
                  if k == 208 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 209 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 211 then
                    if k == 210 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 211 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 212 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 217 then
                if k < 214 then
                  if k == 213 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 215 then
                    if k == 214 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 215 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 216 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 219 then
                  if k == 217 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 218 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 220 then
                    if k == 219 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 220 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 221 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 238 then
            if k < 229 then
              if k < 225 then
                if k < 223 then
                  if k == 222 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 223 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 224 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 226 then
                  if k == 225 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 227 then
                    if k == 226 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 227 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 228 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 233 then
                if k < 230 then
                  if k == 229 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 231 then
                    if k == 230 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 231 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 232 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 235 then
                  if k == 233 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 234 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 236 then
                    if k == 235 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 236 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 237 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 246 then
              if k < 241 then
                if k < 239 then
                  if k == 238 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 239 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 240 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 243 then
                  if k == 241 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 242 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 244 then
                    if k == 243 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 244 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 245 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 250 then
                if k < 247 then
                  if k == 246 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 248 then
                    if k == 247 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 248 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 249 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 252 then
                  if k == 250 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 251 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 253 then
                    if k == 252 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 253 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 254 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
  else
    if k < 383 then
      if k < 318 then
        if k < 286 then
          if k < 270 then
            if k < 262 then
              if k < 258 then
                if k < 256 then
                  if k == 255 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 256 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 257 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 259 then
                  if k == 258 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 260 then
                    if k == 259 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 260 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 261 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 265 then
                if k < 263 then
                  if k == 262 then (3, 4, 8, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 263 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 264 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 267 then
                  if k == 265 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 266 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 268 then
                    if k == 267 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 268 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 269 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 277 then
              if k < 273 then
                if k < 271 then
                  if k == 270 then (3, 4, 13, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 271 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 272 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 274 then
                  if k == 273 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 275 then
                    if k == 274 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 275 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L])
                    else if k == 276 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 281 then
                if k < 278 then
                  if k == 277 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 279 then
                    if k == 278 then (3, 4, 8, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 279 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 280 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 283 then
                  if k == 281 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 282 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 284 then
                    if k == 283 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 284 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 285 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 301 then
            if k < 293 then
              if k < 289 then
                if k < 287 then
                  if k == 286 then (3, 4, 13, [.R, .D, .R, .R, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 287 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 288 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 290 then
                  if k == 289 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 291 then
                    if k == 290 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 291 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 292 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 296 then
                if k < 294 then
                  if k == 293 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 294 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 295 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 298 then
                  if k == 296 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 297 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 299 then
                    if k == 298 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 299 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 300 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 309 then
              if k < 304 then
                if k < 302 then
                  if k == 301 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 302 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 303 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 306 then
                  if k == 304 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 305 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 307 then
                    if k == 306 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 307 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 308 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 313 then
                if k < 310 then
                  if k == 309 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 311 then
                    if k == 310 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 311 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 312 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 315 then
                  if k == 313 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 314 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 316 then
                    if k == 315 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 316 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 317 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
      else
        if k < 350 then
          if k < 333 then
            if k < 325 then
              if k < 321 then
                if k < 319 then
                  if k == 318 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 319 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 320 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 322 then
                  if k == 321 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 323 then
                    if k == 322 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 323 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 324 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 328 then
                if k < 326 then
                  if k == 325 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 326 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R])
                  else if k == 327 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 330 then
                  if k == 328 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 329 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 331 then
                    if k == 330 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 331 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 332 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 341 then
              if k < 336 then
                if k < 334 then
                  if k == 333 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 334 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R])
                  else if k == 335 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
              else
                if k < 338 then
                  if k == 336 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 337 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 339 then
                    if k == 338 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 339 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R])
                    else if k == 340 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 345 then
                if k < 342 then
                  if k == 341 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 343 then
                    if k == 342 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 343 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 344 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 347 then
                  if k == 345 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 346 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 348 then
                    if k == 347 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 348 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 349 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 366 then
            if k < 357 then
              if k < 353 then
                if k < 351 then
                  if k == 350 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 351 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 352 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 354 then
                  if k == 353 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 355 then
                    if k == 354 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 355 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                    else if k == 356 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 361 then
                if k < 358 then
                  if k == 357 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 359 then
                    if k == 358 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 359 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 360 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 363 then
                  if k == 361 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 362 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 364 then
                    if k == 363 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 364 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 365 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 374 then
              if k < 369 then
                if k < 367 then
                  if k == 366 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 367 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 368 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 371 then
                  if k == 369 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                  else if k == 370 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 372 then
                    if k == 371 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 372 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 373 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 378 then
                if k < 375 then
                  if k == 374 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 376 then
                    if k == 375 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 376 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 377 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 380 then
                  if k == 378 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 379 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 381 then
                    if k == 380 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 381 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 382 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
    else
      if k < 447 then
        if k < 414 then
          if k < 398 then
            if k < 390 then
              if k < 386 then
                if k < 384 then
                  if k == 383 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 384 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 385 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 387 then
                  if k == 386 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 388 then
                    if k == 387 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 388 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 389 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 393 then
                if k < 391 then
                  if k == 390 then (3, 4, 0, [.R, .U, .D, .R, .R, .D, .R, .L, .U, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 391 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 392 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 395 then
                  if k == 393 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 394 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 396 then
                    if k == 395 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 396 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 397 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 405 then
              if k < 401 then
                if k < 399 then
                  if k == 398 then (3, 5, 13, [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .L, .D, .R, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 399 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 400 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 402 then
                  if k == 401 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 403 then
                    if k == 402 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 403 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L])
                    else if k == 404 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 409 then
                if k < 406 then
                  if k == 405 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 407 then
                    if k == 406 then (3, 4, 0, [.R, .U, .D, .R, .R, .D, .R, .L, .U, .U, .R, .L, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 407 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                    else if k == 408 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 411 then
                  if k == 409 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 410 then (2, 3, 0, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 412 then
                    if k == 411 then (1, 2, 10, [.R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 412 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 413 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
        else
          if k < 430 then
            if k < 421 then
              if k < 417 then
                if k < 415 then
                  if k == 414 then (3, 5, 10, [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]) else (0, 0, 0, [])
                else
                  if k == 415 then (2, 3, 0, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 416 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 418 then
                  if k == 417 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 419 then
                    if k == 418 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 419 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L])
                    else if k == 420 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 425 then
                if k < 422 then
                  if k == 421 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 423 then
                    if k == 422 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 423 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 424 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 427 then
                  if k == 425 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 426 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 428 then
                    if k == 427 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 428 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 429 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
          else
            if k < 438 then
              if k < 433 then
                if k < 431 then
                  if k == 430 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 431 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                  else if k == 432 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 435 then
                  if k == 433 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 434 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 436 then
                    if k == 435 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 436 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 437 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R]) else (0, 0, 0, [])
            else
              if k < 442 then
                if k < 439 then
                  if k == 438 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 440 then
                    if k == 439 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 440 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 441 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
              else
                if k < 444 then
                  if k == 442 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 443 then (1, 2, 2, [.R, .U, .D, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 445 then
                    if k == 444 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 445 then (2, 3, 13, [.R, .U, .R, .L, .D, .D, .R, .R, .L, .U, .R])
                    else if k == 446 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
      else
        if k < 479 then
          if k < 462 then
            if k < 454 then
              if k < 450 then
                if k < 448 then
                  if k == 447 then (2, 3, 3, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 448 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                  else if k == 449 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 451 then
                  if k == 450 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 452 then
                    if k == 451 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 452 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 453 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 457 then
                if k < 455 then
                  if k == 454 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 455 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 456 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 459 then
                  if k == 457 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 458 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 460 then
                    if k == 459 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 460 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 461 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 470 then
              if k < 465 then
                if k < 463 then
                  if k == 462 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k == 463 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U])
                  else if k == 464 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 467 then
                  if k == 465 then (1, 2, 13, [.R, .D, .R, .R, .L])
                  else if k == 466 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 468 then
                    if k == 467 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                  else
                    if k == 468 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 469 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 474 then
                if k < 471 then
                  if k == 470 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 472 then
                    if k == 471 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 472 then (1, 2, 3, [.R, .D, .R, .L, .U, .R])
                    else if k == 473 then (1, 2, 13, [.R, .D, .R, .R, .L]) else (0, 0, 0, [])
              else
                if k < 476 then
                  if k == 474 then (2, 3, 8, [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U])
                  else if k == 475 then (2, 3, 13, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .R]) else (0, 0, 0, [])
                else
                  if k < 477 then
                    if k == 476 then (1, 2, 3, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 477 then (1, 2, 13, [.R, .D, .R, .R, .L])
                    else if k == 478 then (2, 3, 13, [.R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
        else
          if k < 495 then
            if k < 486 then
              if k < 482 then
                if k < 480 then
                  if k == 479 then (2, 3, 8, [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U]) else (0, 0, 0, [])
                else
                  if k == 480 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 481 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 483 then
                  if k == 482 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 484 then
                    if k == 483 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                  else
                    if k == 484 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 485 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 490 then
                if k < 487 then
                  if k == 486 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 488 then
                    if k == 487 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 488 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                    else if k == 489 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 492 then
                  if k == 490 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 491 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 493 then
                    if k == 492 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 493 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L])
                    else if k == 494 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
          else
            if k < 503 then
              if k < 498 then
                if k < 496 then
                  if k == 495 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k == 496 then (1, 2, 11, [.R, .D, .R, .L, .U, .R])
                  else if k == 497 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U]) else (0, 0, 0, [])
              else
                if k < 500 then
                  if k == 498 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R])
                  else if k == 499 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U]) else (0, 0, 0, [])
                else
                  if k < 501 then
                    if k == 500 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 501 then (2, 4, 13, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .D, .R, .R, .L])
                    else if k == 502 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
            else
              if k < 507 then
                if k < 504 then
                  if k == 503 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
                else
                  if k < 505 then
                    if k == 504 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                  else
                    if k == 505 then (2, 3, 0, [.R, .U, .R, .D, .D, .R, .L, .L, .U, .R, .U, .L, .U])
                    else if k == 506 then (1, 3, 7, [.R, .D, .R, .L, .U, .R, .L, .U, .R]) else (0, 0, 0, [])
              else
                if k < 509 then
                  if k == 507 then (2, 3, 1, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U])
                  else if k == 508 then (1, 2, 11, [.R, .D, .R, .L, .U, .R]) else (0, 0, 0, [])
                else
                  if k < 510 then
                    if k == 509 then (2, 4, 10, [.R, .D, .R, .R, .L, .U, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L]) else (0, 0, 0, [])
                  else
                    if k == 510 then (1, 3, 3, [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L])
                    else if k == 511 then (2, 3, 11, [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L]) else (0, 0, 0, [])
def lookupEnd2_s0 (k : Nat) : List CMove :=
  if k < 11841 then
    if k < 8239 then
      if k < 7719 then
        if k < 7202 then
          if k < 4097 then
            if k < 3585 then
              if k == 3584 then [.R, .R, .U, .U] else []
            else
              if k < 3616 then
                if k == 3585 then [.R, .R, .U, .D, .R] else []
              else
                if k == 3616 then [.R, .R, .U, .U, .U]
                else if k == 4096 then [.R, .R, .U, .R, .L, .U] else []
          else
            if k < 4130 then
              if k == 4097 then [.R, .R, .U, .R, .L, .D, .R]
              else if k == 4128 then [.R, .R, .U, .U, .D, .R, .R] else []
            else
              if k < 7168 then
                if k == 4130 then [.R, .R, .U, .U, .D, .R, .R, .R] else []
              else
                if k < 7169 then
                  if k == 7168 then [.R, .R, .U, .R, .U, .D, .L, .U] else []
                else
                  if k == 7169 then [.R, .R, .U, .D, .R, .U, .R, .L, .U]
                  else if k == 7200 then [.R, .R, .U, .U, .D, .R, .U, .D, .R] else []
        else
          if k < 7680 then
            if k < 7235 then
              if k == 7202 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .R]
              else if k == 7233 then [.R, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
            else
              if k < 7266 then
                if k == 7235 then [.R, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
              else
                if k == 7266 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .U]
                else if k == 7267 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k < 7685 then
              if k < 7681 then
                if k == 7680 then [.R, .R, .U, .U, .R, .D, .R, .L, .U, .R] else []
              else
                if k == 7681 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                else if k == 7684 then [.R, .R, .U, .U, .R, .D, .R, .L, .U, .R, .R] else []
            else
              if k < 7712 then
                if k == 7685 then [.R, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 7714 then
                  if k == 7712 then [.R, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 7714 then [.R, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .R]
                  else if k == 7717 then [.R, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
      else
        if k < 8196 then
          if k < 7778 then
            if k < 7747 then
              if k == 7719 then [.R, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
              else if k == 7745 then [.R, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
            else
              if k < 7748 then
                if k == 7747 then [.R, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 7748 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R]
                else if k == 7750 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 7782 then
              if k == 7778 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .U, .R, .R]
              else if k == 7779 then [.R, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 7783 then
                if k == 7782 then [.R, .R, .U, .U, .D, .R, .U, .D, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 8192 then
                  if k == 7783 then [.R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
                else
                  if k == 8192 then [.R, .R, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R]
                  else if k == 8193 then [.R, .R, .R, .U, .R, .L, .U, .L, .U, .R, .L, .D, .R] else []
        else
          if k < 8224 then
            if k < 8202 then
              if k == 8196 then [.R, .R, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R]
              else if k == 8197 then [.R, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U] else []
            else
              if k < 8203 then
                if k == 8202 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k < 8206 then
                  if k == 8203 then [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R] else []
                else
                  if k == 8206 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                  else if k == 8207 then [.R, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8231 then
              if k < 8226 then
                if k == 8224 then [.R, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R] else []
              else
                if k == 8226 then [.R, .R, .U, .U, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R]
                else if k == 8229 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 8232 then
                if k == 8231 then [.R, .R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R] else []
              else
                if k < 8234 then
                  if k == 8232 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
                else
                  if k == 8234 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R]
                  else if k == 8237 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
    else
      if k < 11790 then
        if k < 8294 then
          if k < 8265 then
            if k < 8259 then
              if k == 8239 then [.R, .R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R]
              else if k == 8257 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 8260 then
                if k == 8259 then [.R, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R] else []
              else
                if k == 8260 then [.R, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 8262 then [.R, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8268 then
              if k == 8265 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .R]
              else if k == 8267 then [.R, .R, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 8270 then
                if k == 8268 then [.R, .R, .U, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 8290 then
                  if k == 8270 then [.R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
                else
                  if k == 8290 then [.R, .R, .U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R]
                  else if k == 8291 then [.R, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R] else []
        else
          if k < 8301 then
            if k < 8296 then
              if k == 8294 then [.R, .R, .U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R]
              else if k == 8295 then [.R, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
            else
              if k < 8297 then
                if k == 8296 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
              else
                if k == 8297 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R]
                else if k == 8300 then [.R, .R, .U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 11780 then
              if k < 11776 then
                if k == 8301 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 11776 then [.R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                else if k == 11777 then [.R, .R, .R, .U, .R, .L, .U, .R, .U, .U, .L, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 11781 then
                if k == 11780 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 11786 then
                  if k == 11781 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
                else
                  if k == 11786 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R]
                  else if k == 11787 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
      else
        if k < 11813 then
          if k < 11802 then
            if k < 11792 then
              if k == 11790 then [.R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R]
              else if k == 11791 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R] else []
            else
              if k < 11796 then
                if k == 11792 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k == 11796 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 11797 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 11806 then
              if k == 11802 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .R]
              else if k == 11803 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 11807 then
                if k == 11806 then [.R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .R] else []
              else
                if k < 11808 then
                  if k == 11807 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
                else
                  if k == 11808 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U]
                  else if k == 11810 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R] else []
        else
          if k < 11827 then
            if k < 11816 then
              if k == 11813 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R]
              else if k == 11815 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
            else
              if k < 11818 then
                if k == 11816 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 11821 then
                  if k == 11818 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
                else
                  if k == 11821 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R]
                  else if k == 11823 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R] else []
          else
            if k < 11833 then
              if k < 11828 then
                if k == 11827 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R] else []
              else
                if k == 11828 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U]
                else if k == 11830 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
            else
              if k < 11835 then
                if k == 11833 then [.R, .R, .R, .U, .R, .U, .U, .R, .L, .L, .U, .R, .L, .L, .D, .D, .R, .L, .D, .R] else []
              else
                if k < 11836 then
                  if k == 11835 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
                else
                  if k == 11836 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U]
                  else if k == 11838 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
  else
    if k < 11934 then
      if k < 11884 then
        if k < 11861 then
          if k < 11849 then
            if k < 11843 then
              if k == 11841 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 11844 then
                if k == 11843 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .L, .U, .R, .L, .D, .R] else []
              else
                if k == 11844 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .U]
                else if k == 11846 then [.R, .R, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U] else []
          else
            if k < 11852 then
              if k == 11849 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R]
              else if k == 11851 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U] else []
            else
              if k < 11854 then
                if k == 11852 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U] else []
              else
                if k < 11856 then
                  if k == 11854 then [.R, .R, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 11856 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                  else if k == 11858 then [.R, .R, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U] else []
        else
          if k < 11871 then
            if k < 11864 then
              if k == 11861 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]
              else if k == 11863 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R] else []
            else
              if k < 11866 then
                if k == 11864 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
              else
                if k == 11866 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U]
                else if k == 11869 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 11878 then
              if k < 11874 then
                if k == 11871 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 11874 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .U, .D, .R]
                else if k == 11875 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
            else
              if k < 11879 then
                if k == 11878 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k < 11880 then
                  if k == 11879 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R] else []
                else
                  if k == 11880 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R]
                  else if k == 11881 then [.R, .R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
      else
        if k < 11906 then
          if k < 11895 then
            if k < 11890 then
              if k == 11884 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U]
              else if k == 11885 then [.R, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 11891 then
                if k == 11890 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
              else
                if k == 11891 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R]
                else if k == 11894 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
          else
            if k < 11897 then
              if k == 11895 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R]
              else if k == 11896 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
            else
              if k < 11900 then
                if k == 11897 then [.R, .R, .U, .U, .D, .R, .D, .R, .U, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 11901 then
                  if k == 11900 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
                else
                  if k == 11901 then [.R, .R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R]
                  else if k == 11904 then [.R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
        else
          if k < 11919 then
            if k < 11911 then
              if k == 11906 then [.R, .R, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R]
              else if k == 11909 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
            else
              if k < 11912 then
                if k == 11911 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 11914 then
                  if k == 11912 then [.R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
                else
                  if k == 11914 then [.R, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U]
                  else if k == 11917 then [.R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 11926 then
              if k < 11923 then
                if k == 11919 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
              else
                if k == 11923 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]
                else if k == 11924 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
            else
              if k < 11929 then
                if k == 11926 then [.R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R] else []
              else
                if k < 11931 then
                  if k == 11929 then [.R, .R, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 11931 then [.R, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                  else if k == 11932 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
    else
      if k < 11981 then
        if k < 11957 then
          if k < 11946 then
            if k < 11937 then
              if k == 11934 then [.R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U]
              else if k == 11936 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
            else
              if k < 11940 then
                if k == 11937 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R] else []
              else
                if k == 11940 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U]
                else if k == 11941 then [.R, .R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
          else
            if k < 11950 then
              if k == 11946 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U]
              else if k == 11947 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
            else
              if k < 11951 then
                if k == 11950 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 11952 then
                  if k == 11951 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
                else
                  if k == 11952 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R]
                  else if k == 11956 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
        else
          if k < 11970 then
            if k < 11963 then
              if k == 11957 then [.R, .R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R]
              else if k == 11962 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
            else
              if k < 11966 then
                if k == 11963 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
              else
                if k == 11966 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R]
                else if k == 11967 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 11975 then
              if k < 11971 then
                if k == 11970 then [.R, .R, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .U, .D, .R] else []
              else
                if k == 11971 then [.R, .R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .L, .L, .D, .R]
                else if k == 11974 then [.R, .R, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .U] else []
            else
              if k < 11976 then
                if k == 11975 then [.R, .R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R] else []
              else
                if k < 11977 then
                  if k == 11976 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 11977 then [.R, .R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .L, .D, .R]
                  else if k == 11980 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
      else
        if k < 12006 then
          if k < 11992 then
            if k < 11987 then
              if k == 11981 then [.R, .R, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R]
              else if k == 11986 then [.R, .R, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U, .U] else []
            else
              if k < 11990 then
                if k == 11987 then [.R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R] else []
              else
                if k == 11990 then [.R, .R, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R]
                else if k == 11991 then [.R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
          else
            if k < 11997 then
              if k < 11993 then
                if k == 11992 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
              else
                if k == 11993 then [.R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .D, .R]
                else if k == 11996 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
            else
              if k < 12001 then
                if k == 11997 then [.R, .R, .U, .U, .R, .D, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
              else
                if k < 12003 then
                  if k == 12001 then [.R, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
                else
                  if k == 12003 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R]
                  else if k == 12004 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
        else
          if k < 12018 then
            if k < 12011 then
              if k == 12006 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
              else if k == 12009 then [.R, .R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .D, .R, .U, .R, .R] else []
            else
              if k < 12012 then
                if k == 12011 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R] else []
              else
                if k < 12014 then
                  if k == 12012 then [.R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
                else
                  if k == 12014 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                  else if k == 12016 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k < 12024 then
              if k < 12021 then
                if k == 12018 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
              else
                if k == 12021 then [.R, .R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                else if k == 12023 then [.R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 12026 then
                if k == 12024 then [.R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 12029 then
                  if k == 12026 then [.R, .R, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 12029 then [.R, .R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R]
                  else if k == 12031 then [.R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
def lookupEnd2_s1 (k : Nat) : List CMove :=
  if k < 11845 then
    if k < 8261 then
      if k < 7751 then
        if k < 7267 then
          if k < 7169 then
            if k < 3585 then
              if k == 3584 then [.R, .U, .D, .R] else []
            else
              if k < 3617 then
                if k == 3585 then [.R, .U, .D, .R, .R] else []
              else
                if k == 3617 then [.R, .U, .D, .R, .L, .U]
                else if k == 7168 then [.R, .U, .D, .R, .U, .R, .L, .U] else []
          else
            if k < 7203 then
              if k == 7169 then [.R, .U, .D, .R, .U, .R, .L, .D, .R]
              else if k == 7201 then [.R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
            else
              if k < 7232 then
                if k == 7203 then [.R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
              else
                if k < 7234 then
                  if k == 7232 then [.R, .U, .D, .R, .U, .U, .D, .R, .R] else []
                else
                  if k == 7234 then [.R, .U, .D, .R, .U, .U, .D, .R, .R, .R]
                  else if k == 7266 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
        else
          if k < 7713 then
            if k < 7681 then
              if k == 7267 then [.R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R]
              else if k == 7680 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 7684 then
                if k == 7681 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R] else []
              else
                if k == 7684 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
                else if k == 7685 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
          else
            if k < 7718 then
              if k < 7715 then
                if k == 7713 then [.R, .U, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R] else []
              else
                if k == 7715 then [.R, .U, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R, .R]
                else if k == 7716 then [.R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
            else
              if k < 7744 then
                if k == 7718 then [.R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
              else
                if k < 7746 then
                  if k == 7744 then [.R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
                else
                  if k == 7746 then [.R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                  else if k == 7749 then [.R, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
      else
        if k < 8206 then
          if k < 8192 then
            if k < 7779 then
              if k == 7751 then [.R, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R]
              else if k == 7778 then [.R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 7782 then
                if k == 7779 then [.R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R] else []
              else
                if k == 7782 then [.R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R]
                else if k == 7783 then [.R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 8196 then
              if k == 8192 then [.R, .R, .U, .R, .L, .U, .L, .U, .R, .L, .D, .R]
              else if k == 8193 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 8197 then
                if k == 8196 then [.R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U] else []
              else
                if k < 8202 then
                  if k == 8197 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
                else
                  if k == 8202 then [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R]
                  else if k == 8203 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 8230 then
            if k < 8225 then
              if k == 8206 then [.R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .R]
              else if k == 8207 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 8227 then
                if k == 8225 then [.R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R] else []
              else
                if k == 8227 then [.R, .U, .D, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R]
                else if k == 8228 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
          else
            if k < 8236 then
              if k < 8233 then
                if k == 8230 then [.R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R] else []
              else
                if k == 8233 then [.R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R, .R]
                else if k == 8235 then [.R, .U, .D, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k < 8238 then
                if k == 8236 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
              else
                if k < 8256 then
                  if k == 8238 then [.R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
                else
                  if k == 8256 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R]
                  else if k == 8258 then [.R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R] else []
    else
      if k < 11793 then
        if k < 8296 then
          if k < 8269 then
            if k < 8263 then
              if k == 8261 then [.R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R] else []
            else
              if k < 8264 then
                if k == 8263 then [.R, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
              else
                if k == 8264 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .R]
                else if k == 8266 then [.R, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8290 then
              if k == 8269 then [.R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R, .R]
              else if k == 8271 then [.R, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 8291 then
                if k == 8290 then [.R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R] else []
              else
                if k < 8294 then
                  if k == 8291 then [.R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .R] else []
                else
                  if k == 8294 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R]
                  else if k == 8295 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R] else []
        else
          if k < 11777 then
            if k < 8300 then
              if k == 8296 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R]
              else if k == 8297 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R] else []
            else
              if k < 8301 then
                if k == 8300 then [.R, .U, .D, .R, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 8301 then [.R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R]
                else if k == 11776 then [.R, .R, .U, .R, .L, .U, .R, .U, .U, .L, .L, .D, .R, .L, .D, .R] else []
          else
            if k < 11786 then
              if k < 11780 then
                if k == 11777 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k == 11780 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R]
                else if k == 11781 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R] else []
            else
              if k < 11787 then
                if k == 11786 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
              else
                if k < 11790 then
                  if k == 11787 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R] else []
                else
                  if k == 11790 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R]
                  else if k == 11791 then [.R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R] else []
      else
        if k < 11817 then
          if k < 11806 then
            if k < 11797 then
              if k == 11793 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
              else if k == 11796 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k < 11802 then
                if k == 11797 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
              else
                if k == 11802 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R]
                else if k == 11803 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .R] else []
          else
            if k < 11809 then
              if k == 11806 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R]
              else if k == 11807 then [.R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .R] else []
            else
              if k < 11811 then
                if k == 11809 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
              else
                if k < 11812 then
                  if k == 11811 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 11812 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R]
                  else if k == 11814 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
        else
          if k < 11831 then
            if k < 11820 then
              if k == 11817 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R]
              else if k == 11819 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
            else
              if k < 11822 then
                if k == 11820 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R] else []
              else
                if k < 11826 then
                  if k == 11822 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R] else []
                else
                  if k == 11826 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R]
                  else if k == 11829 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
          else
            if k < 11837 then
              if k < 11832 then
                if k == 11831 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k == 11832 then [.R, .R, .U, .R, .U, .U, .R, .L, .L, .U, .R, .L, .L, .D, .D, .R, .L, .D, .R]
                else if k == 11834 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
            else
              if k < 11839 then
                if k == 11837 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
              else
                if k < 11840 then
                  if k == 11839 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 11840 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R]
                  else if k == 11842 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .L, .U, .R, .L, .D, .R] else []
  else
    if k < 11936 then
      if k < 11890 then
        if k < 11865 then
          if k < 11853 then
            if k < 11847 then
              if k == 11845 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .U] else []
            else
              if k < 11848 then
                if k == 11847 then [.R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U] else []
              else
                if k == 11848 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R]
                else if k == 11850 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U] else []
          else
            if k < 11857 then
              if k == 11853 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
              else if k == 11855 then [.R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 11859 then
                if k == 11857 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
              else
                if k < 11860 then
                  if k == 11859 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U] else []
                else
                  if k == 11860 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]
                  else if k == 11862 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R] else []
        else
          if k < 11875 then
            if k < 11868 then
              if k == 11865 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
              else if k == 11867 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U] else []
            else
              if k < 11870 then
                if k == 11868 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 11870 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .R]
                else if k == 11874 then [.R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
          else
            if k < 11880 then
              if k < 11878 then
                if k == 11875 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k == 11878 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R]
                else if k == 11879 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 11881 then
                if k == 11880 then [.R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 11884 then
                  if k == 11881 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
                else
                  if k == 11884 then [.R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 11885 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U] else []
      else
        if k < 11910 then
          if k < 11897 then
            if k < 11894 then
              if k == 11890 then [.R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R]
              else if k == 11891 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
            else
              if k < 11895 then
                if k == 11894 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
              else
                if k == 11895 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
                else if k == 11896 then [.R, .U, .U, .D, .R, .D, .R, .U, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
          else
            if k < 11901 then
              if k == 11897 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R]
              else if k == 11900 then [.R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 11905 then
                if k == 11901 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
              else
                if k < 11907 then
                  if k == 11905 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
                else
                  if k == 11907 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R]
                  else if k == 11908 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
        else
          if k < 11922 then
            if k < 11915 then
              if k == 11910 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R]
              else if k == 11913 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 11916 then
                if k == 11915 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U] else []
              else
                if k == 11916 then [.R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R]
                else if k == 11918 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
          else
            if k < 11928 then
              if k < 11925 then
                if k == 11922 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k == 11925 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                else if k == 11927 then [.R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R] else []
            else
              if k < 11930 then
                if k == 11928 then [.R, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 11933 then
                  if k == 11930 then [.R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 11933 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U]
                  else if k == 11935 then [.R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U] else []
    else
      if k < 11986 then
        if k < 11962 then
          if k < 11947 then
            if k < 11940 then
              if k == 11936 then [.R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R]
              else if k == 11937 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
            else
              if k < 11941 then
                if k == 11940 then [.R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .D, .R, .L, .L, .D, .R, .L, .D, .R] else []
              else
                if k == 11941 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U]
                else if k == 11946 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
          else
            if k < 11951 then
              if k == 11947 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U]
              else if k == 11950 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 11953 then
                if k == 11951 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 11956 then
                  if k == 11953 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
                else
                  if k == 11956 then [.R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 11957 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
        else
          if k < 11971 then
            if k < 11966 then
              if k == 11962 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R]
              else if k == 11963 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
            else
              if k < 11967 then
                if k == 11966 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 11967 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R]
                else if k == 11970 then [.R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .L, .L, .D, .R] else []
          else
            if k < 11976 then
              if k < 11974 then
                if k == 11971 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .U, .D, .R] else []
              else
                if k == 11974 then [.R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R]
                else if k == 11975 then [.R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .U] else []
            else
              if k < 11977 then
                if k == 11976 then [.R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 11980 then
                  if k == 11977 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 11980 then [.R, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 11981 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
      else
        if k < 12007 then
          if k < 11993 then
            if k < 11990 then
              if k == 11986 then [.R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R]
              else if k == 11987 then [.R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U, .U] else []
            else
              if k < 11991 then
                if k == 11990 then [.R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
              else
                if k == 11991 then [.R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R]
                else if k == 11992 then [.R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .D, .R] else []
          else
            if k < 11997 then
              if k == 11993 then [.R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R]
              else if k == 11996 then [.R, .U, .U, .R, .D, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 12000 then
                if k == 11997 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
              else
                if k < 12002 then
                  if k == 12000 then [.R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .D, .L, .U, .R, .R] else []
                else
                  if k == 12002 then [.R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R]
                  else if k == 12005 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
        else
          if k < 12019 then
            if k < 12010 then
              if k == 12007 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
              else if k == 12008 then [.R, .U, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .D, .R, .U, .R, .R] else []
            else
              if k < 12013 then
                if k == 12010 then [.R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R] else []
              else
                if k < 12015 then
                  if k == 12013 then [.R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
                else
                  if k == 12015 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                  else if k == 12017 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k < 12025 then
              if k < 12020 then
                if k == 12019 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
              else
                if k == 12020 then [.R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                else if k == 12022 then [.R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 12027 then
                if k == 12025 then [.R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 12028 then
                  if k == 12027 then [.R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 12028 then [.R, .U, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .U, .R, .R]
                  else if k == 12030 then [.R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
def lookupEnd2_s2 (k : Nat) : List CMove :=
  if k < 15028 then
    if k < 14862 then
      if k < 11369 then
        if k < 11296 then
          if k < 7266 then
            if k < 7169 then
              if k < 3585 then
                if k == 3584 then [.U, .U, .R, .R] else []
              else
                if k < 3616 then
                  if k == 3585 then [.U, .U, .R, .R, .R] else []
                else
                  if k == 3616 then [.U, .U, .R, .L, .U]
                  else if k == 7168 then [.U, .U, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 7202 then
                if k == 7169 then [.U, .U, .R, .R, .L, .U, .R, .L, .U]
                else if k == 7200 then [.U, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 7233 then
                  if k == 7202 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
                else
                  if k == 7233 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .U]
                  else if k == 7235 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
          else
            if k < 11268 then
              if k < 7267 then
                if k == 7266 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
              else
                if k < 11264 then
                  if k == 7267 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 11264 then [.U, .U, .R, .R, .U, .R, .L, .U, .L, .U, .R, .L, .D, .R]
                  else if k == 11265 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 11274 then
                if k == 11268 then [.U, .U, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .U]
                else if k == 11269 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 11275 then
                  if k == 11274 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R] else []
                else
                  if k < 11278 then
                    if k == 11275 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
                  else
                    if k == 11278 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .R]
                    else if k == 11279 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 11332 then
            if k < 11304 then
              if k < 11298 then
                if k == 11296 then [.U, .U, .U, .R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k < 11301 then
                  if k == 11298 then [.U, .U, .U, .R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R] else []
                else
                  if k == 11301 then [.U, .U, .U, .R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R]
                  else if k == 11303 then [.U, .U, .U, .R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 11309 then
                if k == 11304 then [.U, .U, .U, .R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .R, .R]
                else if k == 11306 then [.U, .U, .U, .R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 11311 then
                  if k == 11309 then [.U, .U, .U, .R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
                else
                  if k < 11329 then
                    if k == 11311 then [.U, .U, .U, .R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
                  else
                    if k == 11329 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R]
                    else if k == 11331 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
          else
            if k < 11342 then
              if k < 11337 then
                if k == 11332 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R]
                else if k == 11334 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R] else []
              else
                if k < 11339 then
                  if k == 11337 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R, .R] else []
                else
                  if k == 11339 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R]
                  else if k == 11340 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 11363 then
                if k == 11342 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .R, .R]
                else if k == 11362 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 11366 then
                  if k == 11363 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R, .R] else []
                else
                  if k < 11367 then
                    if k == 11366 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
                  else
                    if k == 11367 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R]
                    else if k == 11368 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R] else []
      else
        if k < 11459 then
          if k < 11405 then
            if k < 11394 then
              if k < 11372 then
                if k == 11369 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
              else
                if k < 11373 then
                  if k == 11372 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R] else []
                else
                  if k == 11373 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .R]
                  else if k == 11392 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 11399 then
                if k == 11394 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R]
                else if k == 11397 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R] else []
              else
                if k < 11400 then
                  if k == 11399 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R] else []
                else
                  if k == 11400 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .R]
                  else if k == 11402 then [.U, .U, .R, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 11429 then
              if k < 11424 then
                if k == 11405 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R, .R]
                else if k == 11407 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
              else
                if k < 11425 then
                  if k == 11424 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .R] else []
                else
                  if k == 11425 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .R, .R]
                  else if k == 11428 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R] else []
            else
              if k < 11435 then
                if k == 11429 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R]
                else if k == 11434 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 11438 then
                  if k == 11435 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
                else
                  if k < 11439 then
                    if k == 11438 then [.U, .U, .U, .R, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R] else []
                  else
                    if k == 11439 then [.U, .U, .U, .R, .D, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                    else if k == 11458 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R] else []
        else
          if k < 11494 then
            if k < 11465 then
              if k < 11462 then
                if k == 11459 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .R] else []
              else
                if k < 11463 then
                  if k == 11462 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
                else
                  if k == 11463 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .R]
                  else if k == 11464 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 11469 then
                if k == 11465 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 11468 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k < 11489 then
                  if k == 11469 then [.U, .U, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R] else []
                else
                  if k < 11491 then
                    if k == 11489 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .D, .R, .R, .L, .U, .R] else []
                  else
                    if k == 11491 then [.U, .U, .U, .R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .R]
                    else if k == 11492 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R] else []
          else
            if k < 14848 then
              if k < 11499 then
                if k == 11494 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R]
                else if k == 11497 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R] else []
              else
                if k < 11500 then
                  if k == 11499 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
                else
                  if k == 11500 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U]
                  else if k == 11502 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R] else []
            else
              if k < 14852 then
                if k == 14848 then [.U, .U, .R, .R, .U, .R, .L, .U, .R, .U, .U, .L, .L, .D, .R, .L, .D, .R]
                else if k == 14849 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k < 14853 then
                  if k == 14852 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
                else
                  if k < 14858 then
                    if k == 14853 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R] else []
                  else
                    if k == 14858 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R]
                    else if k == 14859 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R] else []
    else
      if k < 14946 then
        if k < 14900 then
          if k < 14880 then
            if k < 14869 then
              if k < 14863 then
                if k == 14862 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R] else []
              else
                if k < 14865 then
                  if k == 14863 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 14865 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 14868 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k < 14875 then
                if k == 14869 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 14874 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .R] else []
              else
                if k < 14878 then
                  if k == 14875 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .R] else []
                else
                  if k == 14878 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .R]
                  else if k == 14879 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .R] else []
          else
            if k < 14888 then
              if k < 14882 then
                if k == 14880 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 14885 then
                  if k == 14882 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
                else
                  if k == 14885 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .R, .L, .D, .R]
                  else if k == 14887 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
            else
              if k < 14893 then
                if k == 14888 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U]
                else if k == 14890 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 14895 then
                  if k == 14893 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
                else
                  if k < 14897 then
                    if k == 14895 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R] else []
                  else
                    if k == 14897 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R]
                    else if k == 14899 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R] else []
        else
          if k < 14921 then
            if k < 14908 then
              if k < 14902 then
                if k == 14900 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k < 14905 then
                  if k == 14902 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
                else
                  if k == 14905 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                  else if k == 14907 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
            else
              if k < 14913 then
                if k == 14908 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                else if k == 14910 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
              else
                if k < 14915 then
                  if k == 14913 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
                else
                  if k < 14916 then
                    if k == 14915 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R] else []
                  else
                    if k == 14916 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R]
                    else if k == 14918 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
          else
            if k < 14933 then
              if k < 14924 then
                if k == 14921 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R]
                else if k == 14923 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
              else
                if k < 14926 then
                  if k == 14924 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 14926 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R]
                  else if k == 14930 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R] else []
            else
              if k < 14936 then
                if k == 14933 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U]
                else if k == 14935 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k < 14938 then
                  if k == 14936 then [.U, .U, .R, .R, .U, .R, .U, .U, .R, .L, .L, .U, .R, .L, .L, .D, .D, .R, .L, .D, .R] else []
                else
                  if k < 14941 then
                    if k == 14938 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
                  else
                    if k == 14941 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U]
                    else if k == 14943 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 14984 then
          if k < 14963 then
            if k < 14952 then
              if k < 14947 then
                if k == 14946 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U] else []
              else
                if k < 14950 then
                  if k == 14947 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 14950 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .R]
                  else if k == 14951 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 14956 then
                if k == 14952 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .U]
                else if k == 14953 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U] else []
              else
                if k < 14957 then
                  if k == 14956 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U] else []
                else
                  if k == 14957 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .U]
                  else if k == 14962 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
          else
            if k < 14972 then
              if k < 14967 then
                if k == 14963 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 14966 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
              else
                if k < 14968 then
                  if k == 14967 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 14968 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R]
                  else if k == 14969 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .D, .L, .U] else []
            else
              if k < 14976 then
                if k == 14972 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .D, .L, .U]
                else if k == 14973 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R] else []
              else
                if k < 14978 then
                  if k == 14976 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R] else []
                else
                  if k < 14981 then
                    if k == 14978 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R, .U, .R, .L, .U] else []
                  else
                    if k == 14981 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .U]
                    else if k == 14983 then [.U, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U] else []
        else
          if k < 15004 then
            if k < 14993 then
              if k < 14986 then
                if k == 14984 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 14989 then
                  if k == 14986 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 14989 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
                  else if k == 14991 then [.U, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 14996 then
                if k == 14993 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                else if k == 14995 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U] else []
              else
                if k < 14998 then
                  if k == 14996 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
                else
                  if k < 15001 then
                    if k == 14998 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U] else []
                  else
                    if k == 15001 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
                    else if k == 15003 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U] else []
          else
            if k < 15013 then
              if k < 15008 then
                if k == 15004 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                else if k == 15006 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .L, .U] else []
              else
                if k < 15009 then
                  if k == 15008 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 15009 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                  else if k == 15012 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 15022 then
                if k < 15018 then
                  if k == 15013 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 15018 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R]
                  else if k == 15019 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k < 15023 then
                  if k == 15022 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U] else []
                else
                  if k < 15024 then
                    if k == 15023 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
                  else
                    if k == 15024 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                    else if k == 15025 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
  else
    if k < 15195 then
      if k < 15108 then
        if k < 15065 then
          if k < 15047 then
            if k < 15038 then
              if k < 15029 then
                if k == 15028 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 15034 then
                  if k == 15029 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
                else
                  if k == 15034 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R]
                  else if k == 15035 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R] else []
            else
              if k < 15042 then
                if k == 15038 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U]
                else if k == 15039 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
              else
                if k < 15043 then
                  if k == 15042 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
                else
                  if k == 15043 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .U, .D, .R]
                  else if k == 15046 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R] else []
          else
            if k < 15053 then
              if k < 15048 then
                if k == 15047 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
              else
                if k < 15049 then
                  if k == 15048 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
                else
                  if k == 15049 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R]
                  else if k == 15052 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 15059 then
                if k == 15053 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U]
                else if k == 15058 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
              else
                if k < 15062 then
                  if k == 15059 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
                else
                  if k < 15063 then
                    if k == 15062 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
                  else
                    if k == 15063 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
                    else if k == 15064 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 15086 then
            if k < 15075 then
              if k < 15068 then
                if k == 15065 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
              else
                if k < 15069 then
                  if k == 15068 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
                else
                  if k == 15069 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U]
                  else if k == 15073 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .U, .L, .U, .D, .L, .U] else []
            else
              if k < 15078 then
                if k == 15075 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .L, .U]
                else if k == 15076 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .D, .L, .U] else []
              else
                if k < 15081 then
                  if k == 15078 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .L, .U] else []
                else
                  if k < 15083 then
                    if k == 15081 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U, .U] else []
                  else
                    if k == 15083 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
                    else if k == 15084 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U, .U] else []
          else
            if k < 15096 then
              if k < 15090 then
                if k == 15086 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
                else if k == 15088 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
              else
                if k < 15093 then
                  if k == 15090 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U, .U] else []
                else
                  if k == 15093 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U]
                  else if k == 15095 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
            else
              if k < 15101 then
                if k == 15096 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U]
                else if k == 15098 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .D, .L, .U, .D, .L, .U] else []
              else
                if k < 15103 then
                  if k == 15101 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
                else
                  if k < 15105 then
                    if k == 15103 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
                  else
                    if k == 15105 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
                    else if k == 15107 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R] else []
      else
        if k < 15149 then
          if k < 15128 then
            if k < 15116 then
              if k < 15110 then
                if k == 15108 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 15113 then
                  if k == 15110 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R] else []
                else
                  if k == 15113 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                  else if k == 15115 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U] else []
            else
              if k < 15122 then
                if k == 15116 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R]
                else if k == 15118 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U] else []
              else
                if k < 15125 then
                  if k == 15122 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R] else []
                else
                  if k == 15125 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                  else if k == 15127 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k < 15139 then
              if k < 15133 then
                if k == 15128 then [.U, .U, .R, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R]
                else if k == 15130 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U] else []
              else
                if k < 15135 then
                  if k == 15133 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 15135 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U]
                  else if k == 15138 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
            else
              if k < 15143 then
                if k == 15139 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R]
                else if k == 15142 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
              else
                if k < 15144 then
                  if k == 15143 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
                else
                  if k < 15145 then
                    if k == 15144 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U] else []
                  else
                    if k == 15145 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                    else if k == 15148 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
        else
          if k < 15169 then
            if k < 15159 then
              if k < 15154 then
                if k == 15149 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U] else []
              else
                if k < 15155 then
                  if k == 15154 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
                else
                  if k == 15155 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R]
                  else if k == 15158 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
            else
              if k < 15161 then
                if k == 15159 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R]
                else if k == 15160 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
              else
                if k < 15164 then
                  if k == 15161 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
                else
                  if k < 15165 then
                    if k == 15164 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
                  else
                    if k == 15165 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R]
                    else if k == 15168 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R] else []
          else
            if k < 15182 then
              if k < 15173 then
                if k == 15169 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R]
                else if k == 15172 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
              else
                if k < 15178 then
                  if k == 15173 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
                else
                  if k == 15178 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R]
                  else if k == 15179 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U] else []
            else
              if k < 15185 then
                if k == 15182 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
                else if k == 15183 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 15188 then
                  if k == 15185 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
                else
                  if k < 15189 then
                    if k == 15188 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
                  else
                    if k == 15189 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U]
                    else if k == 15194 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
    else
      if k < 15276 then
        if k < 15235 then
          if k < 15213 then
            if k < 15202 then
              if k < 15198 then
                if k == 15195 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
              else
                if k < 15199 then
                  if k == 15198 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 15199 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R]
                  else if k == 15200 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R] else []
            else
              if k < 15207 then
                if k == 15202 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .U, .D, .L, .U]
                else if k == 15205 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R] else []
              else
                if k < 15208 then
                  if k == 15207 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
                else
                  if k == 15208 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .D, .L, .L, .U]
                  else if k == 15210 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
          else
            if k < 15222 then
              if k < 15217 then
                if k == 15213 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .U, .D, .L, .L, .U]
                else if k == 15215 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
              else
                if k < 15219 then
                  if k == 15217 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
                else
                  if k == 15219 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                  else if k == 15220 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
            else
              if k < 15227 then
                if k == 15222 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                else if k == 15225 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .L, .U] else []
              else
                if k < 15228 then
                  if k == 15227 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k < 15230 then
                    if k == 15228 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .L, .U] else []
                  else
                    if k == 15230 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U]
                    else if k == 15234 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R, .U, .R, .L, .U, .U] else []
        else
          if k < 15255 then
            if k < 15241 then
              if k < 15238 then
                if k == 15235 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 15239 then
                  if k == 15238 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L, .U, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 15239 then [.U, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .U]
                  else if k == 15240 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R] else []
            else
              if k < 15245 then
                if k == 15241 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                else if k == 15244 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k < 15250 then
                  if k == 15245 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
                else
                  if k < 15251 then
                    if k == 15250 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .R, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R] else []
                  else
                    if k == 15251 then [.U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U, .U]
                    else if k == 15254 then [.U, .U, .R, .R, .U, .R, .L, .L, .U, .U, .R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U, .U] else []
          else
            if k < 15265 then
              if k < 15257 then
                if k == 15255 then [.U, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R]
                else if k == 15256 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 15260 then
                  if k == 15257 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
                else
                  if k == 15260 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R]
                  else if k == 15261 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
            else
              if k < 15268 then
                if k == 15265 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
                else if k == 15267 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R] else []
              else
                if k < 15270 then
                  if k == 15268 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
                else
                  if k < 15273 then
                    if k == 15270 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
                  else
                    if k == 15273 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                    else if k == 15275 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
      else
        if k < 15316 then
          if k < 15295 then
            if k < 15285 then
              if k < 15278 then
                if k == 15276 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
              else
                if k < 15280 then
                  if k == 15278 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
                else
                  if k == 15280 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                  else if k == 15282 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
            else
              if k < 15288 then
                if k == 15285 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                else if k == 15287 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
              else
                if k < 15290 then
                  if k == 15288 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 15290 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R]
                  else if k == 15293 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
          else
            if k < 15304 then
              if k < 15298 then
                if k == 15295 then [.U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R]
                else if k == 15296 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R] else []
              else
                if k < 15301 then
                  if k == 15298 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
                else
                  if k == 15301 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U]
                  else if k == 15303 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
            else
              if k < 15309 then
                if k == 15304 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R, .R]
                else if k == 15306 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R] else []
              else
                if k < 15311 then
                  if k == 15309 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
                else
                  if k < 15313 then
                    if k == 15311 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
                  else
                    if k == 15313 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R]
                    else if k == 15315 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
        else
          if k < 15338 then
            if k < 15324 then
              if k < 15318 then
                if k == 15316 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R] else []
              else
                if k < 15321 then
                  if k == 15318 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
                else
                  if k == 15321 then [.U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R]
                  else if k == 15323 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .L, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
            else
              if k < 15328 then
                if k == 15324 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R]
                else if k == 15326 then [.U, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
              else
                if k < 15329 then
                  if k == 15328 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
                else
                  if k < 15332 then
                    if k == 15329 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .L, .L, .U, .R, .U, .D, .R, .U, .U] else []
                  else
                    if k == 15332 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .U, .D, .R, .U, .U]
                    else if k == 15333 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
          else
            if k < 15345 then
              if k < 15342 then
                if k == 15338 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U, .U]
                else if k == 15339 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
              else
                if k < 15343 then
                  if k == 15342 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
                else
                  if k == 15343 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 15344 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
            else
              if k < 15354 then
                if k < 15348 then
                  if k == 15345 then [.U, .U, .R, .R, .L, .U, .U, .L, .D, .R, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
                else
                  if k == 15348 then [.U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U]
                  else if k == 15349 then [.U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
              else
                if k < 15355 then
                  if k == 15354 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U] else []
                else
                  if k < 15358 then
                    if k == 15355 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
                  else
                    if k == 15358 then [.U, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U]
                    else if k == 15359 then [.U, .U, .R, .U, .D, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
def lookupEnd2_s3 (k : Nat) : List CMove :=
  if k < 7685 then
    if k < 7201 then
      if k < 3617 then
        if k == 3584 then [.U, .R, .L, .U]
        else if k == 3616 then [.U, .R, .L, .U, .U] else []
      else
        if k < 7168 then
          if k == 3617 then [.U, .R, .L, .U, .D, .R] else []
        else
          if k < 7170 then
            if k == 7168 then [.U, .R, .L, .U, .R, .U, .D, .R] else []
          else
            if k == 7170 then [.U, .R, .L, .U, .R, .R, .L, .U, .U]
            else if k == 7200 then [.U, .R, .L, .U, .R, .U, .D, .L, .U] else []
    else
      if k < 7265 then
        if k < 7234 then
          if k == 7201 then [.U, .R, .R, .L, .U, .L, .U, .D, .R, .U] else []
        else
          if k == 7234 then [.U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
          else if k == 7235 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
      else
        if k < 7267 then
          if k == 7265 then [.U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
        else
          if k < 7680 then
            if k == 7267 then [.U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
          else
            if k == 7680 then [.U, .R, .L, .U, .R, .U, .R, .L, .D, .R]
            else if k == 7682 then [.U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
  else
    if k < 7746 then
      if k < 7712 then
        if k == 7685 then [.U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R]
        else if k == 7687 then [.U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
      else
        if k < 7713 then
          if k == 7712 then [.U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R] else []
        else
          if k < 7716 then
            if k == 7713 then [.U, .U, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
          else
            if k == 7716 then [.U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R]
            else if k == 7717 then [.U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
    else
      if k < 7751 then
        if k < 7747 then
          if k == 7746 then [.U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R] else []
        else
          if k == 7747 then [.U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .R]
          else if k == 7750 then [.U, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
      else
        if k < 7779 then
          if k == 7751 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R]
          else if k == 7777 then [.U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
        else
          if k < 7780 then
            if k == 7779 then [.U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R] else []
          else
            if k == 7780 then [.U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R]
            else if k == 7782 then [.U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
def lookupEnd2_s4 (k : Nat) : List CMove :=
  if k < 7202 then
    if k < 7170 then
      if k == 3616 then [.R, .R, .U, .D, .D, .R] else []
    else
      if k < 7171 then
        if k == 7170 then [.R, .R, .U, .R, .R, .L, .D, .D, .L, .U] else []
      else
        if k == 7171 then [.R, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R]
        else if k == 7200 then [.R, .R, .U, .D, .D, .R, .U, .U, .R, .R] else []
  else
    if k < 7235 then
      if k == 7202 then [.R, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R]
      else if k == 7233 then [.R, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R] else []
    else
      if k < 7264 then
        if k == 7235 then [.R, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R] else []
      else
        if k == 7264 then [.R, .R, .U, .D, .D, .R, .U, .U, .R, .L, .U]
        else if k == 7265 then [.R, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R] else []
def lookupEnd2_s5 (k : Nat) : List CMove :=
  if k < 7203 then
    if k < 7170 then
      if k == 3617 then [.R, .U, .D, .R, .L, .D, .R] else []
    else
      if k < 7171 then
        if k == 7170 then [.R, .U, .R, .R, .L, .D, .D, .L, .U, .R] else []
      else
        if k == 7171 then [.R, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R]
        else if k == 7201 then [.R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R] else []
  else
    if k < 7234 then
      if k == 7203 then [.R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R]
      else if k == 7232 then [.R, .U, .D, .R, .U, .R, .L, .D, .D, .R] else []
    else
      if k < 7264 then
        if k == 7234 then [.R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R] else []
      else
        if k == 7264 then [.R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R]
        else if k == 7265 then [.R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
def lookupEnd2_s6 (k : Nat) : List CMove :=
  if k < 7202 then
    if k < 7170 then
      if k == 3616 then [.U, .U, .R, .L, .D, .R] else []
    else
      if k < 7171 then
        if k == 7170 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
      else
        if k == 7171 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R]
        else if k == 7200 then [.U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
  else
    if k < 7235 then
      if k == 7202 then [.U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
      else if k == 7233 then [.U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
    else
      if k < 7264 then
        if k == 7235 then [.U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
      else
        if k == 7264 then [.U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
        else if k == 7265 then [.U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
def lookupEnd2_s7 (k : Nat) : List CMove :=
  if k < 7203 then
    if k < 7168 then
      if k == 3584 then [.U, .R, .L, .D, .R] else []
    else
      if k < 7170 then
        if k == 7168 then [.U, .D, .R, .U, .R, .L, .U, .R, .R] else []
      else
        if k == 7170 then [.U, .U, .R, .R, .L, .D, .R, .L, .D, .R]
        else if k == 7202 then [.U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
  else
    if k < 7233 then
      if k == 7203 then [.U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
      else if k == 7232 then [.U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
    else
      if k < 7265 then
        if k == 7233 then [.U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
      else
        if k == 7265 then [.U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R]
        else if k == 7267 then [.U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
def lookupEnd2_s8 (k : Nat) : List CMove :=
  if k < 7683 then
    if k < 7171 then
      if k < 4099 then
        if k == 3585 then [.R, .R, .U, .D, .L, .U]
        else if k == 4097 then [.R, .U, .R, .D, .R, .L, .U, .R] else []
      else
        if k < 4130 then
          if k == 4099 then [.R, .U, .R, .D, .R, .L, .U, .R, .R] else []
        else
          if k < 4131 then
            if k == 4130 then [.R, .U, .R, .U, .D, .R, .L, .D, .R] else []
          else
            if k == 4131 then [.R, .U, .R, .U, .D, .R, .L, .D, .R, .R]
            else if k == 7169 then [.R, .R, .L, .U, .R, .U, .D, .R, .U, .U] else []
    else
      if k < 7232 then
        if k < 7202 then
          if k == 7171 then [.R, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
        else
          if k == 7202 then [.R, .R, .U, .R, .U, .D, .L, .U, .D, .L, .U]
          else if k == 7203 then [.R, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U, .U] else []
      else
        if k < 7264 then
          if k == 7232 then [.R, .U, .R, .R, .U, .D, .D, .L, .U, .U]
          else if k == 7233 then [.R, .R, .R, .U, .U, .D, .L, .U, .D, .L, .U] else []
        else
          if k < 7266 then
            if k == 7264 then [.R, .U, .R, .R, .U, .D, .D, .L, .U, .U, .U] else []
          else
            if k == 7266 then [.R, .U, .R, .R, .L, .U, .D, .D, .R, .U, .U, .U]
            else if k == 7681 then [.R, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .U] else []
  else
    if k < 7744 then
      if k < 7714 then
        if k < 7684 then
          if k == 7683 then [.R, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R] else []
        else
          if k == 7684 then [.R, .U, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R]
          else if k == 7686 then [.R, .U, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
      else
        if k < 7715 then
          if k == 7714 then [.R, .U, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R] else []
        else
          if k < 7718 then
            if k == 7715 then [.R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .L, .D, .R, .R] else []
          else
            if k == 7718 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R]
            else if k == 7719 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
    else
      if k < 7749 then
        if k < 7745 then
          if k == 7744 then [.R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R] else []
        else
          if k == 7745 then [.R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R, .R]
          else if k == 7748 then [.R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R] else []
      else
        if k < 7778 then
          if k == 7749 then [.R, .U, .R, .U, .D, .R, .D, .R, .L, .U, .U, .R, .R, .R]
          else if k == 7776 then [.R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
          else
            if k == 7781 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R]
            else if k == 7783 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
def lookupEnd2_s9 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7170 then
        if k == 3584 then [.R, .U, .D, .L, .U]
        else if k == 7168 then [.R, .L, .U, .R, .U, .D, .R, .U, .U] else []
      else
        if k < 7202 then
          if k == 7170 then [.R, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
        else
          if k == 7202 then [.R, .L, .U, .R, .R, .U, .D, .L, .U, .U, .U]
          else if k == 7203 then [.R, .R, .L, .U, .R, .U, .D, .L, .U, .D, .L, .U] else []
    else
      if k < 7267 then
        if k < 7233 then
          if k == 7232 then [.R, .R, .U, .U, .D, .L, .U, .D, .L, .U] else []
        else
          if k == 7233 then [.R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U]
          else if k == 7265 then [.R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
      else
        if k < 7680 then
          if k == 7267 then [.R, .R, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U] else []
        else
          if k < 7682 then
            if k == 7680 then [.U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .U] else []
          else
            if k == 7682 then [.U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .U, .R]
            else if k == 7685 then [.U, .R, .U, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R] else []
  else
    if k < 7745 then
      if k < 7715 then
        if k == 7687 then [.U, .R, .U, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R]
        else if k == 7714 then [.U, .R, .U, .D, .R, .U, .R, .L, .D, .L, .D, .R, .R] else []
      else
        if k < 7718 then
          if k == 7715 then [.U, .R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
        else
          if k < 7719 then
            if k == 7718 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
          else
            if k == 7719 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R]
            else if k == 7744 then [.U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R, .R] else []
    else
      if k < 7777 then
        if k < 7748 then
          if k == 7745 then [.U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R, .R, .R] else []
        else
          if k == 7748 then [.U, .R, .U, .D, .R, .D, .R, .L, .U, .U, .R, .R, .R]
          else if k == 7749 then [.U, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
      else
        if k < 7779 then
          if k == 7777 then [.U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R] else []
        else
          if k < 7780 then
            if k == 7779 then [.U, .R, .U, .D, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
          else
            if k == 7780 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R]
            else if k == 7782 then [.U, .R, .U, .U, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
def lookupEnd2_s10 (k : Nat) : List CMove :=
  if k < 15031 then
    if k < 14862 then
      if k < 11373 then
        if k < 11302 then
          if k < 11265 then
            if k < 7203 then
              if k < 7169 then
                if k == 3585 then [.U, .U, .R, .L, .L, .U] else []
              else
                if k < 7171 then
                  if k == 7169 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .U] else []
                else
                  if k == 7171 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R]
                  else if k == 7202 then [.U, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
            else
              if k < 7233 then
                if k == 7203 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U]
                else if k == 7232 then [.U, .U, .R, .U, .U, .D, .L, .L, .D, .R] else []
              else
                if k < 7264 then
                  if k == 7233 then [.U, .U, .R, .R, .L, .U, .U, .D, .L, .L, .U] else []
                else
                  if k == 7264 then [.U, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U]
                  else if k == 7266 then [.U, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
          else
            if k < 11273 then
              if k < 11267 then
                if k == 11265 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .L, .L, .U, .R, .R] else []
              else
                if k < 11268 then
                  if k == 11267 then [.U, .U, .R, .U, .D, .L, .L, .U, .R, .R, .R, .U, .R, .L, .U, .R, .R] else []
                else
                  if k == 11268 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .L, .L, .L, .U, .R, .R]
                  else if k == 11270 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .R, .U, .R, .R] else []
            else
              if k < 11276 then
                if k == 11273 then [.U, .U, .R, .U, .R, .D, .R, .L, .U, .L, .U, .L, .L, .U, .R, .R, .R]
                else if k == 11275 then [.U, .U, .R, .U, .D, .L, .L, .U, .R, .R, .R, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k < 11278 then
                  if k == 11276 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .L, .L, .L, .U, .R, .R, .R] else []
                else
                  if k < 11298 then
                    if k == 11278 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .R, .U, .R, .R, .R] else []
                  else
                    if k == 11298 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .L, .L, .D, .R, .R]
                    else if k == 11299 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 11333 then
            if k < 11308 then
              if k < 11303 then
                if k == 11302 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .R, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 11304 then
                  if k == 11303 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .R, .D, .R, .L, .D, .R, .R, .R] else []
                else
                  if k == 11304 then [.U, .U, .U, .R, .U, .L, .L, .U, .R, .R, .R, .D, .D, .L, .D, .R, .R]
                  else if k == 11305 then [.U, .U, .U, .R, .U, .L, .L, .U, .R, .R, .R, .D, .D, .L, .D, .R, .R, .R] else []
            else
              if k < 11328 then
                if k == 11308 then [.U, .U, .U, .R, .U, .R, .U, .L, .L, .L, .D, .R, .R, .D, .R, .D, .R, .R]
                else if k == 11309 then [.U, .U, .U, .R, .U, .R, .U, .L, .L, .L, .D, .R, .R, .D, .R, .D, .R, .R, .R] else []
              else
                if k < 11329 then
                  if k == 11328 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .L, .L, .D, .R] else []
                else
                  if k == 11329 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .L, .L, .D, .R, .R]
                  else if k == 11332 then [.U, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .R, .D, .R, .L, .D, .R] else []
          else
            if k < 11360 then
              if k < 11339 then
                if k == 11333 then [.U, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .R, .D, .R, .L, .D, .R, .R]
                else if k == 11338 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .L, .L, .D, .R] else []
              else
                if k < 11342 then
                  if k == 11339 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .L, .L, .D, .R, .R] else []
                else
                  if k == 11342 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .L, .L, .L, .D, .R, .R, .R, .D, .R]
                  else if k == 11343 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .L, .L, .L, .D, .R, .R, .R, .D, .R, .R] else []
            else
              if k < 11365 then
                if k == 11360 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .D, .R, .L, .U]
                else if k == 11362 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .D, .R, .L, .U, .R] else []
              else
                if k < 11367 then
                  if k == 11365 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .L, .L, .L, .U, .R] else []
                else
                  if k < 11368 then
                    if k == 11367 then [.U, .U, .U, .R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .L, .L, .L, .U, .R, .R] else []
                  else
                    if k == 11368 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .L, .L, .U]
                    else if k == 11370 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .L, .L, .U, .R] else []
      else
        if k < 11461 then
          if k < 11405 then
            if k < 11398 then
              if k < 11375 then
                if k == 11373 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .L, .L, .L, .U] else []
              else
                if k < 11394 then
                  if k == 11375 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .L, .L, .L, .U, .R] else []
                else
                  if k == 11394 then [.U, .U, .R, .R, .U, .U, .D, .R, .L, .L, .U, .U, .L, .L, .D, .R, .R]
                  else if k == 11395 then [.U, .U, .R, .U, .D, .L, .L, .U, .R, .R, .R, .U, .U, .R, .L, .D, .R, .R] else []
            else
              if k < 11400 then
                if k == 11398 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .L, .D, .R]
                else if k == 11399 then [.U, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .L, .D, .R, .R] else []
              else
                if k < 11401 then
                  if k == 11400 then [.U, .U, .R, .U, .U, .L, .L, .U, .R, .R, .R, .D, .D, .R, .L, .D, .R] else []
                else
                  if k == 11401 then [.U, .U, .R, .U, .U, .L, .L, .U, .R, .R, .R, .D, .D, .R, .L, .D, .R, .R]
                  else if k == 11404 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .L, .D, .R, .R, .R] else []
          else
            if k < 11433 then
              if k < 11427 then
                if k == 11405 then [.U, .U, .R, .U, .R, .U, .U, .L, .L, .L, .D, .R, .R, .R, .D, .L, .D, .R, .R]
                else if k == 11425 then [.U, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .L, .L, .L, .U] else []
              else
                if k < 11428 then
                  if k == 11427 then [.U, .U, .U, .R, .U, .D, .L, .L, .D, .R, .R, .R, .U, .U, .R, .L, .U, .R, .R] else []
                else
                  if k == 11428 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .R, .D, .D, .R, .L, .U, .R]
                  else if k == 11430 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .R, .D, .D, .R, .L, .U, .R, .R] else []
            else
              if k < 11436 then
                if k == 11433 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .L, .L, .L, .U, .R]
                else if k == 11435 then [.U, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .L, .L, .L, .U, .R, .R] else []
              else
                if k < 11438 then
                  if k == 11436 then [.U, .U, .U, .R, .U, .D, .R, .D, .R, .L, .U, .U, .L, .L, .L, .U, .R, .R, .R] else []
                else
                  if k < 11456 then
                    if k == 11438 then [.U, .U, .U, .R, .U, .R, .U, .L, .L, .L, .D, .R, .R, .D, .R, .D, .R, .L, .U, .R] else []
                  else
                    if k == 11456 then [.U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .U, .U, .U, .R, .R]
                    else if k == 11458 then [.U, .U, .R, .U, .D, .R, .U, .U, .D, .R, .L, .L, .U, .L, .L, .U, .R, .R] else []
        else
          if k < 11498 then
            if k < 11469 then
              if k < 11463 then
                if k == 11461 then [.U, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .R, .D, .D, .R, .L, .U, .R, .R] else []
              else
                if k < 11464 then
                  if k == 11463 then [.U, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .R, .D, .D, .R, .L, .U, .R, .R, .R] else []
                else
                  if k == 11464 then [.U, .U, .R, .U, .U, .L, .L, .U, .R, .R, .R, .D, .D, .D, .L, .U, .R, .R]
                  else if k == 11466 then [.U, .U, .R, .U, .U, .L, .L, .U, .R, .R, .R, .D, .D, .D, .L, .U, .R, .R, .R] else []
            else
              if k < 11488 then
                if k == 11469 then [.U, .U, .R, .U, .U, .R, .U, .L, .L, .L, .D, .R, .R, .D, .R, .D, .R, .L, .U, .R]
                else if k == 11471 then [.U, .U, .R, .U, .U, .U, .R, .R, .L, .D, .L, .L, .L, .D, .R, .R, .R, .D, .R, .L, .U] else []
              else
                if k < 11489 then
                  if k == 11488 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .U, .D, .D, .R, .R] else []
                else
                  if k < 11492 then
                    if k == 11489 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .U, .D, .D, .R, .R, .R] else []
                  else
                    if k == 11492 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .D, .R, .D, .R, .L, .U, .U, .R]
                    else if k == 11493 then [.U, .U, .U, .R, .U, .U, .L, .L, .D, .R, .R, .R, .U, .D, .D, .L, .D, .R, .R, .R] else []
          else
            if k < 14851 then
              if k < 11502 then
                if k == 11498 then [.U, .U, .U, .R, .U, .U, .D, .L, .L, .U, .R, .R, .R, .D, .D, .R, .L, .D, .R, .R]
                else if k == 11499 then [.U, .U, .U, .R, .U, .U, .D, .L, .L, .U, .R, .R, .R, .D, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k < 11503 then
                  if k == 11502 then [.U, .U, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .L, .L, .D, .R, .R] else []
                else
                  if k == 11503 then [.U, .U, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .L, .L, .D, .R, .R, .R]
                  else if k == 14849 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
            else
              if k < 14854 then
                if k == 14851 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R]
                else if k == 14852 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
              else
                if k < 14857 then
                  if k == 14854 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
                else
                  if k < 14859 then
                    if k == 14857 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R] else []
                  else
                    if k == 14859 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U]
                    else if k == 14860 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R] else []
    else
      if k < 14946 then
        if k < 14903 then
          if k < 14883 then
            if k < 14872 then
              if k < 14866 then
                if k == 14862 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R] else []
              else
                if k < 14869 then
                  if k == 14866 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R] else []
                else
                  if k == 14869 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U]
                  else if k == 14871 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R] else []
            else
              if k < 14877 then
                if k == 14872 then [.U, .U, .R, .R, .U, .R, .U, .U, .R, .L, .L, .U, .R, .L, .L, .D, .D, .L, .L, .D, .R]
                else if k == 14874 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
              else
                if k < 14879 then
                  if k == 14877 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
                else
                  if k == 14879 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                  else if k == 14882 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
          else
            if k < 14889 then
              if k < 14886 then
                if k == 14883 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 14887 then
                  if k == 14886 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k == 14887 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                  else if k == 14888 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R] else []
            else
              if k < 14893 then
                if k == 14889 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U]
                else if k == 14892 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 14898 then
                  if k == 14893 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .U] else []
                else
                  if k < 14899 then
                    if k == 14898 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
                  else
                    if k == 14899 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                    else if k == 14902 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U] else []
        else
          if k < 14923 then
            if k < 14909 then
              if k < 14904 then
                if k == 14903 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 14905 then
                  if k == 14904 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .R] else []
                else
                  if k == 14905 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .D, .L, .U]
                  else if k == 14908 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .R] else []
            else
              if k < 14913 then
                if k == 14909 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R]
                else if k == 14912 then [.U, .U, .R, .U, .U, .R, .U, .R, .U, .R, .L, .D, .L, .D, .L, .D, .L, .L, .D, .R] else []
              else
                if k < 14916 then
                  if k == 14913 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U] else []
                else
                  if k < 14917 then
                    if k == 14916 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
                  else
                    if k == 14917 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .R]
                    else if k == 14922 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .U, .R, .U, .D, .R] else []
          else
            if k < 14933 then
              if k < 14927 then
                if k == 14923 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .U]
                else if k == 14926 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R, .U, .U, .R, .R] else []
              else
                if k < 14929 then
                  if k == 14927 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U] else []
                else
                  if k == 14929 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U]
                  else if k == 14932 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k < 14939 then
                if k == 14933 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 14938 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .U, .R, .U, .D, .R, .R] else []
              else
                if k < 14942 then
                  if k == 14939 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .R] else []
                else
                  if k < 14943 then
                    if k == 14942 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R, .U, .U, .R, .R, .R] else []
                  else
                    if k == 14943 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .R, .L, .L, .D, .L, .U]
                    else if k == 14944 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R] else []
      else
        if k < 14985 then
          if k < 14964 then
            if k < 14954 then
              if k < 14949 then
                if k == 14946 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U] else []
              else
                if k < 14951 then
                  if k == 14949 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 14951 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U]
                  else if k == 14952 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
            else
              if k < 14959 then
                if k == 14954 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R]
                else if k == 14957 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U] else []
              else
                if k < 14961 then
                  if k == 14959 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 14961 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R]
                  else if k == 14963 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R] else []
          else
            if k < 14974 then
              if k < 14969 then
                if k == 14964 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R]
                else if k == 14966 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
              else
                if k < 14971 then
                  if k == 14969 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 14971 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                  else if k == 14972 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 14979 then
                if k == 14974 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U]
                else if k == 14978 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
              else
                if k < 14982 then
                  if k == 14979 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R] else []
                else
                  if k < 14983 then
                    if k == 14982 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R] else []
                  else
                    if k == 14983 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                    else if k == 14984 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
        else
          if k < 15005 then
            if k < 14995 then
              if k < 14988 then
                if k == 14985 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
              else
                if k < 14989 then
                  if k == 14988 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R, .R] else []
                else
                  if k == 14989 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U]
                  else if k == 14994 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 14999 then
                if k == 14995 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 14998 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
              else
                if k < 15000 then
                  if k == 14999 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k < 15001 then
                    if k == 15000 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
                  else
                    if k == 15001 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R]
                    else if k == 15004 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
          else
            if k < 15017 then
              if k < 15011 then
                if k == 15005 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U]
                else if k == 15009 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .D, .L, .U] else []
              else
                if k < 15012 then
                  if k == 15011 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .L, .U] else []
                else
                  if k == 15012 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U]
                  else if k == 15014 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .U] else []
            else
              if k < 15022 then
                if k < 15019 then
                  if k == 15017 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U, .U] else []
                else
                  if k == 15019 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
                  else if k == 15020 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 15024 then
                  if k == 15022 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U] else []
                else
                  if k < 15026 then
                    if k == 15024 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U] else []
                  else
                    if k == 15026 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R]
                    else if k == 15029 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
  else
    if k < 15197 then
      if k < 15109 then
        if k < 15068 then
          if k < 15048 then
            if k < 15039 then
              if k < 15032 then
                if k == 15031 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
              else
                if k < 15034 then
                  if k == 15032 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .L, .U] else []
                else
                  if k == 15034 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
                  else if k == 15037 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
            else
              if k < 15042 then
                if k == 15039 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R]
                else if k == 15040 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R] else []
              else
                if k < 15045 then
                  if k == 15042 then [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R, .U, .R, .L, .U] else []
                else
                  if k == 15045 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .U, .D, .L, .U]
                  else if k == 15047 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .U, .D, .L, .U] else []
          else
            if k < 15057 then
              if k < 15050 then
                if k == 15048 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 15053 then
                  if k == 15050 then [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R, .U, .R, .L, .D, .R] else []
                else
                  if k == 15053 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U]
                  else if k == 15055 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U, .U] else []
            else
              if k < 15060 then
                if k == 15057 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .U, .D, .L, .U, .U, .U]
                else if k == 15059 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
              else
                if k < 15062 then
                  if k == 15060 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
                else
                  if k < 15065 then
                    if k == 15062 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R, .U, .L, .U, .R, .R, .L, .U] else []
                  else
                    if k == 15065 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .L, .U, .R, .U, .D, .L, .U, .D, .L, .U]
                    else if k == 15067 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
        else
          if k < 15088 then
            if k < 15076 then
              if k < 15070 then
                if k == 15068 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k < 15072 then
                  if k == 15070 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R, .U, .U, .R, .L, .L, .U] else []
                else
                  if k == 15072 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R]
                  else if k == 15073 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k < 15082 then
                if k == 15076 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .R, .R]
                else if k == 15077 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k < 15083 then
                  if k == 15082 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
                else
                  if k < 15086 then
                    if k == 15083 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .D, .R, .U, .R, .L, .U, .R, .R] else []
                  else
                    if k == 15086 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U]
                    else if k == 15087 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R] else []
          else
            if k < 15099 then
              if k < 15092 then
                if k == 15088 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                else if k == 15089 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
              else
                if k < 15093 then
                  if k == 15092 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 15093 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                  else if k == 15098 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
            else
              if k < 15103 then
                if k == 15099 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R]
                else if k == 15102 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
              else
                if k < 15104 then
                  if k == 15103 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .U, .D, .R, .D, .R, .L, .U, .R, .R] else []
                else
                  if k < 15105 then
                    if k == 15104 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R] else []
                  else
                    if k == 15105 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R]
                    else if k == 15108 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
      else
        if k < 15153 then
          if k < 15131 then
            if k < 15119 then
              if k < 15114 then
                if k == 15109 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
              else
                if k < 15115 then
                  if k == 15114 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
                else
                  if k == 15115 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U]
                  else if k == 15118 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 15124 then
                if k == 15119 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                else if k == 15121 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
              else
                if k < 15125 then
                  if k == 15124 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
                else
                  if k == 15125 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U]
                  else if k == 15130 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
          else
            if k < 15141 then
              if k < 15135 then
                if k == 15131 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R]
                else if k == 15134 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k < 15136 then
                  if k == 15135 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
                else
                  if k == 15136 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R]
                  else if k == 15138 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
            else
              if k < 15144 then
                if k == 15141 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R]
                else if k == 15143 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 15146 then
                  if k == 15144 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U] else []
                else
                  if k < 15149 then
                    if k == 15146 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
                  else
                    if k == 15149 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .D, .L, .L, .U]
                    else if k == 15151 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
        else
          if k < 15172 then
            if k < 15161 then
              if k < 15155 then
                if k == 15153 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
              else
                if k < 15156 then
                  if k == 15155 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
                else
                  if k == 15156 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R]
                  else if k == 15158 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
            else
              if k < 15164 then
                if k == 15161 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .L, .U]
                else if k == 15163 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
              else
                if k < 15166 then
                  if k == 15164 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U] else []
                else
                  if k < 15169 then
                    if k == 15166 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                  else
                    if k == 15169 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .U, .D, .L, .U]
                    else if k == 15171 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R] else []
          else
            if k < 15182 then
              if k < 15177 then
                if k == 15172 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R]
                else if k == 15174 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R, .U, .U, .R, .L, .D, .R] else []
              else
                if k < 15179 then
                  if k == 15177 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
                else
                  if k == 15179 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .U, .D, .L, .L, .U]
                  else if k == 15180 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 15189 then
                if k == 15182 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .D, .R, .U, .U, .R, .L, .U]
                else if k == 15186 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R] else []
              else
                if k < 15191 then
                  if k == 15189 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
                else
                  if k < 15192 then
                    if k == 15191 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
                  else
                    if k == 15192 then [.U, .U, .R, .U, .U, .U, .L, .L, .U, .R, .R, .R, .D, .R, .D, .R, .L, .D, .D, .L, .U, .R, .R]
                    else if k == 15194 then [.U, .U, .R, .U, .D, .R, .U, .R, .L, .L, .U, .L, .L, .U, .R, .R, .R, .U, .R, .U, .D, .R, .L, .U] else []
    else
      if k < 15278 then
        if k < 15234 then
          if k < 15213 then
            if k < 15206 then
              if k < 15199 then
                if k == 15197 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
              else
                if k < 15202 then
                  if k == 15199 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .L, .U] else []
                else
                  if k == 15202 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R]
                  else if k == 15203 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .U, .R, .L, .D, .D, .R] else []
            else
              if k < 15208 then
                if k == 15206 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U]
                else if k == 15207 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R] else []
              else
                if k < 15209 then
                  if k == 15208 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U] else []
                else
                  if k == 15209 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                  else if k == 15212 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
          else
            if k < 15223 then
              if k < 15218 then
                if k == 15213 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .U] else []
              else
                if k < 15219 then
                  if k == 15218 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R] else []
                else
                  if k == 15219 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R]
                  else if k == 15222 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
            else
              if k < 15225 then
                if k == 15223 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .R, .R]
                else if k == 15224 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R] else []
              else
                if k < 15228 then
                  if k == 15225 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
                else
                  if k < 15229 then
                    if k == 15228 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .R] else []
                  else
                    if k == 15229 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .R]
                    else if k == 15232 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R] else []
        else
          if k < 15254 then
            if k < 15242 then
              if k < 15237 then
                if k == 15234 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
              else
                if k < 15239 then
                  if k == 15237 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
                else
                  if k == 15239 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
                  else if k == 15240 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R, .R] else []
            else
              if k < 15247 then
                if k == 15242 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R]
                else if k == 15245 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
              else
                if k < 15249 then
                  if k == 15247 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
                else
                  if k < 15251 then
                    if k == 15249 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
                  else
                    if k == 15251 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                    else if k == 15252 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R] else []
          else
            if k < 15264 then
              if k < 15259 then
                if k == 15254 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R]
                else if k == 15257 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
              else
                if k < 15260 then
                  if k == 15259 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k == 15260 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R]
                  else if k == 15262 then [.U, .U, .L, .U, .R, .R, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
            else
              if k < 15268 then
                if k == 15264 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .U, .D, .R]
                else if k == 15265 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .L, .L, .U, .R, .U, .D, .R, .U, .U] else []
              else
                if k < 15269 then
                  if k == 15268 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .U] else []
                else
                  if k < 15274 then
                    if k == 15269 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
                  else
                    if k == 15274 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R]
                    else if k == 15275 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
      else
        if k < 15318 then
          if k < 15295 then
            if k < 15284 then
              if k < 15279 then
                if k == 15278 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
              else
                if k < 15280 then
                  if k == 15279 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 15280 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .L, .D, .R, .R, .U, .L, .U, .R, .R, .L, .U, .U]
                  else if k == 15281 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
            else
              if k < 15290 then
                if k == 15284 then [.U, .U, .U, .L, .D, .R, .R, .U, .R, .U, .U, .D, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R]
                else if k == 15285 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
              else
                if k < 15291 then
                  if k == 15290 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
                else
                  if k == 15291 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U]
                  else if k == 15294 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
          else
            if k < 15304 then
              if k < 15299 then
                if k == 15295 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R]
                else if k == 15298 then [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R, .U, .R, .L, .U, .U] else []
              else
                if k < 15302 then
                  if k == 15299 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
                else
                  if k == 15302 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R, .U, .L, .U, .R, .U, .D, .R]
                  else if k == 15303 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .U, .D, .R, .U, .U] else []
            else
              if k < 15308 then
                if k == 15304 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 15305 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U, .U] else []
              else
                if k < 15309 then
                  if k == 15308 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
                else
                  if k < 15314 then
                    if k == 15309 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
                  else
                    if k == 15314 then [.U, .U, .R, .U, .D, .R, .U, .U, .D, .L, .L, .L, .U, .R, .R, .U, .R, .R, .U, .R, .L, .U, .D, .R]
                    else if k == 15315 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U] else []
        else
          if k < 15337 then
            if k < 15324 then
              if k < 15319 then
                if k == 15318 then [.U, .U, .R, .U, .D, .R, .U, .L, .L, .L, .U, .R, .R, .U, .R, .D, .R, .U, .L, .U, .R, .R, .L, .U, .U] else []
              else
                if k < 15320 then
                  if k == 15319 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .D, .R, .U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
                else
                  if k == 15320 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R]
                  else if k == 15321 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .R, .R, .U, .R, .L, .U, .D, .L, .U, .D, .D, .L, .U] else []
            else
              if k < 15329 then
                if k == 15324 then [.U, .U, .L, .U, .R, .R, .U, .D, .D, .R, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R]
                else if k == 15325 then [.U, .U, .R, .L, .L, .U, .R, .R, .U, .R, .L, .U, .D, .R, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U] else []
              else
                if k < 15331 then
                  if k == 15329 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
                else
                  if k < 15332 then
                    if k == 15331 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R] else []
                  else
                    if k == 15332 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
                    else if k == 15334 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
          else
            if k < 15346 then
              if k < 15340 then
                if k == 15337 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                else if k == 15339 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
              else
                if k < 15342 then
                  if k == 15340 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R] else []
                else
                  if k == 15342 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .R, .L, .U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U]
                  else if k == 15344 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
            else
              if k < 15352 then
                if k < 15349 then
                  if k == 15346 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
                else
                  if k == 15349 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U]
                  else if k == 15351 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R] else []
              else
                if k < 15354 then
                  if k == 15352 then [.U, .U, .U, .L, .D, .R, .R, .U, .U, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U] else []
                else
                  if k < 15357 then
                    if k == 15354 then [.U, .U, .U, .R, .L, .L, .D, .R, .R, .U, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
                  else
                    if k == 15357 then [.U, .U, .R, .L, .L, .U, .R, .U, .R, .U, .D, .R, .L, .D, .R, .U, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U]
                    else if k == 15359 then [.U, .U, .R, .L, .L, .U, .R, .R, .L, .U, .R, .U, .D, .R, .L, .U, .R, .U, .U, .D, .R, .U, .D, .R, .L, .D, .R, .R] else []
def lookupEnd2_s11 (k : Nat) : List CMove :=
  if k < 7687 then
    if k < 7232 then
      if k < 7171 then
        if k == 3617 then [.U, .R, .L, .U, .D, .L, .U]
        else if k == 7170 then [.U, .R, .L, .U, .R, .U, .D, .L, .L, .U] else []
      else
        if k < 7201 then
          if k == 7171 then [.U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
        else
          if k == 7201 then [.U, .R, .L, .L, .U, .R, .U, .D, .R, .U, .U]
          else if k == 7203 then [.U, .R, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
    else
      if k < 7265 then
        if k < 7234 then
          if k == 7232 then [.U, .R, .U, .U, .D, .L, .L, .D, .R, .U] else []
        else
          if k == 7234 then [.U, .R, .U, .R, .L, .U, .D, .L, .D, .L, .U]
          else if k == 7264 then [.U, .R, .U, .U, .D, .L, .L, .D, .R, .U, .U] else []
      else
        if k < 7682 then
          if k == 7265 then [.U, .R, .R, .L, .U, .U, .D, .L, .U, .D, .L, .U] else []
        else
          if k < 7683 then
            if k == 7682 then [.U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
          else
            if k == 7683 then [.U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R, .R]
            else if k == 7686 then [.U, .U, .R, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
  else
    if k < 7746 then
      if k < 7715 then
        if k == 7687 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R]
        else if k == 7713 then [.U, .U, .D, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
      else
        if k < 7716 then
          if k == 7715 then [.U, .U, .D, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R] else []
        else
          if k < 7718 then
            if k == 7716 then [.U, .U, .U, .R, .R, .L, .D, .D, .L, .L, .U, .R, .R] else []
          else
            if k == 7718 then [.U, .U, .U, .R, .R, .L, .D, .D, .L, .L, .U, .R, .R, .R]
            else if k == 7744 then [.U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R] else []
    else
      if k < 7776 then
        if k < 7749 then
          if k == 7746 then [.U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R, .R] else []
        else
          if k == 7749 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R]
          else if k == 7751 then [.U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R] else []
      else
        if k < 7777 then
          if k == 7776 then [.U, .U, .U, .R, .D, .D, .R, .L, .U, .L, .L, .U, .R] else []
        else
          if k < 7780 then
            if k == 7777 then [.U, .U, .D, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
          else
            if k == 7780 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .L, .L, .D, .R, .R]
            else if k == 7781 then [.U, .U, .U, .R, .U, .D, .R, .L, .D, .L, .L, .D, .R, .R, .R] else []
def lookupEnd2_s12 (k : Nat) : List CMove :=
  if k < 7684 then
    if k < 7201 then
      if k < 3617 then
        if k == 3585 then [.R, .D, .R, .U, .R, .L, .U]
        else if k == 3616 then [.R, .D, .R, .U, .U, .D, .R] else []
      else
        if k < 7169 then
          if k == 3617 then [.R, .D, .R, .U, .U, .D, .R, .R] else []
        else
          if k < 7171 then
            if k == 7169 then [.R, .U, .R, .U, .D, .R, .D, .R, .L, .D, .R] else []
          else
            if k == 7171 then [.R, .U, .R, .D, .D, .R, .U, .R, .L, .U, .R, .R]
            else if k == 7200 then [.R, .U, .R, .U, .D, .R, .D, .D, .L, .U, .R] else []
    else
      if k < 7264 then
        if k < 7234 then
          if k == 7201 then [.R, .U, .R, .U, .D, .R, .D, .D, .L, .U, .R, .R] else []
        else
          if k == 7234 then [.R, .U, .R, .D, .D, .R, .U, .U, .R, .L, .D, .R]
          else if k == 7235 then [.R, .U, .R, .D, .D, .R, .U, .U, .R, .L, .D, .R, .R] else []
      else
        if k < 7266 then
          if k == 7264 then [.R, .U, .R, .U, .D, .R, .U, .D, .D, .L, .D, .R] else []
        else
          if k < 7681 then
            if k == 7266 then [.R, .U, .R, .U, .D, .D, .R, .U, .R, .L, .D, .D, .R] else []
          else
            if k == 7681 then [.R, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .R]
            else if k == 7683 then [.R, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R] else []
  else
    if k < 7746 then
      if k < 7712 then
        if k == 7684 then [.R, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .D, .R]
        else if k == 7686 then [.R, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R] else []
      else
        if k < 7713 then
          if k == 7712 then [.R, .U, .R, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R] else []
        else
          if k < 7716 then
            if k == 7713 then [.R, .U, .R, .U, .R, .L, .D, .R, .D, .D, .L, .U, .R, .R] else []
          else
            if k == 7716 then [.R, .U, .R, .U, .R, .R, .L, .D, .L, .D, .D, .R, .U, .R]
            else if k == 7717 then [.R, .U, .R, .U, .R, .R, .L, .D, .L, .D, .D, .R, .U, .R, .R] else []
    else
      if k < 7751 then
        if k < 7747 then
          if k == 7746 then [.R, .U, .R, .R, .U, .R, .L, .D, .L, .D, .D, .R, .U, .R] else []
        else
          if k == 7747 then [.R, .U, .R, .D, .D, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R]
          else if k == 7750 then [.R, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .D, .L, .U, .R] else []
      else
        if k < 7778 then
          if k == 7751 then [.R, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .D, .L, .U, .R, .R]
          else if k == 7776 then [.R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .D, .L, .D, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.R, .U, .R, .U, .D, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R] else []
          else
            if k == 7781 then [.R, .U, .R, .U, .R, .U, .D, .R, .L, .D, .L, .D, .R, .L, .D, .R]
            else if k == 7783 then [.R, .U, .R, .U, .U, .D, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R] else []
def lookupEnd2_s13 (k : Nat) : List CMove :=
  if k < 7681 then
    if k < 7169 then
      if k < 4097 then
        if k < 3616 then
          if k == 3585 then [.U, .L, .U, .R, .R, .L, .U] else []
        else
          if k == 3616 then [.U, .L, .U, .R, .U, .D, .R]
          else if k == 3617 then [.U, .L, .U, .R, .R, .L, .U, .U] else []
      else
        if k < 4099 then
          if k == 4097 then [.U, .L, .U, .R, .R, .L, .U, .R, .R] else []
        else
          if k < 4128 then
            if k == 4099 then [.U, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
          else
            if k == 4128 then [.U, .L, .U, .R, .U, .R, .L, .D, .R]
            else if k == 4129 then [.U, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
    else
      if k < 7201 then
        if k < 7171 then
          if k == 7169 then [.U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U] else []
        else
          if k == 7171 then [.U, .R, .U, .R, .L, .U, .R, .L, .L, .D, .L, .U]
          else if k == 7200 then [.U, .R, .U, .R, .L, .U, .L, .U, .D, .L, .U] else []
      else
        if k < 7235 then
          if k == 7201 then [.U, .R, .U, .R, .L, .U, .L, .L, .D, .R, .U, .U]
          else if k == 7234 then [.U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U] else []
        else
          if k < 7264 then
            if k == 7235 then [.U, .R, .U, .R, .L, .L, .U, .R, .U, .D, .L, .L, .U] else []
          else
            if k == 7264 then [.U, .R, .U, .L, .L, .U, .R, .U, .D, .R, .U, .U]
            else if k == 7266 then [.U, .R, .U, .L, .L, .U, .R, .R, .U, .D, .L, .U, .U] else []
  else
    if k < 7717 then
      if k < 7686 then
        if k < 7683 then
          if k == 7681 then [.U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
        else
          if k == 7683 then [.U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R]
          else if k == 7684 then [.U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R] else []
      else
        if k < 7712 then
          if k == 7686 then [.U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
        else
          if k < 7713 then
            if k == 7712 then [.U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
          else
            if k == 7713 then [.U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R]
            else if k == 7716 then [.U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
    else
      if k < 7751 then
        if k < 7746 then
          if k == 7717 then [.U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
        else
          if k < 7747 then
            if k == 7746 then [.U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
          else
            if k == 7747 then [.U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R]
            else if k == 7750 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
      else
        if k < 7778 then
          if k == 7751 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R]
          else if k == 7776 then [.U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
        else
          if k < 7781 then
            if k == 7778 then [.U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R] else []
          else
            if k == 7781 then [.U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R]
            else if k == 7783 then [.U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
def lookupEnd2_s14 (k : Nat) : List CMove :=
  if k < 11873 then
    if k < 11789 then
      if k < 8260 then
        if k < 8226 then
          if k < 8199 then
            if k < 8194 then
              if k == 8192 then [.R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .R] else []
            else
              if k == 8194 then [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R]
              else if k == 8197 then [.R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R] else []
          else
            if k < 8202 then
              if k == 8199 then [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R]
              else if k == 8200 then [.R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .R, .R] else []
            else
              if k < 8205 then
                if k == 8202 then [.R, .R, .D, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k == 8205 then [.R, .D, .R, .R, .L, .U, .L, .U, .R, .R, .L, .U, .R, .R, .R]
                else if k == 8207 then [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
        else
          if k < 8232 then
            if k < 8227 then
              if k == 8226 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R] else []
            else
              if k < 8230 then
                if k == 8227 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 8230 then [.R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 8231 then [.R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8236 then
              if k == 8232 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R]
              else if k == 8233 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
            else
              if k < 8237 then
                if k == 8236 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R] else []
              else
                if k < 8256 then
                  if k == 8237 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
                else
                  if k == 8256 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .R]
                  else if k == 8257 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .R, .D, .R, .R, .R] else []
      else
        if k < 8294 then
          if k < 8270 then
            if k < 8261 then
              if k == 8260 then [.R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R] else []
            else
              if k < 8266 then
                if k == 8261 then [.R, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
              else
                if k == 8266 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 8267 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
          else
            if k < 8289 then
              if k == 8270 then [.R, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R]
              else if k == 8271 then [.R, .D, .R, .R, .L, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 8291 then
                if k == 8289 then [.R, .U, .R, .U, .R, .L, .D, .L, .D, .D, .R, .R, .L, .U, .R] else []
              else
                if k == 8291 then [.R, .U, .D, .D, .R, .R, .L, .U, .R, .L, .U, .R, .L, .U, .R, .R]
                else if k == 8292 then [.R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R] else []
        else
          if k < 11776 then
            if k < 8299 then
              if k == 8294 then [.R, .U, .U, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R]
              else if k == 8297 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R] else []
            else
              if k < 8300 then
                if k == 8299 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
              else
                if k == 8300 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U]
                else if k == 8302 then [.R, .U, .U, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R] else []
          else
            if k < 11781 then
              if k == 11776 then [.R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R]
              else if k == 11778 then [.R, .D, .R, .R, .U, .R, .L, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R] else []
            else
              if k < 11783 then
                if k == 11781 then [.R, .D, .R, .R, .L, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R] else []
              else
                if k < 11784 then
                  if k == 11783 then [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
                else
                  if k == 11784 then [.R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .U, .R, .L, .D, .R, .R]
                  else if k == 11786 then [.R, .D, .R, .R, .U, .R, .L, .U, .L, .L, .U, .R, .U, .R, .L, .D, .R, .R] else []
    else
      if k < 11832 then
        if k < 11811 then
          if k < 11798 then
            if k < 11791 then
              if k == 11789 then [.R, .D, .R, .R, .L, .U, .R, .U, .R, .L, .L, .U, .R, .U, .L, .L, .D, .R, .R] else []
            else
              if k < 11793 then
                if k == 11791 then [.R, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 11793 then [.R, .D, .R, .R, .L, .U, .R, .U, .R, .L, .U, .L, .U, .R, .L, .L, .D, .R]
                else if k == 11796 then [.R, .D, .R, .L, .U, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
          else
            if k < 11804 then
              if k == 11798 then [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R]
              else if k == 11801 then [.R, .D, .R, .R, .L, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .L, .L, .U] else []
            else
              if k < 11806 then
                if k == 11804 then [.R, .D, .R, .L, .U, .R, .U, .R, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R] else []
              else
                if k == 11806 then [.R, .D, .R, .R, .U, .R, .L, .U, .R, .L, .L, .U, .U, .R, .L, .L, .D, .R, .R, .R]
                else if k == 11810 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .R, .L, .U, .R, .R] else []
        else
          if k < 11817 then
            if k < 11814 then
              if k == 11811 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 11815 then
                if k == 11814 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R] else []
              else
                if k == 11815 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R]
                else if k == 11816 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
          else
            if k < 11821 then
              if k == 11817 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .L, .D, .R, .D, .R, .R, .R]
              else if k == 11820 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .L, .D, .R, .R, .R] else []
            else
              if k < 11826 then
                if k == 11821 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R, .R] else []
              else
                if k < 11830 then
                  if k == 11826 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R] else []
                else
                  if k == 11830 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U]
                  else if k == 11831 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
      else
        if k < 11851 then
          if k < 11840 then
            if k < 11833 then
              if k == 11832 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .D, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
            else
              if k < 11836 then
                if k == 11833 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
              else
                if k == 11836 then [.R, .D, .R, .L, .U, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R]
                else if k == 11837 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
          else
            if k < 11844 then
              if k == 11840 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .L, .D, .R, .R]
              else if k == 11841 then [.R, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R] else []
            else
              if k < 11845 then
                if k == 11844 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .R, .L, .U, .R, .L, .U, .R, .R] else []
              else
                if k == 11845 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .L, .U, .R, .L, .D, .L, .D, .R, .R, .R]
                else if k == 11850 then [.R, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R] else []
        else
          if k < 11860 then
            if k < 11855 then
              if k == 11851 then [.R, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 11854 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R] else []
            else
              if k < 11856 then
                if k == 11855 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 11856 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 11857 then [.R, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .L, .L, .U, .R, .R, .R] else []
          else
            if k < 11866 then
              if k == 11860 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 11861 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .L, .U, .R, .L, .L, .D, .R, .D, .R, .R, .R] else []
            else
              if k < 11867 then
                if k == 11866 then [.R, .U, .D, .R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .L, .L, .U, .R, .R, .R] else []
              else
                if k < 11870 then
                  if k == 11867 then [.R, .U, .D, .R, .D, .R, .R, .L, .U, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .R] else []
                else
                  if k == 11870 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R]
                  else if k == 11871 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
  else
    if k < 11951 then
      if k < 11910 then
        if k < 11888 then
          if k < 11878 then
            if k < 11875 then
              if k == 11873 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .L, .D, .R, .L, .L, .U] else []
            else
              if k == 11875 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .L, .D, .R, .L, .L, .U, .R]
              else if k == 11876 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
          else
            if k < 11883 then
              if k == 11878 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .U, .D, .L, .U]
              else if k == 11881 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .L, .D, .D, .R, .R, .L, .U, .R] else []
            else
              if k < 11884 then
                if k == 11883 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .L, .D, .D, .R, .R, .L, .U, .R, .R] else []
              else
                if k == 11884 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .R, .L, .U, .U, .L, .L, .D, .R, .R, .R]
                else if k == 11886 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U] else []
        else
          if k < 11896 then
            if k < 11890 then
              if k == 11888 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .D, .L, .L, .U, .R, .R] else []
            else
              if k < 11893 then
                if k == 11890 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R] else []
              else
                if k == 11893 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R]
                else if k == 11895 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
          else
            if k < 11901 then
              if k == 11896 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .D, .L, .L, .U, .R, .R, .R]
              else if k == 11898 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .R, .L, .D, .D, .L, .U, .R, .R, .R] else []
            else
              if k < 11903 then
                if k == 11901 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R] else []
              else
                if k < 11906 then
                  if k == 11903 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R] else []
                else
                  if k == 11906 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .R, .L, .D, .R, .R]
                  else if k == 11907 then [.R, .R, .L, .D, .R, .R, .L, .U, .U, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R] else []
      else
        if k < 11928 then
          if k < 11916 then
            if k < 11911 then
              if k == 11910 then [.R, .U, .U, .R, .R, .U, .R, .L, .D, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R] else []
            else
              if k < 11912 then
                if k == 11911 then [.R, .U, .U, .R, .R, .U, .R, .L, .D, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 11912 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 11913 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
          else
            if k < 11922 then
              if k == 11916 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 11917 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .U, .L, .L, .D, .R, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 11926 then
                if k == 11922 then [.R, .U, .D, .R, .D, .R, .L, .U, .R, .U, .R, .L, .U, .R, .L, .U, .R, .R, .R] else []
              else
                if k == 11926 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R]
                else if k == 11927 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
        else
          if k < 11938 then
            if k < 11932 then
              if k == 11928 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .R]
              else if k == 11929 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R] else []
            else
              if k < 11933 then
                if k == 11932 then [.R, .D, .R, .L, .U, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .R, .R] else []
              else
                if k == 11933 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .U, .R, .L, .L, .D, .R, .L, .L, .D, .R, .R, .R]
                else if k == 11936 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R] else []
          else
            if k < 11943 then
              if k == 11938 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R]
              else if k == 11941 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R] else []
            else
              if k < 11944 then
                if k == 11943 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R] else []
              else
                if k < 11946 then
                  if k == 11944 then [.R, .D, .R, .L, .U, .R, .U, .U, .R, .U, .R, .L, .D, .D, .L, .L, .U, .R, .R] else []
                else
                  if k == 11946 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .D, .R, .U, .U, .R, .L, .D, .R, .R, .R]
                  else if k == 11949 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R] else []
    else
      if k < 11991 then
        if k < 11971 then
          if k < 11961 then
            if k < 11953 then
              if k == 11951 then [.R, .U, .U, .U, .R, .R, .D, .R, .L, .L, .D, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 11956 then
                if k == 11953 then [.R, .U, .D, .D, .R, .R, .L, .U, .R, .U, .R, .L, .U, .U, .R, .L, .L, .D, .R, .R] else []
              else
                if k == 11956 then [.R, .D, .R, .L, .U, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R]
                else if k == 11958 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .U, .U] else []
          else
            if k < 11964 then
              if k == 11961 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R]
              else if k == 11963 then [.R, .U, .U, .U, .R, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 11966 then
                if k == 11964 then [.R, .D, .R, .L, .U, .R, .U, .R, .U, .U, .R, .L, .L, .D, .R, .D, .L, .L, .U, .R, .R] else []
              else
                if k == 11966 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U]
                else if k == 11969 then [.R, .D, .R, .R, .L, .U, .U, .D, .R, .U, .R, .L, .U, .U, .L, .L, .D, .R, .R] else []
        else
          if k < 11979 then
            if k < 11972 then
              if k == 11971 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 11974 then
                if k == 11972 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R] else []
              else
                if k == 11974 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .D, .R, .L, .L, .D, .R, .D, .R, .L, .U, .R]
                else if k == 11977 then [.R, .D, .R, .R, .L, .U, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .L, .L, .D, .R] else []
          else
            if k < 11982 then
              if k == 11979 then [.R, .U, .U, .R, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .D, .R, .R, .L, .U, .R, .R]
              else if k == 11980 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .R, .L, .U, .U, .R, .L, .D, .R, .R, .R] else []
            else
              if k < 11984 then
                if k == 11982 then [.R, .U, .U, .R, .U, .R, .L, .D, .R, .L, .D, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
              else
                if k < 11986 then
                  if k == 11984 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R] else []
                else
                  if k == 11986 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .L, .D, .R, .D, .R, .L, .U, .R]
                  else if k == 11989 then [.R, .D, .R, .R, .L, .U, .R, .U, .U, .U, .R, .L, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
      else
        if k < 12011 then
          if k < 11999 then
            if k < 11992 then
              if k == 11991 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .L, .D, .R, .R, .L, .D, .D, .R, .L, .L, .U, .R, .R] else []
            else
              if k < 11994 then
                if k == 11992 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .R, .L, .D, .D, .R, .L, .U, .R, .R, .R] else []
              else
                if k == 11994 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .L, .D, .R, .L, .U, .R]
                else if k == 11997 then [.R, .D, .R, .R, .L, .U, .U, .R, .U, .U, .R, .L, .L, .D, .R, .R, .L, .D, .L, .L, .D, .R] else []
          else
            if k < 12001 then
              if k == 11999 then [.R, .U, .U, .R, .U, .R, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .D, .R, .R, .L, .U, .R, .R]
              else if k == 12000 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .D, .D, .R, .L, .U, .L, .L, .U, .R] else []
            else
              if k < 12004 then
                if k == 12001 then [.R, .U, .U, .U, .R, .U, .D, .R, .D, .R, .L, .D, .R, .L, .D, .L, .D, .R, .R, .R] else []
              else
                if k < 12005 then
                  if k == 12004 then [.R, .D, .R, .L, .U, .R, .U, .U, .D, .R, .U, .U, .R, .L, .D, .L, .L, .D, .R, .R] else []
                else
                  if k == 12005 then [.R, .U, .U, .U, .R, .U, .D, .R, .D, .R, .L, .D, .R, .L, .L, .D, .R, .D, .R, .R, .R]
                  else if k == 12010 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .U, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R] else []
        else
          if k < 12020 then
            if k < 12015 then
              if k == 12011 then [.R, .U, .U, .U, .R, .R, .U, .D, .D, .R, .L, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R]
              else if k == 12014 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .L, .U, .D, .R, .U, .U] else []
            else
              if k < 12016 then
                if k == 12015 then [.R, .U, .U, .U, .R, .U, .D, .R, .D, .R, .L, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
              else
                if k == 12016 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .L, .L, .D, .R, .R]
                else if k == 12017 then [.R, .U, .U, .U, .R, .D, .R, .U, .R, .L, .D, .L, .D, .R, .L, .D, .R, .D, .R, .R, .R] else []
          else
            if k < 12026 then
              if k == 12020 then [.R, .D, .R, .L, .U, .R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .L, .L, .D, .R, .R, .R]
              else if k == 12021 then [.R, .U, .U, .U, .R, .D, .R, .U, .R, .L, .D, .L, .D, .R, .R, .L, .D, .L, .D, .R, .R, .R] else []
            else
              if k < 12027 then
                if k == 12026 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .U, .U, .R, .U, .D, .R, .L, .D, .R, .L, .L, .D, .R] else []
              else
                if k < 12030 then
                  if k == 12027 then [.R, .U, .U, .U, .R, .U, .D, .R, .L, .D, .R, .R, .L, .D, .R, .L, .D, .R, .L, .D, .R, .R, .R] else []
                else
                  if k == 12030 then [.R, .D, .R, .L, .U, .R, .L, .U, .R, .R, .L, .U, .R, .R, .L, .U, .R, .L, .U, .D, .L, .U, .U]
                  else if k == 12031 then [.R, .U, .U, .U, .R, .D, .R, .U, .R, .L, .D, .R, .L, .D, .R, .L, .L, .D, .R, .L, .D, .R, .R, .R] else []

def lookupEq3 (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupEq3Raw ((sid * 4 + maskOfBits (pL.take 2)) * 4 + maskOfBits (pR.take 2))

def lookupSh1_3 (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupSh1_3Raw ((sid * 4 + maskOfBits (pL.take 2)) * 8 + maskOfBits (pR.take 3))

def lookupSh2_3 (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupSh2_3Raw ((sid * 4 + maskOfBits (pL.take 2)) * 8 + maskOfBits (pR.take 3))

def lookupEnd3 (sid : Nat) (pL pR : List Nat) : List CMove :=
  let subKey := (((pL.length * 6 + pR.length) * 16 + maskOfBits pL) * 32 + maskOfBits pR)
  match sid with
  | 0 => lookupEnd3_s0 subKey
  | 1 => lookupEnd3_s1 subKey
  | 2 => lookupEnd3_s2 subKey
  | 3 => lookupEnd3_s3 subKey
  | 4 => lookupEnd3_s4 subKey
  | 5 => lookupEnd3_s5 subKey
  | 6 => lookupEnd3_s6 subKey
  | 7 => lookupEnd3_s7 subKey
  | 8 => lookupEnd3_s8 subKey
  | 9 => lookupEnd3_s9 subKey
  | 10 => lookupEnd3_s10 subKey
  | 11 => lookupEnd3_s11 subKey
  | 12 => lookupEnd3_s12 subKey
  | 13 => lookupEnd3_s13 subKey
  | _ => lookupEnd3_s14 subKey

def lookupEq2 (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupEq2Raw ((sid * 4 + maskOfBits (pL.take 2)) * 4 + maskOfBits (pR.take 2))

def lookupSh1_2Fast (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupSh1_2FastRaw ((sid * 4 + maskOfBits (pL.take 2)) * 8 + maskOfBits (pR.take 3))

def lookupSh1_2Extra (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  lookupSh1_2ExtraRaw ((sid * 8 + maskOfBits (pL.take 3)) * 16 + maskOfBits (pR.take 4))

def lookupSh2_2 (sid : Nat) (pL pR : List Nat) : Nat × Nat × Nat × List CMove :=
  let mL := maskOfBits (pL.take 4)
  let mR := maskOfBits (pR.take 5)
  match sid with
  | 1 => lookupSh2_2_s1 (mL * 32 + mR)
  | 0 => lookupSh2_2_s0 (mL * 32 + mR)
  | 14 => lookupSh2_2_s14 (mL * 32 + mR)
  | _ => (0, 0, 0, [])

def lookupEnd2 (sid : Nat) (pL pR : List Nat) : List CMove :=
  let subKey := (((pL.length * 6 + pR.length) * 16 + maskOfBits pL) * 32 + maskOfBits pR)
  match sid with
  | 0 => lookupEnd2_s0 subKey
  | 1 => lookupEnd2_s1 subKey
  | 2 => lookupEnd2_s2 subKey
  | 3 => lookupEnd2_s3 subKey
  | 4 => lookupEnd2_s4 subKey
  | 5 => lookupEnd2_s5 subKey
  | 6 => lookupEnd2_s6 subKey
  | 7 => lookupEnd2_s7 subKey
  | 8 => lookupEnd2_s8 subKey
  | 9 => lookupEnd2_s9 subKey
  | 10 => lookupEnd2_s10 subKey
  | 11 => lookupEnd2_s11 subKey
  | 12 => lookupEnd2_s12 subKey
  | 13 => lookupEnd2_s13 subKey
  | _ => lookupEnd2_s14 subKey

/-! ## Total Inductive Layer Verifiers (Proved by Kernel `decide`) -/

def checkEq3Sid (sid : Nat) : Bool :=
  (List.range 4).all fun mL =>
    let pL := bitsOfMask 2 mL
    (List.range 4).all fun mR =>
      let pR := bitsOfMask 2 mR
      let tr := lookupEq3 sid pL pR
      let (du, dv, nsid, _) := tr
      (du == dv) && (du == 1 || du == 2) && isS0Id nsid && checkTrans 3 sid pL pR tr

def checkSh1_3Sid (sid : Nat) : Bool :=
  (List.range 4).all fun mL =>
    let pL := bitsOfMask 2 mL
    (List.range 8).all fun mR =>
      let pR := bitsOfMask 3 mR
      let tr := lookupSh1_3 sid pL pR
      let (du, dv, nsid, _) := tr
      (dv == du + 1) && (du ≤ 2) && isS0Id nsid && checkTrans 3 sid pL pR tr

def checkSh2_3Sid (sid : Nat) : Bool :=
  (List.range 4).all fun mL =>
    let pL := bitsOfMask 2 mL
    (List.range 8).all fun mR =>
      let pR := bitsOfMask 3 mR
      let tr := lookupSh2_3 sid pL pR
      let (du, dv, nsid, _) := tr
      (du ≤ 1) &&
      (((dv == du + 1) && isS0OrEntId nsid) || ((dv == du + 2) && isS0Id nsid)) &&
      checkTrans 3 sid pL pR tr

def checkEndShape (qm sid rL rR : Nat) (skipFn : List Nat → List Nat → Bool) : Bool :=
  let st := stateOfId sid
  (List.range (1 <<< rL)).all fun mL =>
    let pL := bitsOfMask rL mL
    (List.range (1 <<< rR)).all fun mR =>
      let pR := bitsOfMask rR mR
      let qL0 := st.cL :: pL.map (repVal qm)
      let qR0 := st.cR :: pR.map (repVal qm)
      if !parOkSeq qL0 qR0 (st.cu + 1) (st.cv + 1) then true
      else if skipFn pL pR then true
      else
        let path := if qm == 3 then lookupEnd3 sid pL pR else lookupEnd2 sid pL pR
        checkEnd qm sid pL pR path

def checkEq2Sid (sid : Nat) : Bool :=
  (List.range 4).all fun mL =>
    let pL := bitsOfMask 2 mL
    (List.range 4).all fun mR =>
      let pR := bitsOfMask 2 mR
      let tr := lookupEq2 sid pL pR
      let (du, dv, nsid, _) := tr
      (du == dv) && (du == 1 || du == 2) && isS0Id nsid && checkTrans 2 sid pL pR tr

def checkSh1_2FastSid (sid : Nat) : Bool :=
  (List.range 4).all fun mL =>
    let pL := bitsOfMask 2 mL
    (List.range 8).all fun mR =>
      let pR := bitsOfMask 3 mR
      let tr := lookupSh1_2Fast sid pL pR
      let (du, dv, nsid, _) := tr
      (dv == du + 1) && (du ≤ 2) && isS0Id nsid && checkTrans 2 sid pL pR tr

def checkSh1_2ExtraSid (sid : Nat) : Bool :=
  (List.range 8).all fun mL =>
    let pL := bitsOfMask 3 mL
    (List.range 16).all fun mR =>
      let pR := bitsOfMask 4 mR
      let tr := lookupSh1_2Extra sid pL pR
      let (du, dv, nsid, _) := tr
      let okTarget :=
        if dv == du + 1 then (du ≤ 3) && isS0Id nsid
        else if dv == du then
          (isQ2FastId nsid && (du == 1 || du == 2)) ||
          (isQ2ExtraId nsid && (du == 2) &&
            (pL.getD 0 1 == 0) && (pR.getD 0 1 == 0) && (pR.getD 1 1 == 0))
        else false
      okTarget && checkTrans 2 sid pL pR tr

def checkSh2_2Sid (sid : Nat) : Bool :=
  let st := stateOfId sid
  (List.range 16).all fun mL =>
    let pL := bitsOfMask 4 mL
    (List.range 32).all fun mR =>
      let pR := bitsOfMask 5 mR
      let tr := lookupSh2_2 sid pL pR
      let (du, dv, nsid, _) := tr
      let okTarget :=
        if dv == du + 2 then (du ≤ 3) && isS0Id nsid
        else if dv == du + 1 then
          (isQ2FastId nsid && (du ≤ 2)) ||
          (isQ2Du3TargetId nsid && (du == 3)) ||
          (isQ2ExtraId nsid && (du == 1) && (pL.getD 1 1 == 0) &&
            ((st.cu == -1 && st.cv == 0 && pR.take 3 == [0, 0, 0]) ||
             (st.cu == -2 && st.cv == 0 && pR.take 3 == [1, 0, 0]) ||
             (st.cu == -1 && st.cv == 1 && pR.take 3 == [1, 1, 0])))
        else false
      okTarget && checkTrans 2 sid pL pR tr

theorem symStateId_valid :
    (List.range 14).all (fun s =>
      (symStateId s < 14) && (stateOfId (symStateId s) == (stateOfId s).sym)) = true := by decide

theorem stateOfId_carries_valid :
    (List.range 15).all (fun s =>
      let st := stateOfId s
      (st.cL ≤ 1) && (st.cR ≤ 1)) = true := by decide

theorem q3_eq_valid : (List.range 14).all checkEq3Sid = true := by decide
theorem q3_sh1_valid_a : (List.range 8).all checkSh1_3Sid = true := by decide
theorem q3_sh1_valid_b : ((List.range 7).map (· + 8)).all checkSh1_3Sid = true := by decide
theorem q3_sh2_valid : q3Sh2EntryIds.all checkSh2_3Sid = true := by decide
theorem q3_end11_valid : (List.range 14).all (fun s => checkEndShape 3 s 1 1 (fun _ _ => false)) = true := by decide
theorem q3_end22_valid : (List.range 14).all (fun s => checkEndShape 3 s 2 2 (fun _ _ => false)) = true := by decide
theorem q3_end23_valid_a : (List.range 8).all (fun s => checkEndShape 3 s 2 3 (fun _ _ => false)) = true := by decide
theorem q3_end23_valid_b : ((List.range 7).map (· + 8)).all (fun s => checkEndShape 3 s 2 3 (fun _ _ => false)) = true := by decide
theorem q3_end24_valid : q3Sh2EntryIds.all (fun s => checkEndShape 3 s 2 4 (fun _ _ => false)) = true := by decide

theorem q2_eq_valid : (List.range 14).all checkEq2Sid = true := by decide
theorem q2_sh1_fast_valid : [0, 1, 3, 8, 9, 11, 12, 13].all checkSh1_2FastSid = true := by decide
theorem q2_sh1_extra_valid : [2, 10].all checkSh1_2ExtraSid = true := by decide
theorem q2_sh2_s0_valid : checkSh2_2Sid 1 = true := by decide
theorem q2_sh2_s1_valid : checkSh2_2Sid 0 = true := by decide
theorem q2_sh2_s2_valid : checkSh2_2Sid 14 = true := by decide
theorem q2_end11_valid : (List.range 14).all (fun s => checkEndShape 2 s 1 1 (fun _ _ => false)) = true := by decide
theorem q2_end22_valid : (List.range 14).all (fun s => checkEndShape 2 s 2 2 (fun _ _ => false)) = true := by decide
theorem q2_end12_du3_valid : [0, 8, 13].all (fun s => checkEndShape 2 s 1 2 (fun _ _ => false)) = true := by decide
theorem q2_end23_fast_valid : [0, 1, 3, 8, 9, 11, 12, 13].all (fun s => checkEndShape 2 s 2 3 (fun _ _ => false)) = true := by decide
theorem q2_end34_extra_valid : [2, 10].all (fun s => checkEndShape 2 s 3 4 (fun _ _ => false)) = true := by decide
theorem q2_end45_e0_valid : checkEndShape 2 2 4 5 isExtraDegen = true := by decide
theorem q2_end45_e1_valid : checkEndShape 2 10 4 5 isExtraDegen = true := by decide
theorem q2_end24_valid : q2Sh2EntryIds.all (fun s => checkEndShape 2 s 2 4 (fun _ _ => false)) = true := by decide
theorem q2_end35_s0_valid : checkEndShape 2 1 3 5 (isQ2DegenEntry 1) = true := by decide
theorem q2_end35_s1_valid : checkEndShape 2 0 3 5 (isQ2DegenEntry 0) = true := by decide
theorem q2_end35_s2_valid : checkEndShape 2 14 3 5 (isQ2DegenEntry 14) = true := by decide

end TwoCursor
end GracefulDiam6
