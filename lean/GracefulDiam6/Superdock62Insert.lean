import GracefulDiam6.Superdock62Grid

/-! A one-pair identity certifies arbitrary repetitions of a row insertion.
    Integer-indexed charges accommodate the temporary rank -1 at a corner.
    The application to walks must still establish its two charge identities. -/
namespace GracefulDiam6.SD62.Insert

abbrev Charges := Int → Int

/-- Moving a portion of the walk by (g,g) raises every charged rank by 2g. -/
def slide : Nat → Charges → Charges
  | 0, f => f
  | g+1, f => fun r => slide g f (r-2)

/-- Charges of g consecutive translated copies of a fixed two-step word. -/
def copies : Nat → Charges → Charges
  | 0, _ => fun _ => 0
  | g+1, f => fun r => f r + copies g f (r-2)

/-- The unchanged prefix, translated suffix and the inserted staircase. -/
def splice (pfx sfx block : Charges) (g : Nat) : Charges :=
  fun r => pfx r + slide g sfx r + copies g block r

/-- Equality before insertion and after one pair implies equality for any
    number of pairs.  Both sides may describe single crossings or excursions. -/
theorem expand {pfx sfx block low high pair : Charges}
    (base : ∀ r, pfx r + sfx r = low r + high r)
    (one : ∀ r, pfx r + sfx (r-2) + block r =
      low r + high (r-2) + pair r) (g : Nat) :
    splice pfx sfx block g = splice low high pair g := by
  funext r
  induction g generalizing r with
  | zero => simpa [splice, slide, copies] using base r
  | succ g ih =>
    have h := ih (r-2)
    have b := base (r-2)
    have o := one r
    simp only [splice, slide, copies] at h ⊢
    omega

theorem slide_add (g h : Nat) (f : Charges) :
    slide (g+h) f = slide g (slide h f) := by
  funext r
  induction g generalizing r with
  | zero => simp [slide]
  | succ g ih =>
    rw [show g+1+h = g+h+1 by omega]
    simp only [slide]
    exact ih (r-2)

theorem copies_add (g h : Nat) (f : Charges) (r : Int) :
    copies (g+h) f r = copies g f r + slide g (copies h f) r := by
  induction g generalizing r with
  | zero => simp [copies, slide]
  | succ g ih =>
    rw [show g+1+h = g+h+1 by omega]
    simp only [copies, slide]
    rw [ih]
    omega

theorem slide_value (g : Nat) (f : Charges) (r : Int) :
    slide g f r = f (r-2*(g : Int)) := by
  induction g generalizing r with
  | zero => simp [slide]
  | succ g ih =>
    simp only [slide, ih]
    congr 1
    omega

/-- A pair of adjacent ranks, each with the same charge. -/
def pairAt (cut charge : Int) : Charges :=
  fun r => if cut ≤ r ∧ r < cut+2 then charge else 0

theorem copies_pair (g : Nat) (cut charge r : Int) :
    copies g (pairAt cut charge) r =
      if cut ≤ r ∧ r < cut+2*(g : Int) then charge else 0 := by
  induction g generalizing r with
  | zero => simp only [copies]; split <;> omega
  | succ g ih =>
    simp only [copies, ih, pairAt]
    split <;> split <;> split <;> omega

def below (cut : Int) (f : Charges) : Charges :=
  fun r => if r < cut then f r else 0

def above (cut : Int) (f : Charges) : Charges :=
  fun r => if cut ≤ r then f r else 0

/-- Insert 2g equal quotas at cut and translate every later old rank by 2g. -/
def inflate (f : Charges) (cut charge : Int) (g : Nat) : Charges :=
  fun r => if r < cut then f r else
    if r < cut+2*(g : Int) then charge else f (r-2*(g : Int))

theorem inflated_splice (f : Charges) (cut charge : Int) (g : Nat) :
    splice (below cut f) (above cut f) (pairAt cut charge) g =
      inflate f cut charge g := by
  funext r
  simp only [splice, slide_value, copies_pair, below, above, inflate]
  by_cases lo : r < cut
  · have shifted : ¬cut ≤ r-2*(g : Int) := by omega
    have middle : ¬(cut ≤ r ∧ r < cut+2*(g : Int)) := by omega
    simp [lo, shifted, middle]
  · by_cases hi : r < cut+2*(g : Int)
    · have shifted : ¬cut ≤ r-2*(g : Int) := by omega
      have middle : cut ≤ r ∧ r < cut+2*(g : Int) := by omega
      simp [lo, hi, shifted, middle]
    · have shifted : cut ≤ r-2*(g : Int) := by omega
      simp [lo, hi, shifted]

/-- Constant-many new ordinary rows can therefore represent an unbounded
    family once the paired insertion has a checked base and one-pair identity. -/
theorem expand_at (pfx sfx block low high pair : Charges) (g : Nat)
    (base : ∀ r, splice pfx sfx block 0 r = splice low high pair 0 r)
    (one : ∀ r, splice pfx sfx block 1 r = splice low high pair 1 r) :
    splice pfx sfx block g = splice low high pair g := by
  apply expand
  · intro r
    simpa [splice, slide, copies] using base r
  · intro r
    simpa [splice, slide, copies] using one r

/-- Checking the old charge function and a single inserted pair certifies
    the full rank inflation for every repetition count. -/
theorem insert_sound {pfx sfx block f : Charges} {cut charge : Int}
    (base : splice pfx sfx block 0 = f)
    (one : splice pfx sfx block 1 = inflate f cut charge 1) (g : Nat) :
    splice pfx sfx block g = inflate f cut charge g := by
  rw [← inflated_splice]
  apply expand_at
  · intro r
    have b := congrFun base r
    simp only [splice, slide, copies, below, above] at b ⊢
    split <;> split <;> omega
  · intro r
    rw [inflated_splice]
    exact congrFun one r

end GracefulDiam6.SD62.Insert
