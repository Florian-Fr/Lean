module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Labels for families of closed rectangles

Let `B` be a finite family of closed bounded rectangles such that a member that is contained in
another one is equal to it (`TopComb.Piercing.Rectangles.BoxFamily`). The two axes are indexed by
`Bool`; `true` stands for the vertical coordinate.

A rectangle `H` *crosses* `T` vertically if the vertical projection of `T` is strictly contained in
the vertical projection of `H` and the horizontal projection of `H` is strictly contained in that of
`T`. Integer labels are assigned to the rectangles in the order of decreasing height, by a binary
search over each point of the horizontal projection.

* `TopComb.Piercing.Rectangles.binarySearch`: the search. It is monotone in the counting function
  (`TopComb.Piercing.Rectangles.binarySearch_mono`) and satisfies one inequality at each end of
  every dyadic cell that contains its value (`TopComb.Piercing.Rectangles.binarySearch_cell`).
* `TopComb.Piercing.Rectangles.BoxFamily.exists_isLabeling`: the labels increase along vertical
  crossings, and for each dyadic cell the number of taller rectangles over a witness point with
  labels in that cell is less than twice the width of the cell.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
* P. Chalermsook and B. Walczak, *Coloring and maximum weight independent set of rectangles*,
  SODA 2021, 860–868.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

/-! ### The binary search -/

/-- A binary search in the cell `[a, a + 2 ^ k)`: go to the right half if the counting function `g`
is at least the midpoint `c` of the current cell at `c`, and to the left half otherwise. -/
def binarySearch (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => if a + 2 ^ k ≤ g (a + 2 ^ k) then binarySearch g k (a + 2 ^ k)
      else binarySearch g k a

theorem le_binarySearch (g : ℕ → ℕ) (k a : ℕ) : a ≤ binarySearch g k a := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    rw [binarySearch]
    split_ifs
    · exact (Nat.le_add_right _ _).trans (ih _)
    · exact ih _

theorem binarySearch_lt (g : ℕ → ℕ) (k a : ℕ) : binarySearch g k a < a + 2 ^ k := by
  induction k generalizing a with
  | zero => simp [binarySearch]
  | succ k ih =>
    rw [binarySearch, pow_succ]
    split_ifs
    · have := ih (a + 2 ^ k)
      omega
    · have := ih a
      omega

theorem binarySearch_mono {g g' : ℕ → ℕ} (h : ∀ c, g c ≤ g' c) (k a : ℕ) :
    binarySearch g k a ≤ binarySearch g' k a := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    rw [binarySearch, binarySearch]
    split_ifs with h1 h2 h2
    · exact ih _
    · exact absurd (h1.trans (h _)) h2
    · exact (binarySearch_lt g k a).le.trans (le_binarySearch g' k _)
    · exact ih _

/-- The inequalities at the two ends of the dyadic cell of width `2 ^ j` that contains the value of
the search. -/
theorem binarySearch_cell {g : ℕ → ℕ} {k a j : ℕ} (hj : j ≤ k) (hd : 2 ^ k ∣ a) (ha : a ≤ g a)
    (hb : g (a + 2 ^ k) < a + 2 ^ k) :
    binarySearch g k a / 2 ^ j * 2 ^ j ≤ g (binarySearch g k a / 2 ^ j * 2 ^ j) ∧
      g ((binarySearch g k a / 2 ^ j + 1) * 2 ^ j) < (binarySearch g k a / 2 ^ j + 1) * 2 ^ j := by
  have base {a : ℕ} (hd : 2 ^ j ∣ a) (ha : a ≤ g a) (hb : g (a + 2 ^ j) < a + 2 ^ j) :
      binarySearch g j a / 2 ^ j * 2 ^ j ≤ g (binarySearch g j a / 2 ^ j * 2 ^ j) ∧
        g ((binarySearch g j a / 2 ^ j + 1) * 2 ^ j) <
          (binarySearch g j a / 2 ^ j + 1) * 2 ^ j := by
    obtain ⟨q, rfl⟩ := hd
    have h1 : binarySearch g j (2 ^ j * q) / 2 ^ j = q := by
      have h2 := le_binarySearch g j (2 ^ j * q)
      have h3 := binarySearch_lt g j (2 ^ j * q)
      exact Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [h1, add_one_mul, mul_comm q]
    exact ⟨ha, hb⟩
  induction k generalizing a with
  | zero =>
    obtain rfl := Nat.le_zero.1 hj
    exact base hd ha hb
  | succ k ih =>
    rcases hj.eq_or_lt with rfl | hj
    · exact base hd ha hb
    have hd' : 2 ^ k ∣ a := (pow_dvd_pow 2 k.le_succ).trans hd
    rw [binarySearch]
    split_ifs with h
    · exact ih (Nat.le_of_lt_succ hj) (hd'.add dvd_rfl) h
        (by rwa [add_assoc, ← two_mul, ← pow_succ'])
    · exact ih (Nat.le_of_lt_succ hj) hd' ha (not_le.1 h)

/-! ### Families of closed rectangles -/

/-- A family of closed bounded rectangles, given by the ends `lo d i ≤ hi d i` of the projections to
the two axes, such that a member that is contained in another one is equal to it. The axis `true` is
the vertical one. -/
structure BoxFamily (ι : Type*) where
  /-- The lower ends of the projections. -/
  lo : Bool → ι → ℝ
  /-- The upper ends of the projections. -/
  hi : Bool → ι → ℝ
  lo_le_hi : ∀ d i, lo d i ≤ hi d i
  antichain : ∀ i j, (∀ d, lo d j ≤ lo d i ∧ hi d i ≤ hi d j) →
    ∀ d, lo d i = lo d j ∧ hi d i = hi d j

namespace BoxFamily

variable {ι : Type*} (B : BoxFamily ι)

/-- The coordinate `x` lies in the projection of the rectangle `i` to the axis `d`. -/
def InProj (d : Bool) (x : ℝ) (i : ι) : Prop :=
  B.lo d i ≤ x ∧ x ≤ B.hi d i

/-- The point `p` lies in the rectangle `i`. -/
def Mem (p : Bool → ℝ) (i : ι) : Prop :=
  ∀ d, B.InProj d (p d) i

/-- The projection of `T` to the axis `d` is strictly contained in the projection of `S`. -/
def SProj (d : Bool) (T S : ι) : Prop :=
  B.lo d S ≤ B.lo d T ∧ B.hi d T ≤ B.hi d S ∧ (B.lo d S < B.lo d T ∨ B.hi d T < B.hi d S)

/-- The projections of `S` and `T` to the axis `d` intersect. -/
def MeetProj (d : Bool) (S T : ι) : Prop :=
  B.lo d S ≤ B.hi d T ∧ B.lo d T ≤ B.hi d S

/-- `S` *crosses* `T` in the direction `d`. -/
def Crosses (d : Bool) (S T : ι) : Prop :=
  B.SProj d T S ∧ B.SProj (!d) S T

/-- The point with coordinate `x` on the axis `d` and `y` on the other axis. -/
def pt (d : Bool) (x y : ℝ) : Bool → ℝ := fun e => if e = d then x else y

variable {B}

theorem mem_pt {d : Bool} {x y : ℝ} {i : ι} :
    B.Mem (pt d x y) i ↔ B.InProj d x i ∧ B.InProj (!d) y i := by
  cases d <;> simp [Mem, pt, and_comm]

theorem SProj.trans {d : Bool} {R S T : ι} (h1 : B.SProj d R S) (h2 : B.SProj d S T) :
    B.SProj d R T :=
  ⟨h2.1.trans h1.1, h1.2.1.trans h2.2.1, h1.2.2.imp h2.1.trans_lt fun h => h.trans_le h2.2.1⟩

theorem SProj.irrefl {d : Bool} {R : ι} (h : B.SProj d R R) : False :=
  h.2.2.elim (lt_irrefl _) (lt_irrefl _)

theorem SProj.inProj {d : Bool} {S T : ι} (h : B.SProj d T S) {x : ℝ} (hx : B.InProj d x T) :
    B.InProj d x S :=
  ⟨h.1.trans hx.1, hx.2.trans h.2.1⟩

theorem inProj_lo (d : Bool) (i : ι) : B.InProj d (B.lo d i) i := ⟨le_rfl, B.lo_le_hi d i⟩

theorem inProj_hi (d : Bool) (i : ι) : B.InProj d (B.hi d i) i := ⟨B.lo_le_hi d i, le_rfl⟩

variable (B)

open scoped Classical in
/-- **Labels and witnesses** for a family of closed rectangles, with labels below `2 ^ m`. The label
of `H` is less than the label of `T` if `H` crosses `T` vertically. If moreover the label of `T`
lies in the cell of width `2 ^ w` of the label of `H` or in the next one, then less than `2 * 2 ^ w`
rectangles with labels in the cell of `H` are strictly taller than `T` and lie over the witness
of `H`. -/
structure IsLabeling [Fintype ι] (m : ℕ) (label : ι → ℕ) (wit : ι → ℝ) : Prop where
  label_lt : ∀ i, label i < 2 ^ m
  wit_mem : ∀ i, B.InProj false (wit i) i
  lt_of_crosses : ∀ {H T}, B.Crosses true H T → label H < label T
  card_lt : ∀ {H T}, B.Crosses true H T → ∀ w ≤ m,
    label T / 2 ^ w = label H / 2 ^ w ∨ label T / 2 ^ w = label H / 2 ^ w + 1 →
    #{U | B.SProj true T U ∧ label U / 2 ^ w = label H / 2 ^ w ∧ B.InProj false (wit H) U} <
      2 * 2 ^ w

open scoped Classical in
/-- The number of rectangles over `x` that are strictly taller than `R` and have a label less
than `c`. -/
def tallerCount [Fintype ι] (label : ι → ℕ) (R : ι) (x : ℝ) (c : ℕ) : ℕ :=
  #{H | B.SProj true R H ∧ B.InProj false x H ∧ label H < c}

/-- The labels are determined by a recursion on the height: the label of `R` is the largest value of
the binary search over the points of the horizontal projection of `R`. -/
theorem exists_label_eq_sSup [Fintype ι] (m : ℕ) : ∃ label : ι → ℕ, ∀ R, label R =
    sSup ((fun x => binarySearch (B.tallerCount label R x) m 0) '' {x | B.InProj false x R}) := by
  classical
  have wf : WellFounded fun H R => B.SProj true R H :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      ⟨fun _ h => h.irrefl⟩
  refine ⟨wf.fix fun R ih => sSup ((fun x => binarySearch (fun c =>
    #{H | ∃ h : B.SProj true R H, B.InProj false x H ∧ ih H h < c}) m 0) ''
      {x | B.InProj false x R}), fun R => ?_⟩
  rw [wf.fix_eq]
  simp only [exists_prop]
  rfl

/-- **Labels.** A family of closed rectangles of depth at most `2 ^ m` has a labeling. This is the
lemma on labels in neighboring cells of arXiv:2612.25000; the search is a variant of a
decomposition due to Chalermsook and Walczak. -/
theorem exists_isLabeling [Fintype ι] [∀ p, DecidablePred (B.Mem p)] {m : ℕ}
    (hB : ∀ p, #{i | B.Mem p i} ≤ 2 ^ m) :
    ∃ label wit, B.IsLabeling m label wit := by
  classical
  obtain ⟨label, hl⟩ := B.exists_label_eq_sSup m
  have hbdd (R : ι) : BddAbove
      ((fun x => binarySearch (B.tallerCount label R x) m 0) '' {x | B.InProj false x R}) := by
    refine ⟨2 ^ m, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    simpa using (binarySearch_lt (B.tallerCount label R x) m 0).le
  have hle {R : ι} {x : ℝ} (hx : B.InProj false x R) :
      binarySearch (B.tallerCount label R x) m 0 ≤ label R := by
    rw [hl R]
    exact le_csSup (hbdd R) ⟨x, hx, rfl⟩
  have hw (R : ι) : ∃ x, B.InProj false x R ∧
      binarySearch (B.tallerCount label R x) m 0 = label R := by
    have := Nat.sSup_mem (Set.Nonempty.image _ ⟨_, inProj_lo (B := B) false R⟩) (hbdd R)
    rw [← hl R] at this
    exact this
  choose wit hwit hwl using hw
  -- at the upper end of the whole range
  have htop {R : ι} {x : ℝ} (hx : B.InProj false x R) :
      B.tallerCount label R x (0 + 2 ^ m) < 0 + 2 ^ m := by
    rw [zero_add]
    refine lt_of_lt_of_le (card_lt_card ?_) (hB (pt false x (B.lo true R)))
    refine ⟨fun H hH => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and, mem_pt] at hH ⊢
      exact ⟨hH.2.1, hH.1.inProj (inProj_lo _ _)⟩
    · have h1 := h (x := R) (by simpa [mem_pt] using ⟨hx, inProj_lo (B := B) true R⟩)
      exact (mem_filter.1 h1).2.1.irrefl
  have hcell {R : ι} {x : ℝ} (hx : B.InProj false x R) {j : ℕ} (hj : j ≤ m) :=
    binarySearch_cell hj (dvd_zero _) (Nat.zero_le _) (htop hx)
  have hcross {H T : ι} (h : B.Crosses true H T) : B.InProj false (wit H) T ∧
      ∀ c, B.tallerCount label H (wit H) c ≤ B.tallerCount label T (wit H) c := by
    refine ⟨h.2.inProj (hwit H), fun c => card_le_card fun U hU => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hU ⊢
    exact ⟨h.1.trans hU.1, hU.2⟩
  refine ⟨label, wit, fun i => ?_, hwit, fun {H T} h => ?_, fun {H T} h w hwm hc => ?_⟩
  · simpa [← hwl i] using binarySearch_lt (B.tallerCount label i (wit i)) m 0
  · obtain ⟨hx, hmono⟩ := hcross h
    have h1 := binarySearch_mono hmono m 0
    rw [hwl H] at h1
    refine lt_of_lt_of_le (lt_of_le_of_ne h1 fun heq => ?_) (hle hx)
    have h2 := (hcell (hwit H) (Nat.zero_le m)).1
    have h3 := (hcell hx (Nat.zero_le m)).2
    rw [hwl H] at h2
    rw [← heq] at h3
    simp only [pow_zero, Nat.div_one, mul_one] at h2 h3
    have h4 : B.tallerCount label H (wit H) (label H) <
        B.tallerCount label T (wit H) (label H + 1) := by
      refine card_lt_card ⟨fun U hU => ?_, fun hs => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hU ⊢
        exact ⟨h.1.trans hU.1, hU.2.1, by omega⟩
      · have := hs (x := H) (mem_filter.2 ⟨mem_univ _, h.1, hwit H, Nat.lt_succ_self _⟩)
        exact (mem_filter.1 this).2.1.irrefl
    omega
  · obtain ⟨hx, hmono⟩ := hcross h
    have h1 := binarySearch_mono hmono m 0
    rw [hwl H] at h1
    have h2 := hle hx
    have h3 := (hcell (hwit H) hwm).1
    have h4 := (hcell hx hwm).2
    rw [hwl H] at h3
    set r := binarySearch (B.tallerCount label T (wit H)) m 0
    set W := 2 ^ w
    set c := label H / W
    have h5 : c ≤ r / W := Nat.div_le_div_right h1
    have h6 : r / W ≤ c + 1 := (Nat.div_le_div_right h2).trans (by omega)
    have hW : 0 < W := by positivity
    have h7 : #{U | B.SProj true T U ∧ label U / W = c ∧ B.InProj false (wit H) U} +
        B.tallerCount label H (wit H) (c * W) ≤
          B.tallerCount label T (wit H) ((r / W + 1) * W) := by
      rw [tallerCount, ← card_union_of_disjoint]
      · refine card_le_card fun U hU => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and] at hU ⊢
        rcases hU with ⟨h8, h9, h10⟩ | ⟨h8, h9, h10⟩
        · exact ⟨h8, h10, (Nat.div_lt_iff_lt_mul hW).1 (by omega)⟩
        · exact ⟨h.1.trans h8, h9, h10.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
      · refine disjoint_left.2 fun U hU hU' => ?_
        simp only [mem_filter, mem_univ, true_and] at hU hU'
        have := (Nat.div_lt_iff_lt_mul hW).2 hU'.2.2
        omega
    have h8 : (r / W + 1) * W ≤ c * W + 2 * W := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

end BoxFamily

end TopComb.Piercing.Rectangles
