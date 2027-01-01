module

public import TopComb.PresentationReduction.Triangular

/-!
# Simultaneous pivot clearing

A scan of the reduced left block records the column with each bottom
pivot. These columns, ordered by pivot row, give an invertible triangular
submatrix. One solve clears all pivot rows in the right block.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Classical

namespace TopComb.PresentationReduction

variable {ι κ α K : Type*} [LinearOrder ι] [LinearOrder κ] [Field K]

/-- The last nonzero row, or none for a zero column. -/
def bottom [Fintype ι] (A : Matrix ι κ K) (j : κ) : Option ι :=
  let s := Finset.univ.filter (fun i => A i j ≠ 0)
  if h : s.Nonempty then some (s.max' h) else none

omit [LinearOrder κ] in
theorem bottom_iff [Fintype ι] (A : Matrix ι κ K) (i : ι) (j : κ) :
    bottom A j = some i ↔ Pivot A i j := by
  let s := Finset.univ.filter (fun i => A i j ≠ 0)
  have hs (r) : r ∈ s ↔ A r j ≠ 0 := by simp [s]
  unfold bottom
  dsimp only
  split
  · rename_i h
    have hm := (hs _).mp (Finset.max'_mem s h)
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hm, fun k hk => ?_⟩
      by_contra hn
      exact hk.not_ge (Finset.le_max' s k ((hs k).mpr hn))
    · intro hp
      exact le_antisymm (le_of_not_gt fun ht => hm (hp.2 _ ht))
        (Finset.le_max' s _ ((hs i).mpr hp.1))
  · rename_i h
    exact iff_of_false (by simp) (fun hp => h ⟨i,(hs i).mpr hp.1⟩)

variable (A : Matrix ι κ K)

/-- A row of the pivot table. -/
abbrev Rows := {i // ∃ j, Pivot A i j}

/-- Column occupying the pivot row, unique after reduction. -/
def chosen (i : Rows A) : κ := i.property.choose

omit [LinearOrder κ] in
theorem chosen_pivot (i : Rows A) : Pivot A i.val (chosen A i) :=
  i.property.choose_spec

omit [LinearOrder κ] in
theorem chosen_injective : Function.Injective (chosen A) := by
  intro i j he
  have hi := chosen_pivot A i
  have hj := chosen_pivot A j
  rw [he] at hi
  exact Subtype.ext (le_antisymm
    (le_of_not_gt fun h => hi.1 (hj.2 _ h))
    (le_of_not_gt fun h => hj.1 (hi.2 _ h)))

omit [LinearOrder κ] in
theorem chosen_lookup [Fintype ι] (ha : Reduced A) (i : Rows A) (j : κ) :
    chosen A i = j ↔ bottom A j = some i.val := by
  rw [bottom_iff]
  exact ⟨fun e => e ▸ chosen_pivot A i, ha i.val _ _ (chosen_pivot A i)⟩

omit [LinearOrder κ] in
theorem rows_le [Fintype ι] [Fintype κ] :
    Fintype.card (Rows A) ≤ Fintype.card κ :=
  Fintype.card_le_of_injective _ (chosen_injective A)

/-- Selection matrix for the pivot columns of A. -/
def select : Matrix κ (Rows A) K := (1 : Matrix κ κ K).submatrix id (chosen A)

/-- The square matrix on pivot rows and the associated columns. -/
def pivotBlock : Matrix (Rows A) (Rows A) K :=
  A.submatrix Subtype.val (chosen A)

omit [LinearOrder κ] in
theorem pivot_triangular : Triangular (pivotBlock A) where
  diag i := (chosen_pivot A i).1
  upper i j hij := (chosen_pivot A j).2 i.val hij

theorem select_block [Fintype κ] :
    A.submatrix (Subtype.val (p := fun i => ∃ j, Pivot A i j)) id * select A = pivotBlock A := by
  rw [select]
  exact Matrix.mul_submatrix_one (Equiv.refl κ) (chosen A) _

variable [Fintype ι] [Fintype κ] [Fintype α] (B : Matrix ι α K)

/-- Restrict the right block to the pivot rows. -/
def rhs : Matrix (Rows A) α K := B.submatrix Subtype.val id

/-- A right block with all entries in the left pivot rows zeroed out. -/
structure Cleared where
  /-- The coefficients used to clear the right block. -/
  X : Matrix κ α K
  /-- The resulting right block. -/
  S : Matrix ι α K
  /-- The result subtracts a combination of left columns. -/
  eq : S = B - A * X
  /-- All left pivot rows vanish in the result. -/
  zero : ∀ i j, Pivot A i j → ∀ k, S i k = 0

omit [Fintype α] in
theorem clear_zero (U : Matrix (Rows A) (Rows A) K) (hu : pivotBlock A * U = 1)
    (i : ι) (j : κ) (hp : Pivot A i j) (k : α) :
    (B - A * (select A * (U * rhs A B))) i k = 0 := by
  have he : rhs A (A * (select A * (U * rhs A B))) = rhs A B := by
    unfold rhs
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id,
      ← Matrix.mul_assoc, select_block, ← Matrix.mul_assoc,hu,Matrix.one_mul]
  exact sub_eq_zero.mpr (congrFun (congrFun he ⟨i,j,hp⟩) k).symm

/-- The elimination step. The entry charges cover pivot scanning, gathering
the two submatrices, forming the selector and performing the subtraction. -/
def clear (d : ℕ) (hk : Fintype.card κ ≤ 2^d) (ha : Fintype.card α ≤ 2^d) :
    Run (Cleared A B) :=
  let hr := (rows_le A).trans hk
  let u := invert d (pivotBlock A) (pivot_triangular A) hr
  let y := times d u.value.val (rhs A B) hr ha
  let x := times d (select A) y.value hr ha
  let z := times d A x.value hk ha
  ⟨⟨x.value,B-z.value,rfl,clear_zero A B u.value.val (identity_eq u.value.property)⟩,
    u.ops ++ y.ops ++ x.ops ++ z.ops ++
      [.entries (5*(Fintype.card ι + 2^d)*2^d)]⟩

end TopComb.PresentationReduction
