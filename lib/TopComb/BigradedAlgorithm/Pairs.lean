module

public import TopComb.BigradedAlgorithm.Changes

/-! # Matched pivots and a triangular complement -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable {a : I → Grade} {b : J → Grade} {M : Matrix I J K} [Fintype I]

/-- A leading entry at the column's own grade. -/
def Match (a : I → Grade) (b : J → Grade) (M : Matrix I J K) (i : I) (j : J) :=
  @Pivot I J K (byGrade a).ord _ M i j ∧ a i = b j

/-- The leading entries used for cancellation occupy distinct rows. -/
def Separate (a : I → Grade) (b : J → Grade) (M : Matrix I J K) : Prop :=
  ∀ ⦃i j l⦄, Match a b M i j → Match a b M i l → j = l

/-- Rows disjoint from all matched pairs. -/
def keepRow (a : I → Grade) (b : J → Grade) (M : Matrix I J K) (i : I) :=
  ¬ ∃ j, Match a b M i j

/-- Columns with no same-grade pivot. -/
def keepCol (a : I → Grade) (b : J → Grade) (M : Matrix I J K) (j : J) :=
  ¬ ∃ i, Match a b M i j

theorem strict_column (h : Graded a b M) {j : J} (hj : keepCol a b M j) :
    Below a (b j) (M.col j) := by
  intro i hi
  have hl := h.le (show M i j ≠ 0 from hi)
  refine lt_of_le_of_ne hl ?_
  intro he
  have hn : M.col j ≠ 0 := fun hz => hi (congrFun hz i)
  let _ := (byGrade a).ord
  obtain ⟨r, hr⟩ := pivot_of_ne hn
  have hg := h.le hr.1
  have hi' : Earlier (byGrade a) i r := OrderKey.before hr hi
  refine hj ⟨r, hr, hg.eq_or_lt.resolve_right ?_⟩
  intro ht
  exact sorted_strict (ht.trans_eq he.symm) hi'

/-- Identity columns at retained rows, and the matching column at every other row. -/
def complement (a : I → Grade) (b : J → Grade) (M : Matrix I J K) : Matrix I I K :=
  Matrix.of fun l i =>
    if h : ∃ j, Match a b M i j then M l h.choose else (Pi.single i 1 : I → K) l

theorem complement_kept {i : I} (hi : keepRow a b M i) :
    (complement a b M).col i = Pi.single i 1 := by
  funext l
  simp only [Matrix.col_apply, complement, of_apply, dite_eq_right hi]

theorem complement_pair (hs : Separate a b M) {i : I} {j : J} (hij : Match a b M i j) :
    (complement a b M).col i = M.col j := by
  have h : ∃ k, Match a b M i k := ⟨_, hij⟩
  funext l
  simp only [Matrix.col_apply, complement, of_apply, dite_eq_left h, hs h.choose_spec hij]

theorem complement_inj (a : I → Grade) (b : J → Grade) (M : Matrix I J K) :
    Function.Injective (complement a b M).mulVec := by
  let _ := (byGrade a).ord
  apply mulVec_injective_iff_isUnit.mpr
  apply triangular_unit
  intro i
  by_cases h : ∃ j, Match a b M i j
  · obtain ⟨hn, hz⟩ := h.choose_spec.1
    simp only [Pivot, complement, of_apply, dite_eq_left h]
    exact ⟨hn, hz⟩
  · simp only [Pivot, complement, of_apply, dite_eq_right h, Pi.single_apply]
    exact ⟨by simp, fun k hk => ite_eq_right hk.ne'⟩

/-- The matched columns extend to a graded basis. -/
def targetChange (h : Graded a b M) : Change K a where
  mat := complement a b M
  inj := complement_inj _ _ _
  graded i := by
    by_cases hi : ∃ j, Match a b M i j
    · have he : (complement a b M).col i = M.col hi.choose := by
        funext l
        simp only [Matrix.col_apply, complement, of_apply, dite_eq_left hi]
      rw [he, hi.choose_spec.2]
      exact h _
    rw [complement_kept hi]
    exact single_mem _

end TopComb.BigradedAlgorithm
