module

public import TopComb.BigradedAlgorithm.Nullspace

/-! # Lexicographic and colexicographic pivots after two reductions -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

/-- A second row order without a competing instance on the column labels. -/
structure OrderKey (I : Type) where
  /-- Row comparison. -/
  ord : LinearOrder I

namespace OrderKey

variable [LinearOrder J] [Fintype J] (o : OrderKey I) {M : Matrix I J K}

/-- Reduction output with an explicit row comparison. -/
abbrev Run (M : Matrix I J K) := @Reduction I J K o.ord _ _ _ M

/-- The triangular factor of a reduction with the specified row comparison. -/
def factor (s : o.Run M) : Matrix J J K := @Reduction.V I J K o.ord _ _ _ M s

theorem diag (s : o.Run M) (j : J) : o.factor s j j = 1 :=
  @Reduction.diag I J K o.ord _ _ _ M s j

theorem upper (s : o.Run M) (i j : J) (h : j < i) : o.factor s i j = 0 :=
  @Reduction.upper I J K o.ord _ _ _ M s i j h

theorem inj (s : o.Run M) : Function.Injective (o.factor s).mulVec := by
  let _ := o.ord
  exact mulVec_injective_iff_isUnit.mpr (reduction_unit s)

theorem reduced (s : o.Run M) : @Reduced I J K o.ord _ (M * o.factor s) :=
  @Reduction.reduced I J K o.ord _ _ _ M s

end OrderKey

namespace First

variable [LinearOrder I] [LinearOrder J] [Fintype J] {A : Matrix I J K} (r : Reduction A)

/-- Reduction of the nullspace columns in a second row order, retaining
the first order on the columns. -/
abbrev Second (o : OrderKey J) :=
  o.Run (Z r)

variable {o : OrderKey J} (s : Second r o)

/-- Columns returned by the second reduction. -/
def basis := Z r * (o.factor s)

/-- Coordinates in the returned columns. -/
def coeff := inverse (o.factor s) * coordinates r

theorem second_inj : Function.Injective (o.factor s).mulVec := by
  exact o.inj s

theorem basis_left (x : Subtype (zero r) → K) : coeff r s *ᵥ basis r s *ᵥ x = x := by
  rw [basis, coeff, ← mulVec_mulVec, ← mulVec_mulVec, left, inverse_left (second_inj r s)]

theorem basis_right [Fintype I] (x : J → K) (hx : A *ᵥ x = 0) :
    basis r s *ᵥ coeff r s *ᵥ x = x := by
  rw [basis, coeff, ← mulVec_mulVec, ← mulVec_mulVec, inverse_right (second_inj r s),
    right r x hx]

theorem basis_null (x : Subtype (zero r) → K) : A *ᵥ basis r s *ᵥ x = 0 := by
  rw [basis, ← mulVec_mulVec, annihilates]

theorem basis_diag (j : Subtype (zero r)) : basis r s j.val j = 1 := by
  rw [basis, Matrix.mul_apply, Fintype.sum_eq_single j]
  · change r.V j.val j.val * (o.factor s) j j = _
    rw [o.diag s, r.diag, one_mul]
  intro k hk
  rcases lt_or_gt_of_ne hk with h | h
  · exact mul_eq_zero_of_left (r.upper j.val k.val h) _
  · exact mul_eq_zero_of_right _ (o.upper s _ _ h)

theorem lex_pivot (j : Subtype (zero r)) : Pivot (basis r s) j.val j := by
  refine ⟨(basis_diag r s j).trans_ne one_ne_zero, ?_⟩
  intro i hi
  rw [basis, Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  rcases le_or_gt l j with h | h
  · exact mul_eq_zero_of_left (r.upper _ _ (lt_of_le_of_lt (show l.val ≤ j.val from h) hi)) _
  · exact mul_eq_zero_of_right _ (o.upper s _ _ h)

theorem lex_reduced : Reduced (basis r s) := by
  intro i j k hj hk
  exact Subtype.ext ((pivot_unique (lex_pivot r s j) hj).trans
    (pivot_unique hk (lex_pivot r s k)))

theorem colex_reduced : @Reduced J _ K o.ord _ (basis r s) := o.reduced s

theorem colex_exists (j : Subtype (zero r)) : ∃ i, @Pivot J _ K o.ord _ (basis r s) i j :=
  @pivot_of_ne K _ J _ _ _ _ o.ord (fun he => (lex_pivot r s j).1 (congrFun he j.val))

end First

end TopComb.BigradedAlgorithm
