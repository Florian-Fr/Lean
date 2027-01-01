module

public import TopComb.BigradedAlgorithm.Leading

/-! # The nullspace and its coefficient map in Algorithm 2 -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable [Fintype I] [Fintype J]

/-- Matrix inversion with a fixed choice of equality on the index set. -/
def inverse (M : Matrix I I K) := M⁻¹

omit [Fintype I] in
theorem col_apply {M : Matrix I J K} {N : Matrix J L K} (j : L) :
    (M * N).col j = M *ᵥ N.col j := rfl

theorem inverse_left {M : Matrix I I K} (h : Function.Injective M.mulVec) (x : I → K) :
    inverse M *ᵥ M *ᵥ x = x := by
  rw [inverse, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp
    (mulVec_injective_iff_isUnit.mp h)), one_mulVec]

theorem inverse_right {M : Matrix I I K} (h : Function.Injective M.mulVec) (x : I → K) :
    M *ᵥ inverse M *ᵥ x = x := by
  rw [inverse, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp
    (mulVec_injective_iff_isUnit.mp h)), one_mulVec]

/-- Columns indexed by a predicate. -/
def select (M : Matrix I J K) (P : J → Prop) : Matrix I (Subtype P) K :=
  M.submatrix id Subtype.val

/-- Coordinates indexed by a predicate. -/
def restrictRows (P : I → Prop) (M : Matrix I J K) : Matrix (Subtype P) J K :=
  M.submatrix Subtype.val id

/-- Extend a restricted coordinate vector by zeros. -/
def pad (P : J → Prop) (x : Subtype P → K) (j : J) : K :=
  if hj : P j then x ⟨j, hj⟩ else 0

omit [Fintype J] in
@[simp] theorem pad_val {P : J → Prop} (x : Subtype P → K) (j : Subtype P) :
    pad P x j.val = x j := by simp [pad, j.2]

omit [Fintype I] in
theorem select_apply (M : Matrix I J K) (P : J → Prop) (x : Subtype P → K) :
    select M P *ᵥ x = M *ᵥ pad P x := by
  funext i
  rw [mulVec, mulVec, dotProduct, dotProduct, ← Fintype.sum_subtype_add_sum_subtype P]
  simp [pad, select, submatrix_apply, Subtype.property]
  exact sum_eq_zero fun j _ => dite_eq_right j.2

omit [Fintype I] in
theorem restrictRows_apply (M : Matrix I J K) (P : I → Prop) (x : J → K) (i : Subtype P) :
    (restrictRows P M *ᵥ x) i = (M *ᵥ x) i.val := rfl

namespace First

variable [LinearOrder I] [LinearOrder J] {A : Matrix I J K} (r : Reduction A)

/-- The column set of zero columns of the first reduced matrix. -/
def zero (j : J) := (A * r.V).col j = 0

/-- The corresponding columns in the change of basis. -/
def Z := select r.V (zero r)

/-- Projection to the nullspace coordinates in the triangular basis. -/
def coordinates := restrictRows (zero r) (inverse r.V)

omit [Fintype I] in
theorem inj : Function.Injective r.V.mulVec :=
  mulVec_injective_iff_isUnit.mpr (reduction_unit r)

omit [Fintype I] in
theorem annihilates (x : Subtype (zero r) → K) : A *ᵥ Z r *ᵥ x = 0 := by
  rw [mulVec_mulVec]
  have he : A * Z r = 0 := by
    ext i j
    exact congrFun j.2 i
  rw [he, zero_mulVec]

omit [Fintype I] in
theorem left (x : Subtype (zero r) → K) : coordinates r *ᵥ Z r *ᵥ x = x := by
  funext j
  rw [coordinates, restrictRows_apply, Z, select_apply, inverse_left (inj r), pad_val]

theorem right (x : J → K) (hx : A *ᵥ x = 0) : Z r *ᵥ coordinates r *ᵥ x = x := by
  let y := inverse r.V *ᵥ x
  have hy : r.V *ᵥ y = x := inverse_right (inj r) _
  have h : (A * r.V) *ᵥ y = 0 := by rw [← mulVec_mulVec, hy, hx]
  rw [Z, select_apply]
  refine Eq.trans (congrArg r.V.mulVec ?_) hy
  funext j
  by_cases hj : zero r j
  · rw [pad, dite_eq_left hj]; rfl
  rw [pad, dite_eq_right hj]
  exact (reduced_null r.reduced h hj).symm

end First

end TopComb.BigradedAlgorithm
