module

public import QuantifyingDiscontinuity.Configuration
public import TopComb.Spaces.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal permutation representations

The symmetric-group action and orthogonal projection on the Euclidean sum-zero representation
of Section 4 of arXiv:2511.07636, together with the isometric action on deleted products.
-/

@[expose] public section

noncomputable section

open TopComb Set
open scoped BigOperators RealInnerProductSpace

namespace QuantifyingDiscontinuity

/-- Permuting the rows of a Euclidean tuple is a linear isometry. -/
def rowIsometry {r d : ℕ} (π : Equiv.Perm (Fin r)) :
    EuclideanSpace ℝ (Fin r × Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r × Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr π (Equiv.refl (Fin d)))

@[simp] theorem rowIsometry_apply {r d : ℕ} (π : Equiv.Perm (Fin r))
    (v : EuclideanSpace ℝ (Fin r × Fin d)) (i : Fin r) (j : Fin d) :
    rowIsometry π v (i, j) = v (π.symm i, j) := rfl

@[simp] theorem tupleCoords_rowIsometry {r d : ℕ} (π : Equiv.Perm (Fin r))
    (v : EuclideanSpace ℝ (Fin r × Fin d)) :
    tupleCoords r d (rowIsometry π v) = tupAct π (tupleCoords r d v) := rfl

/-- The row permutation restricted to the sum-zero representation. -/
def SumZero.isometry {r d : ℕ} (π : Equiv.Perm (Fin r)) : SumZero r d ≃ₗᵢ[ℝ] SumZero r d where
  toFun v := ⟨rowIsometry π v, mem_SumZero.mpr (tupAct_mem_W π (mem_SumZero.mp v.2))⟩
  invFun v := ⟨rowIsometry π.symm v,
    mem_SumZero.mpr (tupAct_mem_W π.symm (mem_SumZero.mp v.2))⟩
  left_inv v := by ext i; rcases i with ⟨i, j⟩; simp
  right_inv v := by ext i; rcases i with ⟨i, j⟩; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' v := by
    change ‖rowIsometry π (v : EuclideanSpace ℝ (Fin r × Fin d))‖ = ‖v.1‖
    exact (rowIsometry π).norm_map v.1

@[simp] theorem SumZero.isometry_coe {r d : ℕ} (π : Equiv.Perm (Fin r)) (v : SumZero r d) :
    (SumZero.isometry π v : EuclideanSpace ℝ (Fin r × Fin d)) = rowIsometry π v := rfl

/-- The orthogonal representation `W_r^{⊕d}` of Section 4.1 of arXiv:2511.07636. -/
def SumZero.representation (r d : ℕ) : Equiv.Perm (Fin r) →* (SumZero r d ≃ₗᵢ[ℝ] SumZero r d) where
  toFun := SumZero.isometry
  map_one' := by ext; rfl
  map_mul' π σ := by
    ext v i
    rcases i with ⟨i, j⟩
    rfl

/-- Permute the points of a deleted-product configuration. -/
def deletedPerm {r N k : ℕ} (π : Equiv.Perm (Fin r)) (x : X r N k) : X r N k :=
  ⟨tupAct π x.1, tupAct_mem_X π x.2⟩

@[simp] theorem deletedPerm_val {r N k : ℕ} (π : Equiv.Perm (Fin r)) (x : X r N k) :
    (deletedPerm π x).1 = tupAct π x.1 := rfl

/-- The symmetric-group action on a deleted product. -/
abbrev deletedAction (r N k : ℕ) : MulAction (Equiv.Perm (Fin r)) (X r N k) where
  smul := deletedPerm
  one_smul _ := rfl
  mul_smul π σ x := Subtype.ext (tupAct_mul π σ x.1)

theorem isometry_deletedPerm {r N k : ℕ} (π : Equiv.Perm (Fin r)) :
    Isometry (deletedPerm (N := N) (k := k) π) := by
  apply Isometry.of_dist_eq
  intro x y
  exact (IsometryEquiv.piCongrLeft' (Y := fun _ : Fin r => Fin (N + 1) → ℝ) π).dist_eq
    x.1 y.1

/-- The deleted-product action preserves the metric inherited from the product. -/
abbrev deletedIsometricAction (r N k : ℕ) :
    @IsIsometricSMul (Equiv.Perm (Fin r)) (X r N k) _
      (deletedAction r N k).toSMul := by
  let := deletedAction r N k
  exact ⟨fun π => isometry_deletedPerm π⟩

/-- Subtract the mean from each row of a Euclidean tuple. -/
def rowCenter {r d : ℕ} (v : EuclideanSpace ℝ (Fin r × Fin d)) : SumZero r d :=
  ⟨(tupleCoords r d).symm (pr (tupleCoords r d v)), mem_SumZero.mpr (pr_mem_W _)⟩

@[simp] theorem rowCenter_apply {r d : ℕ} (v : EuclideanSpace ℝ (Fin r × Fin d))
    (i : Fin r) (j : Fin d) :
    (rowCenter v : EuclideanSpace ℝ (Fin r × Fin d)) (i, j) =
      v (i, j) - (r : ℝ)⁻¹ * ∑ a, v (a, j) := by
  change pr (tupleCoords r d v) i j = _
  simp only [pr_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    tupleCoords_apply]

theorem rowCenter_eq_orthogonalProjection {r d : ℕ}
    (v : EuclideanSpace ℝ (Fin r × Fin d)) :
    rowCenter v = (SumZero r d).orthogonalProjectionOnto v := by
  apply Subtype.ext
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (rowCenter v).2
  intro w hw
  rw [mem_SumZero_iff] at hw
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  rw [Fintype.sum_prod_type]
  simp only [rowCenter_apply, sub_sub_cancel]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp [hw]

theorem continuous_rowCenter {r d : ℕ} :
    Continuous (rowCenter : EuclideanSpace ℝ (Fin r × Fin d) → SumZero r d) := by
  exact (SumZero r d).orthogonalProjectionOnto.continuous.congr
    fun v => (rowCenter_eq_orthogonalProjection v).symm

theorem dist_rowCenter_le {r d : ℕ} (v w : EuclideanSpace ℝ (Fin r × Fin d)) :
    dist (rowCenter v) (rowCenter w) ≤ dist v w := by
  simp_rw [rowCenter_eq_orthogonalProjection]
  exact (SumZero r d).lipschitzWith_orthogonalProjectionOnto.dist_le_mul v w |>.trans_eq
    (one_mul _)

theorem rowCenter_eq_zero_iff {r d : ℕ} (v : EuclideanSpace ℝ (Fin r × Fin d)) :
    rowCenter v = 0 ↔ ∀ i j, tupleCoords r d v i = tupleCoords r d v j := by
  have h : rowCenter v = 0 ↔ pr (tupleCoords r d v) = 0 := by
    constructor
    · intro he
      have := congrArg (fun z : SumZero r d => tupleCoords r d z) he
      simpa [rowCenter] using this
    · intro he
      apply Subtype.ext
      simp [rowCenter, he]
  exact h.trans pr_eq_zero_iff

theorem rowCenter_rowIsometry {r d : ℕ} (π : Equiv.Perm (Fin r))
    (v : EuclideanSpace ℝ (Fin r × Fin d)) :
    rowCenter (rowIsometry π v) = SumZero.isometry π (rowCenter v) := by
  apply Subtype.ext
  apply (tupleCoords r d).injective
  exact pr_tupAct π (tupleCoords r d v)

end QuantifyingDiscontinuity
