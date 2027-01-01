module

public import TopComb.SimplicialResistance.WeightedMatrixTree
public import TopComb.SimplicialResistance.Metrics
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Resistance and a rank-one change of a reduced Laplacian

For Theorem 10.26 of arXiv:2511.10749v2, deleting the rows of a lower
spanning tree preserves the kernel of the boundary. The resulting row
Gram matrix is invertible. Its determinant changes by a factor of one
plus the resistance of the normalized simplex when its weight is doubled.
-/

@[expose] public section

noncomputable section

open Finset Matrix TopComb.Laplacian
open TopComb.SetChain (RedHom facesFin mem_facesFin bdFace)

namespace TopComb.SimplicialResistance

/-- The resistance operator depends only on the kernel. -/
theorem resistance_eq_of_ker {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (d : E →ₗ[ℝ] F) (e : E →ₗ[ℝ] G) (h : LinearMap.ker d = LinearMap.ker e) :
    resistance d = resistance e := by
  have he : resistanceOperator d = resistanceOperator e := by
    rw [resistanceOperator_eq_projection, resistanceOperator_eq_projection]
    have hr : LinearMap.range d.adjoint = LinearMap.range e.adjoint := by
      rw [← LinearMap.orthogonal_ker,← LinearMap.orthogonal_ker,h]
    exact congrArg (fun p : Submodule ℝ E => p.starProjection.toLinearMap) hr
  unfold resistance form
  rw [he]

section Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- With independent rows the diagonal of the orthogonal projection can be
read off using the inverse of the row Gram matrix. -/
theorem resistance_column (D : Matrix I J ℝ) (h : IsUnit (D * Dᵀ).det) (s : J) :
    resistance D.toEuclideanLin (EuclideanSpace.basisFun J ℝ s) =
      D.col s ⬝ᵥ ((D * Dᵀ)⁻¹ *ᵥ D.col s) := by
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 ((D * Dᵀ)⁻¹ *ᵥ D.col s)
  let x := EuclideanSpace.basisFun J ℝ s
  let d := D.toEuclideanLin
  have ha : d.adjoint = Dᵀ.toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  have he : d (d.adjoint y) = d x := by
    rw [ha]
    unfold x
    rw [EuclideanSpace.basisFun_apply]
    ext i
    change (D *ᵥ Dᵀ *ᵥ (D * Dᵀ)⁻¹ *ᵥ D.col s) i = (D *ᵥ Pi.single s 1) i
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec, mulVec_single_one]
  have hp := congrArg (pseudoInverse d) he
  rw [pseudoInverse_apply, pseudoInverse_apply,
    (isProj_resistanceOperator d).map_id _ (LinearMap.mem_range_self _ _)] at hp
  change inner ℝ (resistanceOperator d x) (EuclideanSpace.basisFun J ℝ s) = _
  rw [← hp,EuclideanSpace.inner_basisFun_real,ha]
  rfl

omit [DecidableEq J] [Fintype J] in
/-- The matrix determinant lemma for a single column. -/
theorem det_add_outer {A : Matrix I I ℝ} (h : IsUnit A.det) (u : I → ℝ) :
    (A + vecMulVec u u).det = A.det * (1 + u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [vecMulVec_eq Unit,det_add_replicateCol_mul_replicateRow h]
  congr 1
  rw [det_unique,
    Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_assoc,← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply]

end Matrix

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
  (W : FaceWeight K) {k : ℕ} {U : Finset (Finset V)}

/-- Weighted boundary with the rows in `U` omitted and the remaining rows
in their original coordinates. -/
def cutBoundary (k : ℕ) (U : Finset (Finset V)) :
    Matrix ↥(facesFin K (k+1) \ U) ↥(faces K (k+2)) ℝ :=
  Matrix.of fun s t => bdFace ℝ t.val s.val * Real.sqrt (W t.val)

theorem cutBoundary_gram (k : ℕ) (U : Finset (Finset V)) :
    cutBoundary W k U * (cutBoundary W k U)ᵀ = reducedLaplacian ℝ K U k W := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = ∑ t ∈ facesFin K (k+2), W t * (bdFace ℝ t i.val * bdFace ℝ t j.val)
  rw [← faces_eq_facesFin K (k+1), ← Finset.sum_coe_sort (faces K (k+2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [transpose_apply,cutBoundary,of_apply,of_apply]
  linear_combination bdFace ℝ t.val i.val * bdFace ℝ t.val j.val *
    Real.sq_sqrt (weight_pos W t).le

theorem ker_boundary_le (k : ℕ) (U : Finset (Finset V)) :
    LinearMap.ker (boundary W (k+1)) ≤ LinearMap.ker (cutBoundary W k U).toEuclideanLin := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext i
  let j : faces K (k+1) := ⟨i.val,by
    rw [faces_eq_facesFin]
    exact (mem_sdiff.mp i.property).1⟩
  have he := congrArg (fun y : Chains K (k+1) => y j) hx
  change (∑ t, normalizedBoundary W (k+1) j t * x t) = 0 at he
  change (∑ t, cutBoundary W k U i t * x t) = 0
  apply (mul_eq_zero.mp (show (Real.sqrt (W j.val))⁻¹ *
      (∑ t, cutBoundary W k U i t * x t) = 0 from ?_)).resolve_left
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (weight_pos W j)))
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) he
  simp only [normalizedBoundary,cutBoundary,of_apply,mul_assoc]
  rfl

/-- Deleting these rows preserves the cycle space. -/
theorem Root.ker_cutBoundary (h : Root K U k) (ht : Finite (RedHom ℤ K k)) :
    LinearMap.ker (boundary W (k+1)) = LinearMap.ker (cutBoundary W k U).toEuclideanLin := by
  refine Submodule.eq_of_le_of_finrank_le (ker_boundary_le W k U) ?_
  let D := cutBoundary W k U
  have hr : D.rank = #(facesFin K (k+1) \ U) := by
    rw [← rank_self_mul_transpose, cutBoundary_gram, rank_of_isUnit, Fintype.card_coe]
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.det_pos W ht).ne')
  have hle : Module.finrank ℝ (LinearMap.range (boundary W (k+1))) ≤
      Module.finrank ℝ (LinearMap.range D.toEuclideanLin) := by
    rw [boundary, toEuclideanLin_eq_toLin_orthonormal,
      toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin,
      ← rank_eq_finrank_range_toLin, hr]
    exact h.rank_le W ht
  have h₁ := D.toEuclideanLin.finrank_range_add_finrank_ker
  have h₂ := (boundary W (k+1)).finrank_range_add_finrank_ker
  change Module.finrank ℝ (LinearMap.ker D.toEuclideanLin) ≤ _
  have hdim : Module.finrank ℝ (Chains K (k + 1 + 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (faces K (k + 2))) := rfl
  omega

/-- The weighted resistance of a simplex in the reduced coordinates. -/
theorem Root.reduced_resistance (h : Root K U k) (ht : Finite (RedHom ℤ K k))
    (s : faces K (k+2)) :
    W s.val * resistance (boundary W (k+1)) (simplex W s) =
      (cutBoundary W k U).col s ⬝ᵥ
        ((reducedLaplacian ℝ K U k W)⁻¹ *ᵥ (cutBoundary W k U).col s) := by
  rw [← resistance_normalized W (k+1),resistance_eq_of_ker _ _ (h.ker_cutBoundary W ht),
    resistance_column,cutBoundary_gram]
  rw [cutBoundary_gram,isUnit_iff_ne_zero]
  exact (h.det_pos W ht).ne'

end TopComb.SimplicialResistance
