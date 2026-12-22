module

public import GHSpheres.KatzBase
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Ordered tetrahedra on the two-sphere

An ordered tetrahedron for Remark 5.7 of arXiv:2301.00246 consists of four unit
vectors satisfying the diameter bound whose convex hull contains zero. In the
interval of the remark the barycentric coordinates of zero are positive and
depend continuously on the four vertices.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset Matrix
open scoped RealInnerProductSpace Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The ordered vertices lie on the sphere and their convex hull contains zero. -/
def Shape (q : ℝ) (v : Fin 4 → E) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ (∀ i j, -q < ⟪v i, v j⟫) ∧ (0 : E) ∈ convexHull ℝ (Set.range v)

abbrev Ordered (q : ℝ) := {v : Fin 4 → E // Shape q v}

variable {q : ℝ} {v : Fin 4 → E}

theorem Shape.small (h : Shape q v) (hq : q < cutoff) : Small (univ.image v) := by
  constructor
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact h.1 i
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  obtain ⟨j, -, rfl⟩ := mem_image.mp hy
  exact (neg_lt_neg hq).trans (h.2.1 i j)

theorem Shape.base (h : Shape q v) (hq : q < cutoff) : Base (univ.image v) (univ.image v) := by
  have hs := h.small hq
  have hz : (0 : E) ∈ convexHull ℝ (↑(univ.image v) : Set E) := by simpa using h.2.2
  exact ⟨Subset.rfl, le_antisymm (card_image_le.trans (by simp))
    (four_le_card hs.unit hs.half hz), hz⟩

theorem Shape.injective (h : Shape q v) (hq : q < cutoff) : Function.Injective v := by
  have hcard : (univ.image v).card = (univ : Finset (Fin 4)).card := by
    simpa using (h.base hq).card
  exact fun _ _ => card_image_iff.mp hcard (mem_univ _) (mem_univ _)

theorem Shape.independent (h : Shape q v) (hq : q < cutoff) : AffineIndependent ℝ v := by
  have hs := h.small hq
  have hb := h.base hq
  let e : Fin 4 ↪ univ.image v := ⟨fun i => ⟨v i, mem_image_of_mem _ (mem_univ i)⟩,
    fun _ _ he => h.injective hq (congrArg Subtype.val he)⟩
  exact (tetra_independent hs.unit hs.half hb.zero hb.card).comp_embedding e

theorem Shape.exists_weights (h : Shape q v) (hq : q < cutoff) :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = 0 := by
  have hs := h.small hq
  have hb := h.base hq
  obtain ⟨w, hw, hw₁, hw₂⟩ := tetra_weights hs.unit hs.half hb.zero hb.card
  rw [sum_image (h.injective hq).injOn] at hw₁ hw₂
  exact ⟨w ∘ v, fun i => hw _ (mem_image_of_mem _ (mem_univ i)), hw₁, hw₂⟩

/-- The matrix whose columns are the vertices with an initial coordinate of one. -/
def augmentedMatrix (v : Fin 4 → E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => Fin.cases 1 (fun k => v j k) i

theorem continuous_augmentedMatrix : Continuous augmentedMatrix := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ k => exact (PiLp.continuous_apply _ _ k).comp (continuous_apply j)

theorem Shape.augmentedMatrix_unit (h : Shape q v) (hq : q < cutoff) :
    IsUnit (augmentedMatrix v) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hz : augmentedMatrix v *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have h₁ : ∑ i, (x - y) i = 0 := by
    simpa [augmentedMatrix, mulVec, dotProduct] using congrFun hz 0
  have h₂ : ∑ i, (x - y) i • v i = 0 := by
    ext j
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, augmentedMatrix,
      mulVec, dotProduct, of_apply, Fin.cases_succ, WithLp.ofLp_zero, Pi.zero_apply, mul_comm]
      using congrFun hz j.succ
  apply sub_eq_zero.mp
  exact funext fun i => affineIndependent_iff.mp (h.independent hq) _ _ h₁ h₂ i (mem_univ i)

/-- Barycentric coordinates of the origin, obtained by inverting the augmented matrix. -/
def zeroWeights (v : Fin 4 → E) : Fin 4 → ℝ :=
  (augmentedMatrix v)⁻¹ *ᵥ Pi.single 0 1

theorem Shape.zeroWeights_eq (h : Shape q v) (hq : q < cutoff)
    {w : Fin 4 → ℝ} (hw₁ : ∑ i, w i = 1) (hw₂ : ∑ i, w i • v i = 0) :
    zeroWeights v = w := by
  have he : augmentedMatrix v *ᵥ w = Pi.single 0 1 := by
    ext i
    cases i using Fin.cases with
    | zero => simp [augmentedMatrix, mulVec, dotProduct, hw₁]
    | succ j =>
      have e := congrArg (fun x : E => x j) hw₂
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at e
      simpa [augmentedMatrix, mulVec, dotProduct, mul_comm] using e
  have hi := (isUnit_iff_isUnit_det _).mp (h.augmentedMatrix_unit hq)
  rw [zeroWeights, ← he, mulVec_mulVec, nonsing_inv_mul _ hi, one_mulVec]

theorem Shape.zeroWeights_spec (h : Shape q v) (hq : q < cutoff) :
    (∀ i, 0 < zeroWeights v i) ∧ ∑ i, zeroWeights v i = 1 ∧
      ∑ i, zeroWeights v i • v i = 0 := by
  obtain ⟨w, hw, h₁, h₂⟩ := h.exists_weights hq
  rw [h.zeroWeights_eq hq h₁ h₂]
  exact ⟨hw, h₁, h₂⟩

theorem continuous_zeroWeights (hq : q < cutoff) :
    Continuous fun v : Ordered q => zeroWeights v.val := by
  have hi : Continuous fun v : Ordered q => (augmentedMatrix v.val)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have hc : ContinuousAt Inv.inv (augmentedMatrix v.val) := by
      apply continuousAt_matrix_inv
      simp only [funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp
        (v.property.augmentedMatrix_unit hq)).ne_zero
    exact hc.comp_of_eq (continuous_augmentedMatrix.comp continuous_subtype_val).continuousAt rfl
  exact hi.matrix_mulVec continuous_const

end GHSpheres.Katz
