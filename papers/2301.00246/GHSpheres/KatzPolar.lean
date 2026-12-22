module

public import GHSpheres.KatzGram
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section

/-!
# Polar deformation of weighted tetrahedra

For Remark 5.7 of arXiv:2301.00246, write a weighted tetrahedron as the image
of a regular one by a matrix `M`. Keep the orthogonal factor in the polar
decomposition and move the square of the positive factor linearly to the identity.
This gives a strong deformation retraction to the regular tetrahedra, compatible
with orthogonal changes of reference frame.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Matrix
open scoped ContinuousMap MatrixOrder Matrix.Norms.L2Operator unitInterval

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Orth" => Matrix.orthogonalGroup (Fin 3) ℝ

/-- Orthogonal factor of a nonsingular matrix. -/
def polar (M : Mat) : Mat := M * (CFC.sqrt (Mᵀ * M))⁻¹

/-- Interpolation through square roots of the Gram matrices. -/
def deform (t : ℝ) (M : Mat) : Mat :=
  polar M * CFC.sqrt ((1 - t) • (Mᵀ * M) + t • (1 : Mat))

private theorem gram_nonneg (M : Mat) : 0 ≤ Mᵀ * M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self M).nonneg

private theorem sqrt_symm (G : Mat) : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq

private theorem det_unit_sqrt {G : Mat} (hG : G.PosDef) : IsUnit (CFC.sqrt G).det :=
  (isUnit_iff_isUnit_det _).mp (CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hG.isStrictlyPositive)

private theorem orth_left (Q : Orth) : Q.valᵀ * Q.val = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp Q.property

private theorem orth_right (Q : Orth) : Q.val * Q.valᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp Q.property

variable {q : ℝ} {M : Mat}

theorem polar_mem (h : (Mᵀ * M).PosDef) : polar M ∈ Orth := by
  have hu := det_unit_sqrt h
  have hs := CFC.sqrt_mul_sqrt_self (Mᵀ * M) (gram_nonneg M)
  rw [mem_orthogonalGroup_iff', polar, transpose_mul, transpose_nonsing_inv, sqrt_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ]
  calc
    _ = (CFC.sqrt (Mᵀ * M))⁻¹ * (CFC.sqrt (Mᵀ * M) * CFC.sqrt (Mᵀ * M) *
        (CFC.sqrt (Mᵀ * M))⁻¹) := by rw [hs]
    _ = 1 := by
      rw [Matrix.mul_assoc (CFC.sqrt _), mul_nonsing_inv _ hu, Matrix.mul_one,
        nonsing_inv_mul _ hu]

theorem polar_orthogonal (Q : Orth) : polar Q.val = Q.val := by
  simp only [polar, orth_left Q, CFC.sqrt_one, inv_one, Matrix.mul_one]

theorem deform_zero (h : (Mᵀ * M).PosDef) : deform 0 M = M := by
  simp only [deform, sub_zero, one_smul, zero_smul, add_zero, polar]
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (det_unit_sqrt h), Matrix.mul_one]

theorem deform_one (M : Mat) : deform 1 M = polar M := by
  simp [deform, CFC.sqrt_one]

theorem deform_orthogonal (t : ℝ) (Q : Orth) : deform t Q.val = Q.val := by
  rw [deform, polar_orthogonal, orth_left Q, ← add_smul,
    sub_add_cancel, one_smul, CFC.sqrt_one, Matrix.mul_one]

theorem deform_mem (h : Admissible q (Mᵀ * M)) (hq : 1 / 3 < q) (t : I) :
    Admissible q ((deform t M)ᵀ * deform t M) := by
  have hs := h.segment hq t.property
  rw [deform, transpose_mul, sqrt_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (polar M)ᵀ,
    (mem_orthogonalGroup_iff' _ _).mp (polar_mem h.1), Matrix.one_mul,
    CFC.sqrt_mul_sqrt_self _ hs.1.posSemidef.nonneg]
  exact hs

private theorem conj_mul (Q : Orth) (A B : Mat) :
    Q.valᵀ * A * Q.val * (Q.valᵀ * B * Q.val) = Q.valᵀ * (A * B) * Q.val := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.val Q.valᵀ, orth_right, Matrix.one_mul]

private theorem conj_sqrt (Q : Orth) (G : Mat) (hG : 0 ≤ G) :
    CFC.sqrt (Q.valᵀ * G * Q.val) = Q.valᵀ * CFC.sqrt G * Q.val := by
  have hc (A : Mat) (h : 0 ≤ A) : 0 ≤ Q.valᵀ * A * Q.val := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (h.posSemidef.conjTranspose_mul_mul_same Q.val).nonneg
  rw [CFC.sqrt_eq_iff _ _ (hc _ hG) (hc _ (CFC.sqrt_nonneg _)), conj_mul,
    CFC.sqrt_mul_sqrt_self _ hG]

private theorem gram_conj (M : Mat) (Q : Orth) :
    (M * Q.val)ᵀ * (M * Q.val) = Q.valᵀ * (Mᵀ * M) * Q.val := by
  simp only [transpose_mul, Matrix.mul_assoc]

theorem polar_mul_orthogonal (M : Mat) (Q : Orth) :
    polar (M * Q.val) = polar M * Q.val := by
  rw [polar, polar, gram_conj, conj_sqrt _ _ (gram_nonneg M), Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (orth_left Q),
    Matrix.inv_eq_right_inv (orth_left Q)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.val Q.valᵀ, orth_right, Matrix.one_mul]

theorem deform_mul_orthogonal (t : ℝ) (M : Mat) (Q : Orth) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deform t (M * Q.val) = deform t M * Q.val := by
  have he : (1 - t) • ((M * Q.val)ᵀ * (M * Q.val)) + t • (1 : Mat) =
      Q.valᵀ * ((1 - t) • (Mᵀ * M) + t • (1 : Mat)) * Q.val := by
    rw [gram_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, orth_left]
  have hn : 0 ≤ (1 - t) • (Mᵀ * M) + t • (1 : Mat) :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr ht.2) (gram_nonneg M))
      (smul_nonneg ht.1 zero_le_one)
  rw [deform, deform, polar_mul_orthogonal, he, conj_sqrt _ _ hn]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.val Q.valᵀ, orth_right, Matrix.one_mul]

theorem polar_continuous (q : ℝ) :
    Continuous fun M : Weighted q => polar M.val := by
  have hs : Continuous fun M : Weighted q => CFC.sqrt (M.valᵀ * M.val) :=
    (CFC.continuousOn_sqrt (A := Mat)).comp_continuous
      (continuous_subtype_val.matrix_transpose.mul continuous_subtype_val)
      (fun M => gram_nonneg M.val)
  apply continuous_subtype_val.mul
  apply continuous_iff_continuousAt.mpr
  intro M
  have hi : ContinuousAt Inv.inv (CFC.sqrt (M.valᵀ * M.val)) := by
    apply continuousAt_matrix_inv
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (det_unit_sqrt M.property.1).ne_zero
  exact hi.comp_of_eq hs.continuousAt rfl

theorem deform_continuous (hq : 1 / 3 < q) :
    Continuous fun x : I × Weighted q => deform x.1 x.2.val := by
  apply ((polar_continuous q).comp continuous_snd).mul
  apply (CFC.continuousOn_sqrt (A := Mat)).comp_continuous
    (f := fun x : I × Weighted q =>
      (1 - x.1.val) • (x.2.valᵀ * x.2.val) + x.1.val • (1 : Mat))
  · have ht : Continuous (fun x : I × Weighted q => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hm : Continuous (fun x : I × Weighted q => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul (hm.matrix_transpose.mul hm)).add
      (ht.smul continuous_const)
  · intro x
    exact (x.2.property.segment hq x.1.property).1.posSemidef.nonneg

/-- Retraction onto weighted regular tetrahedra. -/
def polarMap (q : ℝ) : C(Weighted q, Orth) :=
  ⟨fun M => ⟨polar M.val, polar_mem M.property.1⟩, (polar_continuous q).subtype_mk _⟩

theorem regular_mem (hq : 1 / 3 < q) (Q : Orth) :
    Admissible q (Q.valᵀ * Q.val) := by
  rw [orth_left]
  exact admissible_one hq

/-- Inclusion of the regular tetrahedra. -/
def regularMap (hq : 1 / 3 < q) : C(Orth, Weighted q) :=
  ⟨fun Q => ⟨Q.val, regular_mem hq Q⟩, continuous_subtype_val.subtype_mk _⟩

/-- Strong deformation onto the regular tetrahedra. -/
def deformation (hq : 1 / 3 < q) : C(I × Weighted q, Weighted q) :=
  ⟨fun x => ⟨deform x.1 x.2.val, deform_mem x.2.property hq x.1⟩,
    (deform_continuous hq).subtype_mk _⟩

theorem deform_start (hq : 1 / 3 < q) (M : Weighted q) :
    deformation hq (0, M) = M := Subtype.ext (deform_zero M.property.1)

theorem deform_end (hq : 1 / 3 < q) (M : Weighted q) :
    deformation hq (1, M) = regularMap hq (polarMap q M) := Subtype.ext (deform_one M.val)

theorem deform_fixed (hq : 1 / 3 < q) (t : I) (Q : Orth) :
    deformation hq (t, regularMap hq Q) = regularMap hq Q :=
  Subtype.ext (deform_orthogonal t Q)

theorem polar_regular (hq : 1 / 3 < q) (Q : Orth) :
    polarMap q (regularMap hq Q) = Q := Subtype.ext (polar_orthogonal Q)

/-- Homotopy equivalence of the ordered weighted configurations with the orthogonal group. -/
def weightedEquiv (hq : 1 / 3 < q) : Weighted q ≃ₕ Orth where
  toFun := polarMap q
  invFun := regularMap hq
  left_inv := ContinuousMap.Homotopic.symm
    ⟨⟨deformation hq, deform_start hq, deform_end hq⟩⟩
  right_inv := by
    rw [show (polarMap q).comp (regularMap hq) = ContinuousMap.id _ from
      ContinuousMap.ext (polar_regular hq)]

end GHSpheres.Katz.Gram
