module

public import GHSpheres.KatzGram
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases

public section

/-!
# The orthogonal action permuting a regular tetrahedron

For Remark 5.7 of arXiv:2301.00246, the columns obtained by adjoining a constant
coordinate to the four reference vertices give a Hadamard matrix. In this basis
the permutation action fixes the first coordinate. Its three-dimensional block
is the symmetry group of the tetrahedron, with determinant the permutation sign.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Matrix

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Big" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Perm" => Equiv.Perm (Fin 4)
local notation "O₃" => orthogonalGroup (Fin 3) ℝ
local notation "SO₃" => specialOrthogonalGroup (Fin 3) ℝ

private def had : Big := of fun i j => Fin.cases (1 / 2) (fun r => p j r / 2) i

private theorem had_left : hadᵀ * had = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have h := pairing_one i j
  rw [pairing, one_mulVec, dotProduct, Fin.sum_univ_three] at h
  simp only [had, transpose_apply, of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.sum_univ_three, Matrix.one_apply]
  split_ifs with hj <;> simp [hj] at h ⊢ <;> linarith

private theorem had_right : had * hadᵀ = 1 := mul_eq_one_comm.mp had_left

private def big (e : Perm) : Big := had.submatrix id e * hadᵀ

private theorem big_mul_had (e : Perm) : big e * had = had.submatrix id e := by
  rw [big, Matrix.mul_assoc, had_left, Matrix.mul_one]

private theorem big_mul (e f : Perm) : big (e * f) = big e * big f := by
  have h : big e * had.submatrix id f = had.submatrix id (e * f) := by
    ext i j
    exact congrArg (fun M : Big => M i (f j)) (big_mul_had e)
  rw [show big f = had.submatrix id f * hadᵀ from rfl, ← Matrix.mul_assoc, h]
  rfl

private theorem big_left (e : Perm) : (big e)ᵀ * big e = 1 := by
  have h : (had.submatrix id e)ᵀ * had.submatrix id e = 1 := by
    ext i j
    change (hadᵀ * had) (e i) (e j) = _
    simp [had_left, Matrix.one_apply]
  rw [big, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ hadᵀ,
    h, Matrix.one_mul, had_right]

private theorem big_row (e : Perm) (j : Fin 4) : big e 0 j = (1 : Big) 0 j := by
  rw [big, ← had_right, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem big_col (e : Perm) (i : Fin 3) : big e i.succ 0 = 0 := by
  have h := congrArg (fun M : Big => M i.succ 0) (mul_eq_one_comm.mp (big_left e))
  simp only [Matrix.mul_apply, transpose_apply, big_row, Matrix.one_apply, Fin.succ_ne_zero] at h
  simpa using h

private def rot (e : Perm) : Mat := (big e).submatrix Fin.succ Fin.succ

private theorem rot_left (e : Perm) : (rot e)ᵀ * rot e = 1 := by
  ext i j
  have h := congrArg (fun M : Big => M i.succ j.succ) (big_left e)
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
  simp only [transpose_apply, big_row, Matrix.one_apply,
    (Fin.succ_ne_zero _).symm, ↓reduceIte, zero_mul, zero_add, Fin.succ_inj] at h
  rw [Matrix.one_apply]
  exact h

private theorem rot_mul (e f : Perm) : rot (e * f) = rot e * rot f := by
  ext i j
  unfold rot
  rw [big_mul, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    big_col, zero_mul, zero_add]
  rfl

/-- Orthogonal realization of the four-letter permutation group. -/
def symmetries : Perm →* O₃ where
  toFun e := ⟨rot e, (mem_orthogonalGroup_iff' _ _).mpr (rot_left e)⟩
  map_one' := by
    apply Subtype.ext
    change rot 1 = 1
    have he : big 1 = 1 := had_right
    ext i j
    simp [rot, he, Matrix.one_apply]
  map_mul' e f := Subtype.ext (rot_mul e f)

/-- A permutation of the vertices acts on the columns as specified. -/
theorem symmetries_mulVec (e : Perm) (i : Fin 4) :
    (symmetries e).val *ᵥ p i = p (e i) := by
  ext j
  have h := congrArg (fun M : Big => M j.succ i) (big_mul_had e)
  rw [Matrix.mul_apply, Fin.sum_univ_succ, big_col, zero_mul, zero_add] at h
  simp only [Matrix.submatrix_apply, id_eq, had, of_apply, Fin.cases_succ, ← mul_div_assoc,
    ← Finset.sum_div] at h
  exact (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp h

private theorem det_had_ne : had.det ≠ 0 := by
  have h := congrArg det had_left
  rw [det_mul, det_transpose, det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem rot_det (e : Perm) : (rot e).det = (big e).det := by
  rw [det_succ_row_zero (big e), Finset.sum_eq_single 0]
  · simp [big_row, rot]
  · intro j _ hj
    rw [big_row, Matrix.one_apply_ne hj.symm, mul_zero, zero_mul]
  · simp

/-- A tetrahedral symmetry preserves orientation exactly for even permutations. -/
theorem symmetries_det (e : Perm) :
    (symmetries e).val.det = ((Equiv.Perm.sign e : ℤ) : ℝ) := by
  change (rot e).det = _
  rw [rot_det]
  apply mul_right_cancel₀ det_had_ne
  rw [← det_mul, big_mul_had, det_permute']

theorem symmetries_injective : Function.Injective symmetries := by
  intro e f he
  apply Equiv.ext
  intro i
  have h := symmetries_mulVec e i
  rw [he, symmetries_mulVec] at h
  by_contra hne
  have h₂ := pairing_one (e i) (e i)
  have h₃ := pairing_one (e i) (f i)
  simp [pairing, hne, h] at h₂ h₃
  linarith

/-- The alternating subgroup acts by the twelve rotations of the tetrahedron. -/
def rotations : alternatingGroup (Fin 4) →* SO₃ where
  toFun e := ⟨(symmetries e).val, mem_specialOrthogonalGroup_iff.mpr
    ⟨(symmetries e).property, by
      rw [symmetries_det, Equiv.Perm.mem_alternatingGroup.mp e.property]
      simp⟩⟩
  map_one' := Subtype.ext (congrArg (fun a : O₃ => a.val) (map_one symmetries))
  map_mul' e f := Subtype.ext (congrArg (fun a : O₃ => a.val) (map_mul symmetries e.val f.val))

theorem rotations_val (e : alternatingGroup (Fin 4)) :
    (rotations e).val = (symmetries e).val := by rfl

theorem rotations_injective : Function.Injective rotations := by
  intro e f h
  exact Subtype.ext (symmetries_injective (Subtype.ext (congrArg (fun a : SO₃ => a.val) h)))

end GHSpheres.Katz.Gram
