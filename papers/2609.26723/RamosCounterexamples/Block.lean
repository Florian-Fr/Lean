module

public import TopComb.MassPartition.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic

/-!
# Extending covariance forms by an identity block

The covariance matrices `diag(I_{m−1}, A_i)` and the centers of the proof of Lemma 3.2 of
arXiv:2609.26723.
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition

open Matrix

variable {k r : ℕ}

/-- Add an identity block in the first `k` coordinates. -/
def extendCovariance (k : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (k + r)) (Fin (k + r)) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 A).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem extendCovariance_pairing (A : Matrix (Fin r) (Fin r) ℝ)
    (u v : Fin (k + r) → ℝ) :
    u ⬝ᵥ extendCovariance k A *ᵥ v =
      (fun i : Fin k => u (Fin.castAdd r i)) ⬝ᵥ (fun i => v (Fin.castAdd r i)) +
      (fun i : Fin r => u (Fin.natAdd k i)) ⬝ᵥ
        A *ᵥ (fun i => v (Fin.natAdd k i)) := by
  rw [extendCovariance, Matrix.submatrix_mulVec_equiv,
    dotProduct_comp_equiv_symm, Matrix.fromBlocks_mulVec]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rfl

theorem extendCovariance_posDef {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    (extendCovariance k A).PosDef := by
  have hH : (extendCovariance k A).IsHermitian :=
    (Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one
      (by simp : (0 : Matrix (Fin k) (Fin r) ℝ)ᴴ = 0) hA.isHermitian).submatrix _
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hH
  intro x hx
  simp only [star_trivial, extendCovariance_pairing]
  let xl : Fin k → ℝ := fun i => x (Fin.castAdd r i)
  let xr : Fin r → ℝ := fun i => x (Fin.natAdd k i)
  change 0 < xl ⬝ᵥ xl + xr ⬝ᵥ A *ᵥ xr
  have hl : 0 ≤ xl ⬝ᵥ xl := by simpa using dotProduct_star_self_nonneg xl
  have hr : 0 ≤ xr ⬝ᵥ A *ᵥ xr := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg xr
  by_cases hrz : xr = 0
  · have hlz : xl ≠ 0 := by
      intro hz
      apply hx
      ext i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j => exact congrFun hz j
      | inr j => exact congrFun hrz j
    have hp : 0 < xl ⬝ᵥ xl := by simpa using dotProduct_star_self_pos_iff.mpr hlz
    linarith
  · have hp : 0 < xr ⬝ᵥ A *ᵥ xr := by simpa using hA.dotProduct_mulVec_pos hrz
    linarith

/-- The first `k` standard basis vectors and the origin, in dimension `k+r`. -/
def independentCenters (k r : ℕ) : Fin (k + 1) → E (k + r) :=
  Fin.lastCases 0 (fun i => EuclideanSpace.single (Fin.castAdd r i) 1)

@[simp] theorem independentCenters_last : independentCenters k r (Fin.last k) = 0 := by
  simp [independentCenters]

@[simp] theorem independentCenters_castSucc (i : Fin k) :
    independentCenters k r i.castSucc = EuclideanSpace.single (Fin.castAdd r i) 1 := by
  simp [independentCenters]

/-- A normal orthogonal to all center differences vanishes on the identity block. -/
theorem independentCenters_normal {u : E (k + r)} {a : ℝ}
    (h : ∀ i, a = inner ℝ u (independentCenters k r i)) :
    a = 0 ∧ ∀ i : Fin k, u (Fin.castAdd r i) = 0 := by
  have ha : a = 0 := by simpa using h (Fin.last k)
  refine ⟨ha, fun i => ?_⟩
  have hi := h i.castSucc
  simpa [ha, EuclideanSpace.inner_single_right] using hi.symm

/-- A nonzero normal vanishing on the first block remains nonzero on the second. -/
theorem secondBlock_ne_zero {u : E (k + r)} (hu : u ≠ 0)
    (hzero : ∀ i : Fin k, u (Fin.castAdd r i) = 0) :
    (fun i : Fin r => u (Fin.natAdd k i)) ≠ 0 := by
  intro h
  apply hu
  ext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => exact hzero j
  | inr j => exact congrFun h j

end RamosCounterexamples
