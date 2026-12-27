module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Chapter 1: The Farkas lemma

J. Matoušek, *Lectures on Discrete Geometry*, Lemma 1.2.5, pp. 7–8.
-/

public section

open Matrix TauCeti

namespace LecturesOnDiscreteGeometry

/-- **Lemma 1.2.5** (p. 7), the Farkas lemma in the form of Gordan. For every real `d × n` matrix
`A` exactly one of the following holds: the system `A x = 0` has a solution `x ≥ 0` with `x ≠ 0`, or
there is a vector `y ∈ ℝ^d` such that all entries of `yᵀ A` are negative. -/
theorem lemma_1_2_5 {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = 0)
      (∃ y : Fin d → ℝ, ∀ j, (y ᵥ* A) j < 0) := by
  have h0 : ∀ (y : Fin d → ℝ) j, (y ᵥ* A) j = y ⬝ᵥ A.col j := fun _ _ => rfl
  have h1 : (∃ y : Fin d → ℝ, ∀ j, (y ᵥ* A) j < 0) ↔
      ∃ y : Module.Dual ℝ (Fin d → ℝ), ∀ j, 0 < y (A.col j) := by
    refine ⟨fun ⟨y, hy⟩ => ⟨-dotProductEquiv ℝ (Fin d) y, fun j => ?_⟩, fun ⟨f, hf⟩ =>
      ⟨-(dotProductEquiv ℝ (Fin d)).symm f, fun j => ?_⟩⟩
    · rw [LinearMap.neg_apply, dotProductEquiv_apply_apply, ← h0]
      exact neg_pos.2 (hy j)
    · rw [h0, neg_dotProduct, ← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
      exact neg_neg_of_pos (hf j)
  have h2 := exists_forall_dual_pos_iff (K := ℝ) fun j => A.col j
  rw [h1, h2]
  have h3 : ∀ x : Fin n → ℝ, ∑ j, x j • A.col j = A *ᵥ x := fun x => by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  simp only [h3]
  by_cases h : ∀ x : Fin n → ℝ, 0 ≤ x → A *ᵥ x = 0 → x = 0
  · exact .inr ⟨h, fun ⟨x, h0, hx, h4⟩ => hx (h x h0 h4)⟩
  · push Not at h
    obtain ⟨x, h0, h4, hx⟩ := h
    exact .inl ⟨⟨x, h0, hx, h4⟩, fun h => hx (h x h0 h4)⟩

end LecturesOnDiscreteGeometry
