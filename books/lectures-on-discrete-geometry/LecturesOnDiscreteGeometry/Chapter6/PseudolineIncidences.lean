module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Incidences.Curves

/-!
# Chapter 6: Incidences of points and pseudolines

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, p. 132.
-/

public section

open Finset

namespace LecturesOnDiscreteGeometry

open scoped Classical in
/-- **The theorem of Szemerédi and Trotter for pseudolines** (p. 132). Let `γ_1, …, γ_n` be
injective continuous curves in the plane, any two of which have at most one common point. Then there
are at most `2^(5/3) (m n)^(2/3) + 4 m + n` incidences between the curves and `m` points. -/
theorem page_132_pseudoline_incidences {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ k, Continuous (γ k)) (hi : ∀ k, Function.Injective (γ k))
    (hγ : ∀ k l, k ≠ l → (Set.range (γ k) ∩ Set.range (γ l)).Subsingleton)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (#{q ∈ P ×ˢ (univ : Finset (Fin n)) | q.1 ∈ Set.range (γ q.2)} : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (#P * n : ℝ) ^ (2 / 3 : ℝ) + 4 * #P + n := by
  let h : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have h1 := TopComb.Incidences.card_incidences_curves_le (P := P) (hγ := hi) h hc hγ
  rw [Fintype.card_fin] at h1
  refine le_of_eq_of_le ?_ h1
  norm_cast
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun k _ => (card_filter _ _).symm

end LecturesOnDiscreteGeometry
