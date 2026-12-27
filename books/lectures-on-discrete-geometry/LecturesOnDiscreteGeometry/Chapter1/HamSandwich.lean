module

public import TopComb.CenterTransversal.Measures
public import TopComb.Convex.HyperplaneTransversal

/-!
# Chapter 1: The ham sandwich theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.4, p. 15.
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Theorem 1.4.3** (p. 15), the ham sandwich theorem, for `d ≥ 1`. Any `d` finite sets `A_1, …,
A_d` in `ℝ^d` are simultaneously bisected by a hyperplane `⟪a, x⟫ = b`: each of its two open
half-spaces contains at most `⌊|A_i| / 2⌋` points of `A_i`. -/
theorem theorem_1_4_3 (hd : 1 ≤ d) (A : Fin d → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i,
      #{x ∈ A i | b < ⟪a, x⟫} ≤ #(A i) / 2 ∧ #{x ∈ A i | ⟪a, x⟫ < b} ≤ #(A i) / 2 := by
  obtain ⟨a, b, ha, h⟩ := TopComb.Transversal.exists_bisecting_hyperplane hd A
  refine ⟨a, b, ha, fun i => ?_⟩
  simp only [Nat.le_div_iff_mul_le two_pos, mul_comm _ 2]
  convert h i

/-- **The ham sandwich theorem for measures** (p. 15), for `d ≥ 1`. For any `d` Borel probability
measures on `ℝ^d` there is a hyperplane `⟪a, x⟫ = b` such that both closed half-spaces bounded by it
have measure at least `1 / 2` for each of the measures. -/
theorem page_15_measures (hd : 1 ≤ d) (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i,
      1 / 2 ≤ μ i {x | b ≤ ⟪a, x⟫} ∧ 1 / 2 ≤ μ i {x | ⟪a, x⟫ ≤ b} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨φ, hφ, b, h⟩ := TopComb.CenterTransversal.exists_hyperplane_half_le (by simp) μ
  refine ⟨(InnerProductSpace.toDual ℝ _).symm φ, b, by simpa using hφ, fun i => ?_⟩
  simpa using h i

end LecturesOnDiscreteGeometry
