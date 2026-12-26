module

public import TopComb.CenterTransversal.Overview

/-!
# Section 13: center transversals

A. Björner, *Topological methods*, p. 1865: the theorem of Živaljević and Vrećica (1990), which
contains the ham sandwich theorem for measures (`k = d`) and the theorem of Rado (`k = 1`, see
`TopologicalMethods.section_13_center_transversal_one` and `TopologicalMethods.section_13_rado`).

A closed halfspace in `ℝᵈ` is a set `{y | a ≤ ⟪u, y⟫}` with `u ≠ 0`. The dimension of an affine
subspace is the dimension of its direction; the subspace is not empty.
-/

public section

open MeasureTheory Module Set TopComb
open scoped ENNReal

namespace TopologicalMethods

variable {d k : ℕ}

/-- **Section 13, the theorem of Živaljević and Vrećica** (p. 1865): let `μ₁, …, μ_k` be probability
measures on the Borel sets of `ℝᵈ`, `1 ≤ k ≤ d`. There is a `(k - 1)`-dimensional affine subspace
`A` such that every closed halfspace `H` that contains `A` satisfies `μᵢ(H) ≥ 1/(d - k + 2)` for
`i = 1, …, k`. -/
theorem section_13_center_transversal (hk : 1 ≤ k) (hkd : k ≤ d)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ finrank ℝ A.direction = k - 1 ∧
        ∀ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 →
        (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ {y | a ≤ inner ℝ u y} →
          ∀ i, 1 / ((d : ℝ) - k + 2) ≤ (μ i).real {y | a ≤ inner ℝ u y} := by
  obtain ⟨A, hne, hA, h⟩ := CenterTransversal.exists_affineSubspace (r := k - 1) (m := d - k + 1)
    (by rw [finrank_euclideanSpace_fin]; omega) (by rw [Fintype.card_fin]; omega) μ
  refine ⟨A, hne, hA, fun u a _ hu i => ?_⟩
  have h1 := h i (innerSL ℝ u) a hu
  rw [measure_univ, ← ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)] at h1
  have h2 : (1 / (((d - k + 1 : ℕ) : ℝ≥0∞) + 1)).toReal = 1 / ((d : ℝ) - k + 2) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast]
    push_cast [Nat.cast_sub hkd]
    rw [ENNReal.toReal_one]
    ring_nf
  exact h2 ▸ h1

/-- **Section 13, the case of `k ≤ d` sets** (p. 1865): let `E₁, …, E_k` be sets in `ℝᵈ` of finite
measure, `1 ≤ k ≤ d`. There is a `(k - 1)`-dimensional affine subspace `A` such that every closed
halfspace that contains `A` contains at least the fraction `1/(d - k + 2)` of each `Eᵢ`. The sets
need not be measurable; their volume is the outer Lebesgue measure. -/
theorem section_13_center_transversal_sets (hk : 1 ≤ k) (hkd : k ≤ d)
    (E : Fin k → Set (EuclideanSpace ℝ (Fin d))) (hE : ∀ i, volume (E i) ≠ ∞) :
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ finrank ℝ A.direction = k - 1 ∧
        ∀ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 →
        (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ {y | a ≤ inner ℝ u y} →
          ∀ i, volume (E i) / ((d - k : ℕ) + 2) ≤ volume (E i ∩ {y | a ≤ inner ℝ u y}) := by
  have (i : Fin k) : IsFiniteMeasure (volume.restrict (E i)) := isFiniteMeasure_restrict.2 (hE i)
  obtain ⟨A, hne, hA, h⟩ := CenterTransversal.exists_affineSubspace (r := k - 1) (m := d - k + 1)
    (by rw [finrank_euclideanSpace_fin]; omega) (by rw [Fintype.card_fin]; omega)
    fun i => volume.restrict (E i)
  refine ⟨A, hne, hA, fun u a _ hu i => ?_⟩
  have h1 := h i (innerSL ℝ u) a hu
  rwa [Measure.restrict_apply_univ, Measure.restrict_apply (measurableSet_le measurable_const
    (by fun_prop)), inter_comm, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at h1

/-- **Section 13, the ham sandwich theorem for measures** (p. 1865), the case `k = d` of the theorem
of Živaljević and Vrećica: for `d ≥ 1` probability measures on the Borel sets of `ℝᵈ` there is an
affine hyperplane such that both closed halfspaces bounded by it have measure at least `1/2` for
each of the measures. -/
theorem section_13_ham_sandwich_measures (hd : 1 ≤ d)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ a : ℝ, ∀ i,
      1 / 2 ≤ μ i {y | a ≤ inner ℝ u y} ∧ 1 / 2 ≤ μ i {y | inner ℝ u y ≤ a} := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨φ, hφ, a, h⟩ := CenterTransversal.exists_hyperplane_half_le (by simp) μ
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).surjective φ
  refine ⟨u, fun h0 => hφ (by rw [h0, map_zero]), a, fun i => ?_⟩
  simpa [measure_univ] using h i

end TopologicalMethods
