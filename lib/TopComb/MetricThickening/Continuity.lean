module

public import TopComb.MetricThickening.Metric
public import TopComb.MetricThickening.Control

@[expose] public section

/-!
# Continuous integration of bounded continuous functions

For a bounded continuous real function, its linear extension to finite probability
laws is continuous in the first Wasserstein metric. The proof uses linear control
around the finitely many atoms of the limiting law and an almost optimal coupling.
This is the continuity assertion of §2.3 of arXiv:2106.14677.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.FiniteProbability

variable {X : Type*} [MetricSpace X]

/-- An approximate Lipschitz estimate passes to integration against a finite coupling. -/
theorem Coupling.abs_linearExt_sub_le {μ ν : FiniteProbability X} (π : Coupling μ ν)
    {f : X → ℝ} {a K : ℝ}
    (h : ∀ x ∈ μ.weights.support, ∀ y ∈ ν.weights.support,
      |f x - f y| ≤ a + K * dist x y) :
    |linearExt f μ - linearExt f ν| ≤ a + K * π.cost := by
  rw [← π.sum_fst f, ← π.sum_snd f, ← Finsupp.sum_sub]
  calc
    |π.weights.sum (fun p t => t * f p.1 - t * f p.2)| ≤
        ∑ p ∈ π.weights.support, |π.weights p * f p.1 - π.weights p * f p.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ π.weights.support, π.weights p * (a + K * dist p.1 p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_product.mp (π.support_subset hp)
      rw [← mul_sub, abs_mul, abs_of_nonneg (π.nonneg p)]
      exact mul_le_mul_of_nonneg_left (h p.1 hp'.1 p.2 hp'.2) (π.nonneg p)
    _ = a + K * π.cost := by
      have htotal : ∑ p ∈ π.weights.support, π.weights p = 1 := π.total
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htotal, one_mul]
      congr 1
      unfold Coupling.cost Finsupp.sum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring

/-- Bounded continuous functions extend continuously to finite probability laws. -/
theorem continuous_linearExt {f : X → ℝ} (hf : Continuous f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) : Continuous (linearExt f) := by
  classical
  obtain ⟨C, hC⟩ := hb
  have hC' (x : X) : |f x| ≤ |C| := (hC x).trans (le_abs_self C)
  apply Metric.continuous_iff.mpr
  intro μ ε hε
  obtain ⟨K, hK, hcontrol⟩ := exists_linear_control hf (abs_nonneg C) hC'
    μ.weights.support (half_pos hε)
  let η := ε / (2 * (K + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  refine ⟨η, hη, ?_⟩
  intro ν hν
  have hdist : wasserstein1 μ ν < η := by
    simpa only [← dist_eq_wasserstein1, dist_comm] using hν
  obtain ⟨π, hπ⟩ := exists_cost_lt hdist
  have hbound := π.abs_linearExt_sub_le (fun x hx y _ => hcontrol x hx y)
  have hKη : K * η < ε / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have hηeq : 2 * (K + 1) * η = ε := by
      dsimp [η]
      exact mul_div_cancel₀ _ (by positivity)
    nlinarith
  have hnear : |linearExt f μ - linearExt f ν| < ε := by
    have hmul := mul_le_mul_of_nonneg_left hπ.le hK
    linarith
  simpa only [Real.dist_eq, abs_sub_comm] using hnear

end TopComb.FiniteProbability

namespace TopComb.MetricThickening

variable {X : Type*} [MetricSpace X] {δ : ℝ}

/-- The linear extension of a bounded continuous real function is continuous (§2.3 of
arXiv:2106.14677). -/
theorem continuous_linearExt {f : X → ℝ} (hf : Continuous f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) : Continuous (linearExt (δ := δ) f) :=
  (FiniteProbability.continuous_linearExt hf hb).comp isometry_toFiniteProbability.continuous

end TopComb.MetricThickening
