module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.MeasureConcentration.SphereFromGauss
public import TopComb.MeasureConcentration.Sphere

/-!
# Chapter 14: Concentration of Lipschitz functions on the sphere

J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.2 and 14.3, pp. 335 and 338.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}

private theorem finrank_n : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- The two inequalities of Lemma 14.3.1 in the form in which they are used. -/
private theorem half_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) :
    1 / 2 ≤ P.real {x | f x ≤ med P f} ∧ 1 / 2 ≤ P.real {x | med P f ≤ f x} := by
  obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
  have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := med P f)))
  have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := med P f)) hf)
  rw [probReal_univ] at h3 h4
  have h5 : {x | f x < med P f}ᶜ = {x | med P f ≤ f x} := by ext x; simp
  have h6 : {x | med P f < f x}ᶜ = {x | f x ≤ med P f} := by ext x; simp
  rw [h5] at h3
  rw [h6] at h4
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 14.3.2, Lévy's lemma** (p. 338), with the exponent that follows from the proof of
14.1.1. Let `f` be a function on `S^(n-1)`, `n ≥ 1`, with the Lipschitz constant `1`. Then
`P[f > med(f) + t] ≤ 2 e^(-t² n / 4)` and `P[f < med(f) - t] ≤ 2 e^(-t² n / 4)` for all `t ≥ 0`. -/
theorem theorem_14_3_2 (hn : 1 ≤ n) (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f + t < f x} ≤
          2 * Real.exp (-t ^ 2 * n / 4) ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | f x < med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f - t} ≤
          2 * Real.exp (-t ^ 2 * n / 4) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    hf.continuous.measurable
  have h3 := uniformSphereMeasure_add_le hf h1 ht
  have h4 := uniformSphereMeasure_le_sub hf h2 ht
  rw [finrank_n, NNReal.coe_one, one_pow, mul_one] at h3 h4
  exact ⟨(measureReal_mono fun x hx => le_of_lt (show _ < f x from hx)).trans h3,
    (measureReal_mono fun x hx => le_of_lt (show f x < _ from hx)).trans h4⟩

/-- **The example after Lévy's lemma** (p. 338). On `99` percent of the sphere `S^(n-1)` a function
with the Lipschitz constant `1` differs from its median by at most `5 / √n`. -/
theorem page_338_percent (hn : 1 ≤ n) (hf : LipschitzWith 1 f) :
    99 / 100 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | |f x - med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f| ≤ 5 / √n} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hm := hf.continuous.measurable
  obtain ⟨h1, h2⟩ := half_le P hm
  have h3 := uniformSphereMeasure_le_abs_sub hf h1 h2 (t := 5 / √n) (by positivity)
  rw [finrank_n, NNReal.coe_one, one_pow, mul_one, div_pow, Real.sq_sqrt hn0.le] at h3
  have h4 : -(5 ^ 2 / (n : ℝ)) * n / 4 = -(25 / 4) := by
    field_simp
    norm_num
  rw [h4] at h3
  have h5 : (400 : ℝ) ≤ Real.exp (25 / 4) := by
    have h6 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 16 : ℝ)) 100
    rw [← Real.exp_nat_mul, show ((100 : ℕ) : ℝ) * (1 / 16) = 25 / 4 by norm_num] at h6
    exact le_trans (by norm_num) h6
  have h6 : Real.exp (-(25 / 4)) ≤ 1 / 400 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h5
  have h7 := measureReal_compl (μ := P) (s := {x | |f x - med P f| ≤ 5 / √n}) (measurableSet_le
    (continuous_abs.measurable.comp (hm.sub_const (med P f))) (measurable_const (a := 5 / √n)))
  rw [probReal_univ] at h7
  have h8 : P.real {x | |f x - med P f| ≤ 5 / √n}ᶜ ≤ P.real {x | 5 / √n ≤ |f x - med P f|} :=
    measureReal_mono fun x hx => (not_le.1 (show ¬|f x - med P f| ≤ 5 / √n from hx)).le
  linarith

/-- **Proposition 14.3.3** (p. 338). A function `f` on `S^(n-1)`, `n ≥ 1`, with the Lipschitz
constant `1` satisfies `|med(f) - E[f]| ≤ 12 n^(-1/2)`. The left side is at most `4 √(π / n)`. -/
theorem proposition_14_3_3 (hn : 1 ≤ n) (hf : LipschitzWith 1 f) :
    |med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) f -
        ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))| ≤ 4 * √(Real.pi / n) ∧
      4 * √(Real.pi / n) ≤ 12 / √n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    hf.continuous.measurable
  constructor
  · have h3 := abs_integral_uniformSphereMeasure_sub_le hf h1 h2
    rwa [finrank_n, NNReal.coe_one, mul_one, abs_sub_comm] at h3
  · have h3 : √Real.pi ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
    rw [Real.sqrt_div Real.pi_pos.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- **Concentration on the sphere from the Gaussian measure** (p. 335). A function `f` on `S^(n-1)`,
`n ≥ 1`, with the Lipschitz constant `1` satisfies `P[|f - E[f]| ≥ t] ≤ 2 e^(-t² n / 12)` for all
`t ≥ 0`. -/
theorem page_335_sphere (hn : 1 ≤ n) (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | t ≤ |f x - ∫ y, f y ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))|} ≤
      2 * Real.exp (-t ^ 2 * n / 12) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := uniformSphereMeasure_le_abs_sub_integral hf ht
  rwa [finrank_n, NNReal.coe_one, one_pow, mul_one] at h

end LecturesOnDiscreteGeometry
