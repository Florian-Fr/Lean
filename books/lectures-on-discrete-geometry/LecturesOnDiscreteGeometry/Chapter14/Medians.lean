module

public import TauCeti.Probability.Quantile.Median

/-!
# Chapter 14: The median

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3, pp. 337–338.
-/

@[expose] public section

open MeasureTheory

namespace LecturesOnDiscreteGeometry

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The median of `f` with respect to the probability measure `P` (p. 337): the supremum of the
numbers `t` with `P[f ≤ t] ≤ 1/2`. -/
noncomputable def med (P : Measure Ω) (f : Ω → ℝ) : ℝ :=
  sSup {t | P.real {ω | f ω ≤ t} ≤ 1 / 2}

/-- The median is the upper quantile of the distribution of `f` at the level `1/2`. -/
private theorem med_eq (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    med P f = (P.map f).upperQuantile 2⁻¹ := by
  have h1 : ∀ t, P.real {ω | f ω ≤ t} = ProbabilityTheory.cdf (P.map f) t := fun t => by
    rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]
    rfl
  have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
  have h2 : (2⁻¹ : ℝ) < 1 := by norm_num
  have hle : ∀ t < (P.map f).upperQuantile 2⁻¹, P.real {ω | f ω ≤ t} ≤ 1 / 2 := fun t ht => by
    rw [h1, one_div]
    by_contra! h
    exact absurd (Measure.upperQuantile_le_of_lt_cdf _ h0 h) (not_le.2 ht)
  refine IsLUB.csSup_eq ⟨fun t ht => ?_, fun b hb => ?_⟩ ⟨_, hle _ (sub_one_lt _)⟩
  · by_contra! h
    have h3 := Measure.lt_cdf_of_upperQuantile_lt _ h2 h
    rw [← h1, ← one_div] at h3
    exact absurd ht (not_le.2 h3)
  · by_contra! h
    obtain ⟨t, ht, ht'⟩ := exists_between h
    exact absurd (hb (hle t ht')) (not_le.2 ht)

/-- **Lemma 14.3.1** (p. 337). For a measurable function `f` on a space with a probability measure
`P` one has `P[f < med(f)] ≤ 1/2` and `P[f > med(f)] ≤ 1/2`. -/
theorem lemma_14_3_1 (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    P.real {ω | f ω < med P f} ≤ 1 / 2 ∧ P.real {ω | med P f < f ω} ≤ 1 / 2 := by
  rw [med_eq P hf]
  constructor
  · have h := Measure.measureReal_Iio_upperQuantile_le (P.map f) (t := 2⁻¹) (by norm_num)
    rw [map_measureReal_apply hf measurableSet_Iio] at h
    rw [one_div]
    exact h
  · have h := (Measure.isMedian_iff.1 (Measure.isMedian_upperQuantile_half (P.map f))).1
    have h1 := measureReal_compl (μ := P.map f)
      (measurableSet_Iic (a := (P.map f).upperQuantile 2⁻¹))
    rw [Set.compl_Iic, map_measureReal_apply hf measurableSet_Ioi, probReal_univ] at h1
    change P.real (f ⁻¹' Set.Ioi _) ≤ _
    rw [h1]
    linarith

end LecturesOnDiscreteGeometry
