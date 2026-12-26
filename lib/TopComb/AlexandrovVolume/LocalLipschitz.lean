module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff measure and maps that do not decrease small distances much

Let `f` be a map between metric spaces such that `dist x y ≤ K * dist (f x) (f y)` whenever the
images `f x` and `f y` are close to each other. Then the `d`-dimensional Hausdorff measure of a set
is at most `K ^ d` times that of its image (`hausdorffMeasure_le_of_locally_antilipschitz`). Only
coverings by sets of small diameter enter the definition of the Hausdorff measure, so that the
statement holds for every set `s`; neither separability of `s` nor measurability of the image is
needed. The same is stated for the Hausdorff measure normalized by the unit cube.
-/

@[expose] public section

open Set MeasureTheory Measure Metric
open scoped ENNReal NNReal

namespace TopComb.AlexandrovVolume

section EMetric

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {K : ℝ≥0} {δ : ℝ≥0∞}

/-- **Comparison of Hausdorff measures by a local estimate.** If `edist x y ≤ K * edist (f x) (f y)`
for all points of `s` whose images have distance less than `δ`, then the Hausdorff measure of `s` is
at most `K ^ d` times the Hausdorff measure of the image of `s`. -/
theorem hausdorffMeasure_le_of_locally_antilipschitz {d : ℝ} (hd : 0 ≤ d)
    (hK : K ≠ 0) (hδ : 0 < δ)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) < δ → edist x y ≤ K * edist (f x) (f y)) :
    μH[d] s ≤ (K : ℝ≥0∞) ^ d * μH[d] (f '' s) := by
  have hK0 : (K : ℝ≥0∞) ^ d ≠ 0 := by simp [hK]
  have hK' : (K : ℝ≥0∞) ^ d ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top
  obtain ⟨δ', hδ', hlt⟩ := exists_between hδ
  rw [hausdorffMeasure_apply d s, hausdorffMeasure_apply d (f '' s)]
  refine iSup₂_le fun r hr => ?_
  have hr' : 0 < min δ' (r / K) := lt_min hδ' (ENNReal.div_pos hr.ne' ENNReal.coe_ne_top)
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (min δ' (r / K)) hr') _)
  simp only [ENNReal.mul_iInf_of_ne hK0 hK']
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun htr => ?_
  have hdiam (n : ℕ) : ediam (s ∩ f ⁻¹' t n) ≤ K * ediam (t n) := by
    refine ediam_le fun x hx y hy => ?_
    have h1 : edist (f x) (f y) ≤ ediam (t n) := edist_le_ediam_of_mem hx.2 hy.2
    have h2 := (h1.trans ((htr n).trans (min_le_left _ _))).trans_lt hlt
    exact (h x hx.1 y hy.1 h2).trans (mul_le_mul_right h1 _)
  refine iInf₂_le_of_le (fun n => s ∩ f ⁻¹' t n) (fun x hx => ?_) (iInf_le_of_le (fun n => ?_) ?_)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (ht (mem_image_of_mem f hx))
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  · exact (hdiam n).trans ((mul_le_mul_right ((htr n).trans (min_le_right _ _)) _).trans
      ENNReal.mul_div_le)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => iSup_le fun hne => ?_
    have hne' : (t n).Nonempty := hne.elim fun x hx => ⟨f x, hx.2⟩
    rw [ciSup_pos hne', ← ENNReal.mul_rpow_of_nonneg _ _ hd]
    exact ENNReal.rpow_le_rpow (hdiam n) hd

/-- Comparison of Hausdorff measures by a local estimate, for the measure normalized by the unit
cube. -/
theorem euclideanHausdorffMeasure_le_of_locally_antilipschitz (n : ℕ)
    (hK : K ≠ 0) (hδ : 0 < δ)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) < δ → edist x y ≤ K * edist (f x) (f y)) :
    μHE[n] s ≤ (K : ℝ≥0∞) ^ n * μHE[n] (f '' s) := by
  have := hausdorffMeasure_le_of_locally_antilipschitz (Nat.cast_nonneg n) hK hδ h
  rw [ENNReal.rpow_natCast] at this
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ _ := mul_le_mul_right this _
    _ = _ := by ring

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Hausdorff dimension of a set is at most that of its image under a map with
`edist x y ≤ K * edist (f x) (f y)` for close images. -/
theorem dimH_le_of_locally_antilipschitz (hK : K ≠ 0) (hδ : 0 < δ)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) < δ → edist x y ≤ K * edist (f x) (f y)) :
    dimH s ≤ dimH (f '' s) := by
  borelize X Y
  refine dimH_le fun d hd => le_dimH_of_hausdorffMeasure_eq_top ?_
  have := hausdorffMeasure_le_of_locally_antilipschitz d.coe_nonneg hK hδ h
  rw [hd, top_le_iff] at this
  exact (ENNReal.mul_eq_top.1 this).elim (fun h => h.2) fun h =>
    absurd h.1 (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg ENNReal.coe_ne_top)

/-- The Hausdorff measure normalized by the unit cube is `0` on points, in positive dimension. -/
theorem nullSingletonClass_euclideanHausdorffMeasure {n : ℕ} (hn : n ≠ 0) :
    NullSingletonClass (μHE[n] : Measure X) := by
  have := nullSingletonClass_hausdorff X (d := n) (by positivity)
  refine ⟨fun x => ?_⟩
  rw [euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

end EMetric

section Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {t : Set Y} {K δ : ℝ}

/-- Comparison of Hausdorff measures by a local estimate, with real distances: a map from `s` to `t`
with `dist x y ≤ K * dist (f x) (f y)` for close images. -/
theorem euclideanHausdorffMeasure_le_of_locally_dist_le (n : ℕ) (hK : 0 < K) (hδ : 0 < δ)
    (hst : MapsTo f s t)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) < δ → dist x y ≤ K * dist (f x) (f y)) :
    μHE[n] s ≤ ENNReal.ofReal (K ^ n) * μHE[n] t := by
  have := euclideanHausdorffMeasure_le_of_locally_antilipschitz (K := K.toNNReal) (f := f) (s := s)
    n (Real.toNNReal_pos.2 hK).ne' (ENNReal.ofReal_pos.2 hδ) fun x hx y hy hxy => by
      rw [edist_dist, edist_dist] at *
      rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul hK.le]
      exact ENNReal.ofReal_le_ofReal (h x hx y hy ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hxy))
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_pow hK.le] at this
  exact this.trans (mul_le_mul_right (measure_mono hst.image_subset) _)

end Metric

end TopComb.AlexandrovVolume
