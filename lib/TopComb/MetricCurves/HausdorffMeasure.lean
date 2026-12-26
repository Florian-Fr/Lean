module

public import TopComb.MetricCurves.SimpleCurves
public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.EMetricSpace.CurveLength
import TauCeti.Analysis.ConstantSpeed
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Tactic.Linarith

/-!
# Length and one-dimensional Hausdorff measure

The one-dimensional Hausdorff measure `μH[1]` is normalized such that the measure of the interval
`[0, 1]` is `1`.

## Main results

* `IsSimpleOn.eVariationOn_eq_hausdorffMeasure`: the length of a simple path on `[a, b]` is the
  measure of its image. A simple path is allowed to stop.
* `measurableSet_le_encard_fiber`, `measurableSet_encard_fiber_eq`: the sets of the points with at
  least `k`, and with exactly `k`, parameters are measurable.
* `eVariationOn_eq_tsum_mul_hausdorffMeasure`: the length of any path on `[a, b]` is
  `∑ k * μH[1] {x | x has k parameters}`, where `k` is a natural number or `∞`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.6.
-/

@[expose] public section

open Set Filter MeasureTheory Measure
open scoped Topology ENNReal NNReal

namespace TopComb.MetricCurves

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {γ : ℝ → X} {a b : ℝ}

/-- **The length of a simple curve is the Hausdorff measure of its image** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.6.2). The path may be constant on some
intervals, and the length may be infinite. -/
theorem IsSimpleOn.eVariationOn_eq_hausdorffMeasure (h : IsSimpleOn γ (Icc a b))
    (hγ : ContinuousOn γ (Icc a b)) : eVariationOn γ (Icc a b) = μH[1] (γ '' Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  obtain ⟨φ, δ, h1, h2, h3, h4, h5⟩ :=
    exists_neverLocallyConstantOn ordConnected_Icc (nonempty_Icc.2 hab) hγ
  have hr : IsReparam γ (Icc a b) δ (φ '' Icc a b) := ⟨φ, h1, h2, rfl, h3⟩
  have hi := h1.image_Icc_of_monotoneOn hab h2
  have hs := (hr.isSimpleOn_iff ordConnected_Icc).1 h
  have hinj := hs.injOn h5
  rw [hr.eVariationOn_eq, hr.image_eq]
  rw [hi] at h4 hinj ⊢
  exact h4.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Icc_self)

omit [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A point `y` has at least `k` parameters in `[a, b]` if and only if there are `k` disjoint
intervals with rational end points such that `y` has a parameter in each of them. -/
theorem le_encard_fiber_iff (γ : ℝ → X) (a b : ℝ) (y : X) (k : ℕ) :
    (k : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard ↔ ∃ F : Finset (ℚ × ℚ), F.card = k ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (Icc (p.1 : ℝ) p.2) (Icc (q.1 : ℝ) q.2)) ∧
      ∀ p ∈ F, y ∈ γ '' (Icc a b ∩ Icc (p.1 : ℝ) p.2) := by
  classical
  constructor
  · intro h
    obtain ⟨T, hT, hTk⟩ := exists_subset_encard_eq h
    have hTf : T.Finite := finite_of_encard_eq_coe hTk
    obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ s ∈ T, ∀ t ∈ T, s ≠ t → δ ≤ |s - t| := by
      have h1 := hTf.infsep_pos_iff_nontrivial
      by_cases hn : T.Nontrivial
      · exact ⟨T.infsep, h1.2 hn, fun s hs t ht hst => by
          rw [← Real.dist_eq]
          exact infsep_le_dist_of_mem hs ht hst⟩
      · exact ⟨1, one_pos, fun s hs t ht hst => (hst (not_nontrivial_iff.1 hn hs ht)).elim⟩
    have h1 (t : ℝ) : ∃ p : ℚ × ℚ, t - δ / 2 < p.1 ∧ (p.1 : ℝ) < t ∧ t < p.2 ∧
        (p.2 : ℝ) < t + δ / 2 := by
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
      exact ⟨(p, q), hp, hp', hq, hq'⟩
    choose f hf using h1
    have hdisj (s : ℝ) (hs : s ∈ T) (t : ℝ) (ht : t ∈ T) (hst : s ≠ t) :
        Disjoint (Icc ((f s).1 : ℝ) (f s).2) (Icc ((f t).1 : ℝ) (f t).2) := by
      refine disjoint_left.2 fun u hu hv => ?_
      have h2 := hsep s hs t ht hst
      have h3 : |s - t| < δ := by
        rw [abs_lt]
        constructor <;> linarith [hf s, hf t, (hf s).1, (hf s).2.2.2, (hf t).1, (hf t).2.2.2,
          hu.1, hu.2, hv.1, hv.2]
      exact absurd h2 (not_le.2 h3)
    have hmem (t : ℝ) : t ∈ Icc ((f t).1 : ℝ) (f t).2 := ⟨(hf t).2.1.le, (hf t).2.2.1.le⟩
    have hinj : InjOn f hTf.toFinset := fun s hs t ht e => by
      by_contra hst
      refine disjoint_left.1 (hdisj s (hTf.mem_toFinset.1 hs) t (hTf.mem_toFinset.1 ht) hst)
        (hmem s) ?_
      exact e ▸ hmem s
    refine ⟨hTf.toFinset.image f, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj]
      rw [hTf.encard_eq_coe_toFinset_card] at hTk
      exact_mod_cast hTk
    · simp only [Finset.mem_image, Finite.mem_toFinset]
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
      exact hdisj s hs t ht fun e => hst (by rw [e])
    · simp only [Finset.mem_image, Finite.mem_toFinset]
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, ⟨(hT hs).1, hmem s⟩, (hT hs).2⟩
  · rintro ⟨F, rfl, hF, hy⟩
    choose! t ht hty using hy
    have hinj : InjOn t F := fun p hp q hq e => by
      by_contra hpq
      exact disjoint_left.1 (hF p hp q hq hpq) (ht p hp).2 (e ▸ (ht q hq).2)
    rw [← encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(ht p hp).1, hty p hp⟩

/-- **The number of the parameters of a point is a measurable function** of the point. -/
theorem measurableSet_le_encard_fiber (hγ : ContinuousOn γ (Icc a b)) (k : ℕ) :
    MeasurableSet {y | (k : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard} := by
  have h : {y | (k : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard} =
      ⋃ F ∈ {F : Finset (ℚ × ℚ) | F.card = k ∧
        ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (Icc (p.1 : ℝ) p.2) (Icc (q.1 : ℝ) q.2)},
        ⋂ p ∈ F, γ '' (Icc a b ∩ Icc (p.1 : ℝ) p.2) := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, le_encard_fiber_iff, and_assoc]
  rw [h]
  refine MeasurableSet.biUnion (to_countable _) fun F _ => ?_
  refine MeasurableSet.biInter (to_countable _) fun p _ => ?_
  exact ((isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn
    (hγ.mono inter_subset_left)).measurableSet

theorem measurableSet_encard_fiber_eq (hγ : ContinuousOn γ (Icc a b)) (k : ℕ∞) :
    MeasurableSet {y | (Icc a b ∩ γ ⁻¹' {y}).encard = k} := by
  induction k with
  | top =>
    have : {y | (Icc a b ∩ γ ⁻¹' {y}).encard = ⊤} =
        ⋂ k : ℕ, {y | (k : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h k => h ▸ le_top, fun h => ENat.eq_top_iff_forall_ge.2 h⟩
    rw [this]
    exact .iInter fun k => measurableSet_le_encard_fiber hγ k
  | coe k =>
    have : {y | (Icc a b ∩ γ ⁻¹' {y}).encard = k} =
        {y | (k : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard} \
          {y | ((k + 1 : ℕ) : ℕ∞) ≤ (Icc a b ∩ γ ⁻¹' {y}).encard} := by
      ext y
      rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, not_le, Nat.cast_add_one]
      rw [ENat.lt_add_one_iff (ENat.natCast_ne_top k)]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [this]
    exact (measurableSet_le_encard_fiber hγ k).diff (measurableSet_le_encard_fiber hγ _)

/-- **Length and the number of parameters** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 2.6.4). For a path `γ` on `[a, b]` the length is the sum over
`k ∈ ℕ ∪ {∞}` of `k` times the one-dimensional Hausdorff measure of the set of the points that have
exactly `k` parameters. Here `∞ * 0 = 0`. -/
theorem eVariationOn_eq_tsum_mul_hausdorffMeasure (hγ : ContinuousOn γ (Icc a b)) :
    eVariationOn γ (Icc a b) =
      ∑' k : ℕ∞, (k : ℝ≥0∞) * μH[1] {y | (Icc a b ∩ γ ⁻¹' {y}).encard = k} := by
  rw [hγ.eVariationOn_eq_lintegral_encard, ← setLIntegral_univ]
  have h : (univ : Set X) = ⋃ k : ℕ∞, {y | (Icc a b ∩ γ ⁻¹' {y}).encard = k} := by
    ext y
    simp
  rw [h, lintegral_iUnion (measurableSet_encard_fiber_eq hγ)]
  · refine tsum_congr fun k => ?_
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun (measurableSet_encard_fiber_eq hγ k) fun y hy => ?_
    rw [show (Icc a b ∩ γ ⁻¹' {y}).encard = k from hy]
  · intro j k hjk
    exact disjoint_left.2 fun y hy hy' => hjk (hy.symm.trans hy')

end TopComb.MetricCurves
