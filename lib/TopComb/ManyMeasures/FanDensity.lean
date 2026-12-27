module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Convex.Topology

/-!
# Points at which every convex body has positive measure

Let `μ` be a measure on a finite-dimensional real normed space that is absolutely continuous with
respect to a Haar measure `ν`. By the Lebesgue density theorem, `μ`-almost every point `v` is a
density point of the set on which the density of `μ` is positive. Every convex set `C` with nonempty
interior and `v ∈ closure C` contains a fixed fraction of each small ball about `v`, and therefore
has positive measure, even if `v` lies on the boundary of `C`.

* `measure_inter_pos_of_density_point`: a convex set with nonempty interior whose closure contains a
  density point of `S` meets `S` in a set of positive Haar measure.
* `ae_forall_convex_measure_pos`: almost every point has the property for all convex sets.
* `exists_forall_convex_measure_pos`: such a point exists if `μ ≠ 0`.
-/

public section

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal

namespace TopComb.ManyMeasures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If the set `S` has density one at `v`, then every convex set with nonempty interior whose
closure contains `v` meets `S` in a set of positive Haar measure. -/
theorem measure_inter_pos_of_density_point (ν : Measure E) [ν.IsAddHaarMeasure] {S : Set E} {v : E}
    (hv : Tendsto (fun r => ν (S ∩ closedBall v r) / ν (closedBall v r)) (𝓝[>] 0) (𝓝 1))
    {C : Set E} (hC : Convex ℝ C) (hC' : (interior C).Nonempty) (hvC : v ∈ closure C) :
    0 < ν (S ∩ C) := by
  obtain ⟨x, hx⟩ := hC'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set R := ‖x - v‖ + ρ with hR
  have hR0 : 0 < R := by positivity
  set κ : ℝ≥0∞ := ENNReal.ofReal ((ρ / R) ^ finrank ℝ E) with hκ
  have hκ0 : 0 < κ := ENNReal.ofReal_pos.mpr (by positivity)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 - κ < ν (S ∩ closedBall v r) / ν (closedBall v r) :=
    hv.eventually (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hκ0.ne'))
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R := Ioo_mem_nhdsGT hR0
  obtain ⟨r, hr, hr0, hrR⟩ := (hev.and hev1).exists
  set t := r / R with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one hR0).mpr hrR
  have hrt : r = t * R := by rw [ht]; field_simp
  set B := ball (v + t • (x - v)) (t * ρ) with hB
  have hBC : B ⊆ C := by
    intro y hy
    have h1 : x + t⁻¹ • (y - (v + t • (x - v))) ∈ interior C := by
      apply hball
      rw [mem_ball_iff_norm] at hy ⊢
      rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le,
        inv_mul_lt_iff₀ ht0]
      exact hy
    have h2 := hC.combo_interior_closure_mem_interior h1 hvC ht0 (sub_nonneg.mpr ht1.le)
      (by ring)
    refine interior_subset (?_ : y ∈ interior C)
    convert h2 using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne']
    module
  have hBr : B ⊆ closedBall v r := by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    rw [mem_closedBall_iff_norm]
    calc ‖y - v‖ = ‖(y - (v + t • (x - v))) + t • (x - v)‖ := by congr 1; abel
      _ ≤ t * ρ + t * ‖x - v‖ := by
        refine (norm_add_le _ _).trans (add_le_add hy.le ?_)
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      _ = r := by rw [hrt, hR]; ring
  have hνr0 : ν (closedBall v r) ≠ 0 := (measure_closedBall_pos ν v hr0).ne'
  have hνr : ν (closedBall v r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hBν : ν B = κ * ν (closedBall v r) := by
    have h1 : t * ρ = ρ / R * r := by rw [ht]; ring
    rw [hB, h1, Measure.addHaar_ball_of_pos ν _ (by positivity), hκ,
      Measure.addHaar_closedBall ν _ hr0.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_pow]
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : ν (S ∩ closedBall v r) ≤ ν (closedBall v r \ B) := by
    calc ν (S ∩ closedBall v r) ≤ ν ((closedBall v r \ B) ∪ (S ∩ C)) := by
          refine measure_mono fun y hy => ?_
          by_cases hyB : y ∈ B
          · exact Or.inr ⟨hy.1, hBC hyB⟩
          · exact Or.inl ⟨hy.2, hyB⟩
      _ ≤ ν (closedBall v r \ B) + ν (S ∩ C) := measure_union_le _ _
      _ = _ := by rw [h0, add_zero]
  rw [measure_sdiff hBr measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hBν] at h1
  refine (not_le.mpr hr) ?_
  rw [ENNReal.div_le_iff hνr0 hνr, ENNReal.sub_mul fun _ _ => hνr, one_mul]
  exact h1

/-- Let `μ` be absolutely continuous with respect to a Haar measure. For `μ`-almost every `v`, every
convex set with nonempty interior whose closure contains `v` has positive measure. -/
theorem ae_forall_convex_measure_pos {μ : Measure E} [SigmaFinite μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) :
    ∀ᵐ v ∂μ, ∀ C : Set E, Convex ℝ C → (interior C).Nonempty → v ∈ closure C → 0 < μ C := by
  set f := μ.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv μ ν
  have hμf : ν.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ ν hμ
  set S := {x | f x ≠ 0} with hS
  have hSm : MeasurableSet S := hf (measurableSet_singleton 0).compl
  have h1 := (ae_restrict_iff' hSm).mp (Besicovitch.ae_tendsto_measure_inter_div ν S)
  have h2 : ∀ᵐ x ∂μ, x ∈ S := by
    rw [← hμf, ae_withDensity_iff hf]
    exact ae_of_all _ fun _ h => h
  filter_upwards [hμ.ae_le h1, h2] with v hv hvS C hC hC' hvC
  have h3 := measure_inter_pos_of_density_point ν (hv hvS) hC hC' hvC
  rw [pos_iff_ne_zero] at h3 ⊢
  intro h0
  rw [← hμf, withDensity_apply_eq_zero hf] at h0
  exact h3 h0

/-- A nonzero measure that is absolutely continuous with respect to a Haar measure has a point `v`
such that every convex set with nonempty interior whose closure contains `v` has positive
measure. -/
theorem exists_forall_convex_measure_pos {μ : Measure E} [SigmaFinite μ] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) (hμ₀ : μ ≠ 0) :
    ∃ v, ∀ C : Set E, Convex ℝ C → (interior C).Nonempty → v ∈ closure C → 0 < μ C := by
  have : (ae μ).NeBot := ae_neBot.mpr hμ₀
  exact (ae_forall_convex_measure_pos ν hμ).exists

end TopComb.ManyMeasures
