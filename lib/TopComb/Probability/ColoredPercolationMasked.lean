module

public import TopComb.Probability.ColoredPercolationCritical
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds for the five-color model

Condition on the common mask of active coordinates. For a fixed mask the
four-color theorem bounds the joint probability between the cube and square
of the conditional marginal. Integrating gives moment bounds, and Jensen's
inequality gives a lower bound in terms of the ordinary percolation probability.

For a single edge, the probabilities of the two events and their intersection
give a direct test of independence at every interior parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Classical

namespace TopComb.ColoredPercolation.Product

variable {ι : Type*}

private theorem section_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν]
    {s : Set (A × B)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  rw [measureReal_def, Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Eventually.of_forall fun x => measure_lt_top ν _)).symm

private theorem section_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (A × B)} (hs : MeasurableSet s) (n : ℕ) :
    Integrable (fun x => ν.real (Prod.mk x ⁻¹' s) ^ n) μ := by
  have hm : Measurable (fun x => ν.real (Prod.mk x ⁻¹' s)) :=
    (measurable_measure_prodMk_left hs).ennreal_toReal
  apply Integrable.of_bound (hm.pow_const n).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg n)]
  exact pow_le_one₀ measureReal_nonneg measureReal_le_one

variable {U : Set (ι → Bool)}

/-- The conditional marginal, averaged over the activation mask, has rate `q/2`. -/
theorem masked_marginal (h : MeasurableSet U) (q : unitInterval) :
    (∫ m, (half ι).real (mask m ⁻¹' U) ∂percolation ι q) =
      (percolation ι (halfRate q)).real U := by
  rw [← (mask_law q).measureReal_preimage h.nullMeasurableSet,
    section_integral _ _ (h.preimage measurable_mask)]
  rfl

/-- Conditional moments bound the probability of simultaneous occurrence. -/
theorem maskedEvent_moment_bounds [Countable ι] (h : MeasurableSet U) (hu : IsUpperSet U)
    (q : unitInterval) :
    (∫ m, (half ι).real (mask m ⁻¹' U) ^ 3 ∂percolation ι q) ≤
      (maskedColors ι q).real (maskedEvent U) ∧
    (maskedColors ι q).real (maskedEvent U) ≤
      (∫ m, (half ι).real (mask m ⁻¹' U) ^ 2 ∂percolation ι q) := by
  have hi (n : ℕ) : Integrable (fun m => (half ι).real (mask m ⁻¹' U) ^ n)
      (percolation ι q) :=
    section_integrable _ _ (h.preimage measurable_mask) n
  have hj := section_integrable (percolation ι q) (colors ι) (measurable_maskedEvent h) 1
  simp only [pow_one] at hj
  have hb (m : ι → Bool) := by
    have hm : Measurable (mask m) :=
      measurable_mask.comp (measurable_const.prodMk measurable_id)
    have hm' : Monotone (mask m) := by
      intro x y hxy i
      cases hmi : m i <;> simp [mask, hmi, hxy i]
    exact cube_le_joint_le_square (h.preimage hm) (fun _ _ hxy => hu (hm' hxy))
  rw [maskedColors, section_integral _ _ (measurable_maskedEvent h)]
  exact ⟨integral_mono (hi 3) hj fun m => (hb m).1,
    integral_mono hj (hi 2) fun m => (hb m).2⟩

/-- At `q = 4α` the joint probability lies between the cube of the
`2α`-percolation probability and that probability itself. -/
theorem maskedEvent_bounds [Countable ι] (h : MeasurableSet U) (hu : IsUpperSet U)
    (q : unitInterval) :
    (percolation ι (halfRate q)).real U ^ 3 ≤ (maskedColors ι q).real (maskedEvent U) ∧
    (maskedColors ι q).real (maskedEvent U) ≤ (percolation ι (halfRate q)).real U := by
  have hi (n : ℕ) : Integrable (fun m => (half ι).real (mask m ⁻¹' U) ^ n)
      (percolation ι q) :=
    section_integrable _ _ (h.preimage measurable_mask) n
  have hi' := hi 1
  simp only [pow_one] at hi'
  obtain ⟨hl, hr⟩ := maskedEvent_moment_bounds h hu q
  rw [← masked_marginal h q]
  refine ⟨le_trans ?_ hl, hr.trans ?_⟩
  · exact (convexOn_pow (𝕜 := ℝ) 3).map_integral_le
      (continuous_id.pow 3).continuousOn isClosed_Ici
      (Eventually.of_forall fun _ => measureReal_nonneg) hi' (hi 3)
  · exact integral_mono (hi 2) hi' fun _ =>
      pow_le_of_le_one measureReal_nonneg measureReal_le_one (by decide)

/-- The five-color probability of simultaneous connection to infinity at `x`. -/
theorem infiniteCluster_masked_bounds {V : Type*} [Countable V] (G : SimpleGraph V)
    (x : V) (q : unitInterval) :
    (percolation G.edgeSet (halfRate q)).real (infiniteCluster G x) ^ 3 ≤
      (maskedColors G.edgeSet q).real (maskedEvent (infiniteCluster G x)) ∧
    (maskedColors G.edgeSet q).real (maskedEvent (infiniteCluster G x)) ≤
      (percolation G.edgeSet (halfRate q)).real (infiniteCluster G x) :=
  maskedEvent_bounds (measurable_infiniteCluster G x) (infiniteCluster_upper G x) q

/-- The event that edge `i` has color `a` or `b` after masking. -/
def maskedAb (i : ι) : Set ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
  {p | mask p.1 p.2.1 i = true}

/-- The event that edge `i` has color `a` or `c` after masking. -/
def maskedAc (i : ι) : Set ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
  {p | mask p.1 p.2.2 i = true}

private theorem edge_rate (i : ι) (q : unitInterval) :
    (percolation ι q).real {ω | ω i = true} = (q : ℝ) := by
  have h := measurePreserving_eval_infinitePi (fun _ : ι => Ber(true, false, q)) i
  exact (h.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
    (bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp))

/-- The two marginal probabilities equal `2α`, while the intersection has probability `α`. -/
theorem masked_edge_probabilities (i : ι) (q : unitInterval) :
    (maskedColors ι q).real (maskedAb i) = (q : ℝ) / 2 ∧
    (maskedColors ι q).real (maskedAc i) = (q : ℝ) / 2 ∧
    (maskedColors ι q).real (maskedAb i ∩ maskedAc i) = (q : ℝ) / 4 := by
  let A : Set (ι → Bool) := {ω | ω i = true}
  have hab : maskedAb i = A ×ˢ (A ×ˢ Set.univ) := by ext p; simp [maskedAb, mask, A]
  have hac : maskedAc i = A ×ˢ (Set.univ ×ˢ A) := by ext p; simp [maskedAc, mask, A]
  have hi : maskedAb i ∩ maskedAc i = A ×ˢ (A ×ˢ A) := by
    ext p
    simp [maskedAb, maskedAc, mask, A, and_assoc, and_left_comm]
  have hq : (percolation ι q).real A = (q : ℝ) := edge_rate i q
  have hh : (half ι).real A = 1 / 2 := edge_rate i fair
  rw [hi, hab, hac, maskedColors, colors]
  simp only [measureReal_prod_prod, hq, hh, probReal_univ]
  exact ⟨by ring, by ring, by ring⟩

/-- For `0 < α < 1/4`, the two open-edge events are dependent. -/
theorem masked_edge_not_independent (i : ι) {q : unitInterval}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) :
    ¬ IndepSet (maskedAb i) (maskedAc i) (maskedColors ι q) := by
  intro h
  have he := congrArg ENNReal.toReal h.measure_inter_eq_mul
  rw [ENNReal.toReal_mul] at he
  obtain ⟨ha, hb, hi⟩ := masked_edge_probabilities i q
  rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ha, hb, hi] at he
  nlinarith [mul_pos hq (sub_pos.mpr hq')]

/-- For the one-edge event the joint probability exceeds the square of the
ordinary marginal by `α(1 - 4α)`. -/
theorem masked_edge_excess (i : ι) (q : unitInterval) :
    (maskedColors ι q).real (maskedEvent {ω | ω i = true}) -
      (percolation ι (halfRate q)).real {ω | ω i = true} ^ 2 =
      (q : ℝ) / 4 * (1 - (q : ℝ)) := by
  have hi : maskedEvent {ω : ι → Bool | ω i = true} = maskedAb i ∩ maskedAc i := by
    ext p
    simp only [maskedEvent, maskedAb, maskedAc, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_iff_left_of_imp ?_
    simp only [mask, third, Bool.and_eq_true]
    rintro ⟨⟨hm, h₁⟩, _, h₂⟩
    simp [hm, h₁, h₂]
  rw [hi, (masked_edge_probabilities i q).2.2, edge_rate]
  change (q : ℝ) / 4 - ((q : ℝ) / 2) ^ 2 = _
  ring

end TopComb.ColoredPercolation.Product
