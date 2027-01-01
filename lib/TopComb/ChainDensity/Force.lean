module

public import TopComb.ChainDensity.Normalize
public import TopComb.ChainDensity.Alternatives

/-!
# Concentrating the law on a prescribed largest stratum

The ambient density can be chosen inside any chart of a largest
rank stratum. Normalizing its restriction to the chain locus then
assigns probability one to that stratum.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains TopComb.RealChainMetric Filter
open MeasureTheory MeasureTheory.Measure Metric
open scoped MeasureTheory Topology ENNReal NNReal Classical

namespace TopComb.ChainDensity

variable {n : ℕ} {a r s : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]
    (e : Ambient n a ≃L[ℝ] E)

omit [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)] in
theorem weight_integral (f : E → ℝ≥0∞) :
    weight e f = ∫⁻ y, f y ∂area e := by
  rw [weight,withDensity_apply _ MeasurableSet.univ,restrict_univ]

/-- Positive finite surface mass together with unit ambient mass and
concentration on one rank stratum. -/
structure Selected (ν : Measure E) (r : ℕ → ℕ) (g : E → ℝ) : Prop where
  density : Density ν g
  positive : weight e (weightOf g) ≠ 0
  finite : weight e (weightOf g) ≠ ⊤
  supported : ∀ y ∈ locus n a, weightOf g (e y) ≠ 0 → y ∈ stratum n a r

variable {e} {ν : Measure E} {g : E → ℝ}

theorem Selected.probability (h : Selected e ν r g) :
    IsProbabilityMeasure (pulled e (weightOf g)) :=
  RealChainMetric.probability e _ h.positive h.finite

theorem Selected.ae (h : Selected e ν r g) :
    ∀ᵐ d ∂pulled e (weightOf g), d ∈ stratum n a r :=
  isolated e _ h.density.weight_continuous h.finite h.supported

theorem Selected.certain (h : Selected e ν r g) (hr : Maximum n a r) :
    pulled e (weightOf g) (stratum n a r) = 1 := by
  have := h.probability
  obtain ⟨U,hu,he⟩ := relative_open hr
  have hm : MeasurableSet (stratum n a r) := he.symm ▸
    (closed n a).measurableSet.inter hu.measurableSet
  exact (prob_compl_eq_zero_iff hm).mp (ae_iff.mp h.ae)

theorem Selected.exclude (h : Selected e ν r g) {i : ℕ} (hi : i ≤ n)
    (hb : betti a s i ≠ betti a r i) : pulled e (weightOf g) (stratum n a s) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp h.ae)
  intro d hd hg
  exact hb ((betti_of_mem hd hi).symm.trans (betti_of_mem hg hi))

theorem force [ProperSpace E] (e : Ambient n a ≃L[ℝ] E) (ν : Measure E)
    [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] (h : Maximum n a r) :
    ∃ g : E → ℝ, Selected e ν r g := by
  obtain ⟨x,hx,R,hR,hf,hs⟩ := isolated_patch e h
  obtain ⟨g,hg,hp,ht⟩ := normalize (measure_ball_pos ν (e x) hR) measure_ball_lt_top hf
  rw [← weight_integral] at ht
  refine ⟨g,hg,nonzero e _ hg.weight_continuous ht.ne h hx
    ((hp _).mpr (mem_ball_self hR)),ht.ne,?_⟩
  exact fun y hy hn => hs y hy ((hp _).mp (pos_iff_ne_zero.mpr hn))

end TopComb.ChainDensity
