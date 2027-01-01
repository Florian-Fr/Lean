module

public import TopComb.RealChainMetric.Main
public import TopComb.RealChains.Witness
public import TopComb.RealChains.Patterns

/-!
# Support of the law of a random chain complex

For a continuous density a largest-dimensional rank stratum has
positive probability precisely when the density is positive at one
point of that stratum. This applies to any linear coordinates.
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
    (e : Ambient n a ≃L[ℝ] E) (f : E → ℝ≥0∞)

theorem null_iff (hf : Measurable f) (ht : weight e f ≠ ⊤) (S : Set (Ambient n a)) :
    pulled e f S = 0 ↔ surface n a ({x | f (e x) ≠ 0} ∩ S) = 0 := by
  have he : e '' ({x | f (e x) ≠ 0} ∩ S) = {y | f y ≠ 0} ∩ e '' S := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨hx,x,hs,rfl⟩
    rintro ⟨hy,x,hs,rfl⟩
    exact ⟨x,⟨hy,hs⟩,rfl⟩
  rw [pulled_apply,← area_null e _,he]
  change (weight e f)⁻¹ * (area e).withDensity f (e '' S) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.mpr ht),withDensity_apply_eq_zero hf]

theorem open_part (h : Maximum n a r) (U : Set (Ambient n a)) (hu : IsOpen U)
    (hne : (U ∩ stratum n a r).Nonempty) : surface n a (U ∩ stratum n a r) ≠ 0 := by
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨V,hv,he⟩ := relative_open h
  have hg : x ∈ V := (he ▸ hx' : x ∈ locus n a ∩ V).2
  have hp := near_positive h hx' ((hu.inter hv).mem_nhds ⟨hx,hg⟩)
  rw [he,surface,restrict_apply' (closed n a).measurableSet]
  rw [surface,restrict_apply' (closed n a).measurableSet] at hp
  intro hz
  apply hp
  refine measure_mono_null ?_ hz
  intro d hd
  exact ⟨⟨hd.1.1,hd.2,hd.1.2⟩,hd.2⟩

theorem criterion (hf : Continuous f) (ht : weight e f ≠ ⊤) :
    0 < pulled e f (stratum n a r) ↔
      Maximum n a r ∧ ∃ x ∈ stratum n a r, 0 < f (e x) := by
  rw [pos_iff_ne_zero,ne_eq,null_iff e f hf.measurable ht]
  constructor
  · intro hp
    have hn : ({x | f (e x) ≠ 0} ∩ stratum n a r).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,measure_empty] at hp
      exact hp rfl
    obtain ⟨x,hx,hs⟩ := hn
    refine ⟨?_,x,hs,pos_iff_ne_zero.mpr hx⟩
    by_contra hm
    apply hp
    rw [surface,restrict_apply' (closed n a).measurableSet]
    exact measure_mono_null (fun _ hd => hd.1.2) (null_of_smaller (feasible hs) hm)
  rintro ⟨h,x,hx,hf'⟩
  exact open_part h _ (isOpen_ne_fun (hf.comp e.continuous) continuous_const)
    ⟨x,hf'.ne',hx⟩

end TopComb.ChainDensity
