module

public import TauCeti.Analysis.Normed.Operator.Surjective
public import TauCeti.Geometry.Manifold.RegularValue

/-! # Openness of regularity in a family

Keep the chart of the test manifold fixed while varying both the parameter and the point.
For the regular zero condition, this leaves only the nonzero locus to handle by continuity.
-/

@[expose] public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TopComb.Multijet

variable {S : Type*} [TopologicalSpace S]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {G : Type*} [TopologicalSpace G] {W : Type*} [TopologicalSpace W] [ChartedSpace G W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (K : ModelWithCorners ℝ L G) [K.Boundaryless] [IsManifold K ∞ W]

/-- The regular points of the slices of a family are jointly open if the derivatives
in each chart vary continuously at the chart centre. -/
theorem isOpen_isRegularPoint (F : S → W → V) (hs : ∀ s, ContMDiff K 𝓘(ℝ, V) ∞ (F s))
    (hd : ∀ (w : W) (s : S), ContinuousAt
      (fun p : S × L => fderiv ℝ (F p.1 ∘ (extChartAt K w).symm) p.2) (s, extChartAt K w w)) :
    IsOpen {p : S × W | TauCeti.IsRegularPoint K 𝓘(ℝ, V) (F p.1) p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s, w⟩ (h : TauCeti.IsRegularPoint K 𝓘(ℝ, V) (F s) w)
  have hc : ContinuousAt (fun p : S × W => (p.1, extChartAt K w p.2)) (s, w) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := K) w).comp_of_eq continuousAt_snd rfl)
  have hu : ∀ᶠ p : S × W in 𝓝 (s, w), Surjective
      (fderiv ℝ (F p.1 ∘ (extChartAt K w).symm) (extChartAt K w p.2)) :=
    ((hd w s).comp_of_eq hc rfl).preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds
      h.surjective_fderiv_comp_extChartAt_symm)
  have hw : ∀ᶠ p : S × W in 𝓝 (s, w), p.2 ∈ (chartAt G w).source :=
    continuousAt_snd.preimage_mem_nhds (chart_source_mem_nhds G w)
  filter_upwards [hu, hw] with p hp hpw
  exact (TauCeti.isRegularPoint_iff_surjective_fderiv_extChartAt
    ((hs p.1).mdifferentiable (by simp) p.2) hpw (mem_chart_source V (F p.1 p.2))).mpr hp

/-- The test for regularity over zero is open in the parameter and the point, assuming
joint continuity of the values and the first derivatives in fixed charts. -/
theorem isOpen_nonzero_or_regular (F : S → W → V) (hs : ∀ s, ContMDiff K 𝓘(ℝ, V) ∞ (F s))
    (hc : Continuous (fun p : S × W => F p.1 p.2))
    (hd : ∀ (w : W) (s : S), ContinuousAt
      (fun p : S × L => fderiv ℝ (F p.1 ∘ (extChartAt K w).symm) p.2) (s, extChartAt K w w)) :
    IsOpen {p : S × W | F p.1 p.2 = 0 → TauCeti.IsRegularPoint K 𝓘(ℝ, V) (F p.1) p.2} := by
  simpa only [ofPred_or, imp_iff_not_or] using
    (isOpen_ne_fun hc (continuous_const (y := 0))).union (isOpen_isRegularPoint K F hs hd)

end TopComb.Multijet
