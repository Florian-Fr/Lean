module

public import TopComb.MetricThickening.Complex

@[expose] public section

noncomputable section

open TopComb Metric
open scoped ContinuousMap NNReal

namespace MetricReconstruction

/-- Two maps into the same thickening are homotopic by mixing laws when the union
of their supports is a face at each point. -/
theorem complexThickening_homotopic_of_support_union
    {Y : Type*} [MetricSpace Y] [DecidableEq Y] {Z : Type*} [TopologicalSpace Z] {K : PreAbstractSimplicialComplex Y}
    (a b : C(Z, ComplexThickening K))
    (h : ∀ x, (a x).1.weights.support ∪ (b x).1.weights.support ∈ K) :
    a.Homotopic b := by
  have hmix (z : unitInterval × Z) :
      (FiniteProbability.mix z.1 (a z.2).1 (b z.2).1).weights.support ∈ K :=
    K.isRelLowerSet_faces.mem_of_le (h z.2)
      (Finset.coe_subset.mp (by
        simpa only [Finset.coe_union] using
          FiniteProbability.support_mix_subset z.1 (a z.2).1 (b z.2).1))
      (FiniteProbability.mix _ _ _).support_nonempty
  exact ⟨{
    toFun := fun z => ⟨FiniteProbability.mix z.1 (a z.2).1 (b z.2).1, hmix z⟩
    continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
      (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) hmix
    map_zero_left := fun x => Subtype.ext (FiniteProbability.mix_zero _ _)
    map_one_left := fun x => Subtype.ext (FiniteProbability.mix_one _ _) }⟩

/-- Adding vertices within a distance `δ` of a closed Rips face enlarges its diameter
by at most `2δ`. -/
theorem union_mem_rips_of_near {Y : Type*} [MetricSpace Y] [DecidableEq Y]
    {σ τ : Finset Y} {r δ : ℝ≥0} (hσ : σ ∈ vietorisRipsLe Y r)
    (hnear : ∀ a ∈ τ, ∃ x ∈ σ, dist a x ≤ δ) :
    τ ∪ σ ∈ vietorisRipsLe Y (r + δ + δ : ℝ≥0) := by
  have h (a : Y) (ha : a ∈ τ ∪ σ) : ∃ x ∈ σ, dist a x ≤ δ := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hnear a ha
    · exact ⟨a, ha, by simp⟩
  refine ⟨hσ.1.mono Finset.subset_union_right, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, hax⟩ := h a ha
  obtain ⟨y, hy, hby⟩ := h b hb
  push_cast
  linarith [hσ.2 x hx y hy, dist_triangle a x b, dist_triangle x y b, dist_comm y b]

end MetricReconstruction
