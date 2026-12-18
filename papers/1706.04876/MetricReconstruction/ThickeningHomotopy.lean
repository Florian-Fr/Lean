module

public import TopComb.MetricThickening.Complex

@[expose] public section

noncomputable section

open TopComb
open scoped ContinuousMap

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

end MetricReconstruction
