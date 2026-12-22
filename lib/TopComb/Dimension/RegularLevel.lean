module

public import TopComb.Dimension.ManifoldDimension
public import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Covering dimension of regular level sets

The submersion normal form embeds a neighbourhood in any regular part of a
level set into the standard space of dimension equal to the difference of
the two model dimensions. The regular part can be an arbitrary subset.
No assumption on the other points of the same fibre is required.
-/

@[expose] public section

open Set Topology TopologicalSpace Module TauCeti
open scoped Manifold ContDiff

namespace TopComb

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N]
  {K U : Set M} {f : M → N} {c : N}

/-- The dimension of any regular portion of a fibre of a differentiable map
of class at least one. The map only needs to be smooth on a neighbourhood. -/
theorem hasCoveringDimLE_regular_level (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ContMDiffOn I J r f U)
    (hreg : ∀ x ∈ K, f x = c → IsRegularPoint I J f x) :
    HasCoveringDimLE {x ∈ K | f x = c} (finrank ℝ E - finrank ℝ F) := by
  let A := {x ∈ K | f x = c}
  refine hasCoveringDimLE_of_forall_exists_isOpen fun x => ?_
  have h := hf.isSubmersionAtOfComplement_of_surjective_mfderiv hu (hk x.2.1) hr
    (isRegularPoint_iff.mp (hreg x x.2.1 x.2.2))
  let D := ((↑) : A → M) ⁻¹' h.domChart.source
  refine ⟨D, h.domChart.open_source.preimage continuous_subtype_val, h.mem_domChart_source, ?_⟩
  let j := fun y : D => h.equiv (h.domChart.extend I y.val.val)
  have hj : IsEmbedding j := h.equiv.toHomeomorph.isEmbedding.comp
    (I.toHomeomorph.isEmbedding.comp (h.domChart.isEmbedding_restrict.comp
      (IsEmbedding.subtypeVal.restrictPreimage h.domChart.source)))
  have hfst (y : D) : (j y).1 = h.codChart.extend J c := by
    have he := h.codChart_extend_apply (y := y.val.val) y.property
    rw [show f y.val.val = c from y.val.property.2, h.projection_apply] at he
    exact he.symm
  have he : IsEmbedding (Prod.snd ∘ j) := by
    apply (IsEmbedding.of_comp_iff (isEmbedding_prodMkRight (h.codChart.extend J c))).mp
    rwa [show Prod.mk (h.codChart.extend J c) ∘ (Prod.snd ∘ j) = j from
      funext fun y => Prod.ext (hfst y).symm rfl]
  exact he.hasCoveringDimLE (hasCoveringDimLE_pi_real _)

/-- The additive bound keeps track of the empty fibre in negative expected
dimension. -/
theorem coveringDim_regular_level_add_le (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ContMDiffOn I J r f U)
    (hreg : ∀ x ∈ K, f x = c → IsRegularPoint I J f x) :
    coveringDim {x ∈ K | f x = c} + finrank ℝ F ≤ finrank ℝ E := by
  rcases isEmpty_or_nonempty {x ∈ K | f x = c} with h | h
  · rw [coveringDim_of_isEmpty, WithBot.bot_add]
    exact bot_le
  obtain ⟨x⟩ := h
  have hdim := (hreg x x.2.1 x.2.2).finrank_ker_mfderiv_add_finrank
  rw [withBot_add_natCast_le_iff (by omega : finrank ℝ F ≤ finrank ℝ E)]
  exact coveringDim_le_iff.mpr (hasCoveringDimLE_regular_level hr hu hk hf hreg)

/-- Countably many regular levels of different maps obey the same dimension
bound. The level sets are closed relative to the union, even for arbitrary K. -/
theorem hasCoveringDimLE_regular_levels [T1Space N] {ι : Type*} [Countable ι]
    {φ : ι → M → N} {b : ι → N} (hr : 1 ≤ r) (hu : IsOpen U) (hk : K ⊆ U)
    (hf : ∀ i, ContMDiffOn I J r (φ i) U)
    (hreg : ∀ i, ∀ x ∈ K, φ i x = b i → IsRegularPoint I J (φ i) x) :
    HasCoveringDimLE {x ∈ K | ∃ i, φ i x = b i} (finrank ℝ E - finrank ℝ F) := by
  let A := {x ∈ K | ∃ i, φ i x = b i}
  let D i := ((↑) : A → M) ⁻¹' φ i ⁻¹' {b i}
  have hsub : A ⊆ U := fun _ hx => hk hx.1
  refine hasCoveringDimLE_of_countable_isClosed_cover (F := D) (fun i => ?_)
    (eq_univ_of_forall fun x => ?_) fun i => ?_
  · exact isClosed_singleton.preimage ((hf i).continuousOn.mono hsub).domRestrict
  · obtain ⟨i, hi⟩ := x.2.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  · have hm : MapsTo ((↑) : A → M) (D i) {x ∈ K | φ i x = b i} :=
      fun x hx => ⟨x.2.1, hx⟩
    exact (IsEmbedding.subtypeVal.restrict hm).hasCoveringDimLE
      (hasCoveringDimLE_regular_level hr hu hk (hf i) (hreg i))

end TopComb
