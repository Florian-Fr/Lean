module

public import TopComb.EquivariantRetracts.Products
public import TopComb.Dimension.OrbitSpace
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

/-!
# Total spaces of fibre bundles of Euclidean neighbourhood retracts

* `IsENR.of_countable_isOpen_cover`: a Hausdorff space with a countable cover by open Euclidean
  neighbourhood retracts of bounded dimension is a Euclidean neighbourhood retract.
* `IsENR.of_isFiberBundle`: if `p : E → B` is a fibre bundle with typical fibre `F`, and `F` and `B`
  are Euclidean neighbourhood retracts, then `E` is one (T. tom Dieck, *Transformation Groups*,
  II(8.13), Exercise 3).
-/

open Set Topology TopologicalSpace

namespace TopComb

/-- **Countable unions of open Euclidean neighbourhood retracts**: a Hausdorff space `E` which is
covered by countably many open subspaces `U i` is a Euclidean neighbourhood retract if all `U i` are
Euclidean neighbourhood retracts of covering dimension at most `n`. -/
theorem IsENR.of_countable_isOpen_cover {E ι : Type*} [TopologicalSpace E] [T2Space E]
    [Countable ι] {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (h : ∀ i, IsENR (U i)) {n : ℕ} (hd : ∀ i, HasCoveringDimLE (U i) n) : IsENR E := by
  have hmem : ∀ x, ∃ i, x ∈ U i := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  have : ∀ i, SecondCountableTopology (U i) := fun i => by
    have := (h i).metrizableSpace
    have := (h i).separableSpace
    let _ := metrizableSpaceMetric (U i)
    exact UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology E := secondCountableTopology_of_countable_cover hU hcov
  have : LocallyCompactSpace E := by
    have : WeaklyLocallyCompactSpace E := ⟨fun x => by
      obtain ⟨i, hi⟩ := hmem x
      have := (h i).locallyCompactSpace
      obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds (⟨x, hi⟩ : U i)
      exact ⟨_, hK.image continuous_subtype_val, (hU i).isOpenMap_subtype_val.image_mem_nhds hx⟩⟩
    infer_instance
  have hm : MetrizableSpace E := metrizableSpace_of_t3_secondCountable E
  let _ := metrizableSpaceMetric E
  refine isENR_iff.2 ⟨hm, inferInstance, inferInstance, ⟨n, ?_⟩, ?_⟩
  · exact hasCoveringDimLE_of_countable_isLocallyClosed_cover (fun i => (hU i).isLocallyClosed) hcov
      hd
  · intro x V hV
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨W, hWV, hW, hn⟩ := (h i).locallyContractibleSpace ⟨x, hi⟩ (Subtype.val ⁻¹' V)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
    let φ : C((Subtype.val '' W : Set E), W) :=
      ⟨fun y => ⟨⟨y, by obtain ⟨z, -, hz⟩ := y.2; exact hz ▸ z.2⟩, by
        obtain ⟨z, hz, hzy⟩ := y.2
        exact (Subtype.ext hzy : z = ⟨y, _⟩) ▸ hz⟩, by fun_prop⟩
    let ψ : C((Subtype.val ⁻¹' V : Set (U i)), V) := ⟨fun y => ⟨y, y.2⟩, by fun_prop⟩
    refine ⟨Subtype.val '' W, image_subset_iff.2 hWV,
      (hU i).isOpenMap_subtype_val.image_mem_nhds hW, ?_⟩
    exact (hn.comp_right ψ).comp_left φ

/-- **Bundles of Euclidean neighbourhood retracts** (tom Dieck II(8.13), Exercise 3): let
`p : E → B` be a locally trivial map with typical fibre `F`. If `F` and `B` are Euclidean
neighbourhood retracts, then so is `E`. -/
theorem IsENR.of_isFiberBundle {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    (hF : IsENR F) (hB : IsENR B) : IsENR E := by
  have := hB.metrizableSpace
  have := hF.metrizableSpace
  have := hB.separableSpace
  let _ := metrizableSpaceMetric B
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  choose e he using hp
  obtain ⟨n, hn⟩ := (hB.prod hF).exists_hasCoveringDimLE
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x =>
    (e (p x)).continuousAt_proj ((e (p x)).mem_source.2 (he _))
  have : T2Space E := by
    refine ⟨fun x y hxy => ?_⟩
    by_cases h : p x = p y
    · have hx : x ∈ (e (p x)).source := (e (p x)).mem_source.2 (he _)
      have hy : y ∈ (e (p x)).source := (e (p x)).mem_source.2 (h ▸ he _)
      have : T2Space (e (p x)).source := ((e (p x)).toOpenPartialHomeomorph.toHomeomorphSourceTarget
        ).isEmbedding.t2Space
      obtain ⟨V, W, hV, hW, hxV, hyW, hd⟩ := t2_separation
        (show (⟨x, hx⟩ : (e (p x)).source) ≠ ⟨y, hy⟩ from fun h => hxy (congrArg Subtype.val h))
      have ho := (e (p x)).open_source.isOpenMap_subtype_val
      exact ⟨_, _, ho V hV, ho W hW, ⟨_, hxV, rfl⟩, ⟨_, hyW, rfl⟩,
        (disjoint_image_iff Subtype.val_injective).2 hd⟩
    · obtain ⟨V, W, hV, hW, hxV, hyW, hd⟩ := t2_separation h
      exact ⟨_, _, hV.preimage hpc, hW.preimage hpc, hxV, hyW, hd.preimage p⟩
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun b => (e b).baseSet)
    fun b => (e b).open_baseSet
  have : Countable T := hT.to_subtype
  have hs : ∀ b, IsENR (e b).source ∧ HasCoveringDimLE (e b).source n := fun b => by
    let ψ := (e b).toOpenPartialHomeomorph.toHomeomorphSourceTarget
    exact ⟨((hB.prod hF).of_isOpen (e b).open_target).of_homeomorph ψ.symm,
      (IsEmbedding.subtypeVal.comp ψ.isEmbedding).hasCoveringDimLE hn⟩
  refine .of_countable_isOpen_cover (ι := T) (U := fun b => (e b).source)
    (fun b => (e b).open_source) (eq_univ_of_forall fun x => ?_) (fun b => (hs b).1)
    fun b => (hs b).2
  have hx : p x ∈ ⋃ b ∈ T, (e b).baseSet := hTU ▸ mem_iUnion.2 ⟨p x, he _⟩
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion.2 ⟨⟨b, hb⟩, (e b).mem_source.2 hxb⟩

end TopComb
