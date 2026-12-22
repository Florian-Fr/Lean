module

public import KushkuleyBalanov.Chapter1.MetricFrontier
public import TopComb.TransformationGroups.PrincipalPreimage

/-!
# Chapter 1, §1.1. Invariant neighbourhoods on locally smooth manifolds

For Lemma 1.6, choose a small frontier on the orbit space using Lemma 1.3.
On lifting it, the dimension increases by at most the dimension of a principal
orbit. Bredon's dimension formula then gives the desired bound on the manifold.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
  {n d : ℕ} {K W : Set X}

/-- Lemma 1.3 with an additive dimension bound, including the case of a
zero-dimensional space, where one can take a clopen neighbourhood. -/
private theorem exists_open_frontier_add_le (hd : coveringDim X + d ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ coveringDim (frontier U) + d ≤ n := by
  have h := coveringDim_le_iff.mp (le_natCast_sub_of_add_le hd)
  cases he : n + 1 - d with
  | zero =>
    rw [he] at h
    obtain ⟨U, hu, hk, hw⟩ := lemma_1_3_zero h hK ho hs
    refine ⟨U, hu.isOpen, hk, hu.isClosed.closure_eq.subset.trans hw, ?_⟩
    rw [hu.frontier_eq, coveringDim_of_isEmpty, WithBot.bot_add]
    exact bot_le
  | succ k =>
    rw [he] at h
    obtain ⟨U, hu, hk, hw, hf⟩ := lemma_1_3_separable h hK ho hs
    refine ⟨U, hu, hk, hw, (add_le_add_left (coveringDim_le_iff.mpr hf) _).trans ?_⟩
    exact_mod_cast (by omega : k + d ≤ n)

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G X]
  [ContinuousSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hX : IsLocallySmooth G X)

include hG hX

/-- Invariant neighbourhoods with small frontiers when the dimension of
the orbit space plus a uniform bound for orbit dimensions is at most n + 1.
The closed set need not be invariant. -/
theorem lemma_1_6_of_orbit_dimension
    (hq : coveringDim (orbitRel.Quotient G X) + d ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (hd : ∀ x : X, coveringDim (orbit G x) ≤ d)
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have := hG.isTopologicalGroup
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  let π := Quotient.mk (orbitRel G X)
  have hp : Continuous π := continuous_quotient_mk'
  obtain ⟨U, hu, hk, hw, hf⟩ := exists_open_frontier_add_le hq
    (isClosedMap_orbitRel_mk _ hK) (isOpenMap_quotient_mk'_mul _ ho) (image_mono hs)
  refine ⟨π ⁻¹' U, hu.preimage hp, fun _ h => hk (mem_image_of_mem π h), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hw (hp.closure_preimage_subset U hx)
    obtain ⟨g, rfl⟩ : ∃ g : G, g • y = x := Quotient.exact hxy.symm
    exact hi g y hy
  · intro g x hx
    change π (g • x) ∈ U
    rw [show π (g • x) = π x from quotient_mk_orbitRel_smul g x]
    exact hx
  · apply coveringDim_le_iff.mp
    exact (IsEmbedding.inclusion (hp.frontier_preimage_subset U)).coveringDim_le.trans
      ((coveringDim_preimage_orbitRel_le_of_locallySmooth hG hX (frontier U)
        (fun x _ => hd x)).trans hf)

/-- **Lemma 1.6** (p. 16) for locally smooth actions of compact Lie groups on
separable metrizable manifolds of dimension n + 1 with connected orbit space.
Only the outer open set W is required to be invariant. -/
theorem lemma_1_6_locallySmooth [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X]
    (hn : ∀ x : X, IsLocallyEuclideanAt x (n + 1))
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  have hdim := coveringDim_orbitSpace_add_eq hG hX hn hH
  rw [hd] at hdim
  refine lemma_1_6_of_orbit_dimension hG hX hdim.le (fun x => ?_) hK ho hs hi
  exact (coveringDim_orbit_le_of_isPrincipalIsotropy hG hH x).trans_eq hd

/-- Lemma 1.6 for locally smooth actions on possibly disconnected manifolds.
The dimension of a principal orbit may vary between components of the quotient. -/
theorem lemma_1_6_manifold (hn : ∀ x : X, IsLocallyEuclideanAt x (n + 1))
    (hK : IsClosed K) (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  have := hG.isTopologicalGroup
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  let Q := orbitRel.Quotient G X
  let π := Quotient.mk (orbitRel G X)
  have hp : Continuous π := continuous_quotient_mk'
  have hpo : IsOpenMap π := isOpenMap_quotient_mk'_mul
  -- Images of Euclidean charts give connected open neighbourhoods on the quotient.
  have hco (q : Q) : IsOpen (connectedComponent q) := by
    refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
    rw [connectedComponent_eq hz]
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨e, he, y, hy⟩ := hn x
    have hx : π x ∈ range (π ∘ e) := ⟨y, congrArg π hy⟩
    exact ⟨_, (isPreconnected_range (hp.comp he.continuous)).subset_connectedComponent hx,
      (hpo.comp he.isOpenMap).isOpen_range, hx⟩
  let ι := range (connectedComponent : Q → Set Q)
  let S (i : ι) : SubMulAction G X := ⟨π ⁻¹' i.val, fun g x hx => by
    change π (g • x) ∈ i.val
    rw [show π (g • x) = π x from quotient_mk_orbitRel_smul g x]
    exact hx⟩
  have hS (i : ι) : IsOpen (S i : Set X) := by
    obtain ⟨_, q, rfl⟩ := i
    exact (hco q).preimage hp
  have hcov (x : X) : ∃ i : ι, x ∈ S i :=
    ⟨⟨connectedComponent (π x), π x, rfl⟩, mem_connectedComponent⟩
  have huniq {i j : ι} {x : X} (hxi : x ∈ S i) (hxj : x ∈ S j) : i = j := by
    obtain ⟨_, q, rfl⟩ := i
    obtain ⟨_, r, rfl⟩ := j
    exact Subtype.ext ((connectedComponent_eq (x := q) (y := π x) hxi).trans
      (connectedComponent_eq (x := r) (y := π x) hxj).symm)
  -- Each saturated piece has connected orbit space.
  have hpart (i : ι) :
      ∃ U : Set (S i), IsOpen U ∧ Subtype.val ⁻¹' K ⊆ U ∧ closure U ⊆ Subtype.val ⁻¹' W ∧
        (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧ HasCoveringDimLE (frontier U) n := by
    let j := orbitSpaceMap ((↑) : S i → X) fun g y => SubMulAction.val_smul g y
    have hr : range j = i.val := by
      ext q
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective t
        exact y.property
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
        exact fun hx => ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
    have : ConnectedSpace (range j) := by
      rw [hr, ← isConnected_iff_connectedSpace]
      obtain ⟨_, q, rfl⟩ := i
      exact isConnected_connectedComponent
    let e := (isEmbedding_orbitSpaceMap_subtype (S i)).toHomeomorph
    have : ConnectedSpace (orbitRel.Quotient G (S i)) :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have : Nonempty (S i) := by
      obtain ⟨x, -⟩ := Quotient.mk_surjective (Classical.arbitrary (orbitRel.Quotient G (S i)))
      exact ⟨x⟩
    have : MetrizableSpace (S i) := IsEmbedding.subtypeVal.metrizableSpace
    have : SecondCountableTopology (S i) := IsEmbedding.subtypeVal.secondCountableTopology
    exact lemma_1_6_locallySmooth hG (hX.subtype (S i) (hS i))
      (fun x => (hn x.val).of_map (hS i).isOpenEmbedding_subtypeVal)
      (hK.preimage continuous_subtype_val) (ho.preimage continuous_subtype_val)
      (preimage_mono hs) fun g x hx => hi g x.val hx
  choose U hu hk hw hiu hf using hpart
  let V := ⋃ i : ι, ((↑) : S i → X) '' U i
  have hv (i : ι) : IsOpenMap ((↑) : S i → X) := (hS i).isOpenMap_subtype_val
  have hpre (i : ι) : ((↑) : S i → X) ⁻¹' V = U i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, y, hy, he⟩ := mem_iUnion.mp hx
      have : i = j := huniq x.2 (he ▸ y.2)
      subst j
      exact (Subtype.ext he : y = x) ▸ hy
    · exact fun hx => mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  refine ⟨V, isOpen_iUnion fun i => hv i _ (hu i), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := hcov x
    exact mem_iUnion.mpr ⟨i, ⟨x, hxi⟩, hk i hx, rfl⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := hcov x
    have h : (⟨x, hxi⟩ : S i) ∈ ((↑) : S i → X) ⁻¹' closure V := hx
    rw [(hv i).preimage_closure_eq_closure_preimage
      continuous_subtype_val, hpre] at h
    exact hw i h
  · intro g x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, g • y, hiu i g y hy, rfl⟩
  · refine hasCoveringDimLE_of_forall_exists_isOpen fun x => ?_
    obtain ⟨i, hxi⟩ := hcov x.val
    let D := ((↑) : frontier V → X) ⁻¹' (S i : Set X)
    refine ⟨D, (hS i).preimage continuous_subtype_val, hxi, ?_⟩
    have h : HasCoveringDimLE (((↑) : S i → X) ⁻¹' frontier V : Set (S i)) n := by
      rw [(hv i).preimage_frontier_eq_frontier_preimage
        continuous_subtype_val, hpre]
      exact hf i
    let f : D → S i := fun y => ⟨y.val.val, y.2⟩
    have he : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (show IsEmbedding (fun y : D => y.1.1) from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    exact (he.codRestrict _ fun y => y.val.2).hasCoveringDimLE h

end KushkuleyBalanov
