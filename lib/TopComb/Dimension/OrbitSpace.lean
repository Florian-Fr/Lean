module

public import TopComb.TransformationGroups.OrbitTypeSets
public import PaperLib.Topology.Dimension.LocalDimension
public import PaperLib.Topology.Dimension.NobelingPontryagin

/-!
# Dimension of orbit spaces

Chapter II, Exercise 3 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), for actions with countably many orbit types, and the point-set facts on
orbit spaces of separable metric spaces used in the proof of Theorem II.10.1 (p. 111). Dimension
is the covering dimension `HasCoveringDimLE` of the vendored PaperLib.

* `hasCoveringDimLE_of_forall_exists_isOpen`: a paracompact, regular, totally normal space in
  which every point has an open neighborhood of dimension `≤ n` has dimension `≤ n` (Dowker's
  local-to-global theorem);
* `hasCoveringDimLE_of_countable_isLocallyClosed_cover`: a perfectly normal space covered by
  countably many locally closed sets of dimension `≤ n` has dimension `≤ n` (each of them is a
  countable union of closed sets; the countable closed sum theorem);
* `metrizableSpace_separableSpace_orbitRel_quotient`,
  `secondCountableTopology_orbitRel_quotient`: the orbit space of a separable metrizable space
  under a compact group is separable and metrizable;
* `hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq`: for one orbit type, `X/G` is
  locally homeomorphic to slices (`IsSlice.isOpenEmbedding_orbitRel_mk`), which are subspaces of
  `X`, so `dim X/G ≤ dim X`;
* `hasCoveringDimLE_orbitRel_quotient`: **Exercise II.3** for a compact Lie group acting on a
  metrizable space with countably many orbit types: the images in `X/G` of the sets `X_(H)` of
  points of type `G/H` are locally closed (`isClosed_pointsOfTypeLE`, `isClosed_pointsOfTypeLT`)
  and of dimension `≤ dim X` by the case of one orbit type; `coveringDim_orbitRel_quotient_le` is
  the same bound for the covering dimension `coveringDim`;
* `exists_isEmbedding_orbitRel_quotient`: with `X` also separable and `dim X ≤ n`, `X/G` embeds in
  `ℝ^(2n+1)` (the vendored Nöbeling–Pontryagin theorem
  `HasCoveringDimLE.exists_isEmbedding_euclideanSpace`).
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

/-! ### Two sum theorems for the covering dimension -/

section SumTheorems

variable {X : Type*} [TopologicalSpace X]

/-- **Local-to-global covering dimension.** In a paracompact, regular, totally normal space
(for instance a metrizable space), if every point has an open neighborhood `U` with
`dim U ≤ n`, then `dim X ≤ n` (Dowker's local dimension theorem). -/
theorem hasCoveringDimLE_of_forall_exists_isOpen [ParacompactSpace X] [RegularSpace X]
    [TotallyNormalSpace X] {n : ℕ}
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ HasCoveringDimLE U n) :
    HasCoveringDimLE X n := by
  refine hasLocalCoveringDimLT_iff_hasCoveringDimLT_of_paracompact.1 fun x => ?_
  obtain ⟨U, hUo, hxU, hU⟩ := h x
  obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
  exact ⟨V, hV, hVc, (IsEmbedding.inclusion hVU).hasCoveringDimLE hU⟩

/-- In a perfectly normal space every open set is a countable union of closed sets. -/
theorem IsOpen.exists_iUnion_isClosed_of_perfectlyNormalSpace [PerfectlyNormalSpace X]
    {U : Set X} (hU : IsOpen U) : ∃ F : ℕ → Set X, (∀ k, IsClosed (F k)) ∧ ⋃ k, F k = U := by
  obtain ⟨V, hVo, hV⟩ := isGδ_iff_eq_iInter_nat.1 hU.isClosed_compl.isGδ
  refine ⟨fun k => (V k)ᶜ, fun k => (hVo k).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hV, compl_compl]

/-- **Countable sum theorem for locally closed sets.** A perfectly normal space (for instance a
metrizable space) that is the union of countably many locally closed sets `A i` with
`dim A i ≤ n` has `dim X ≤ n`: each `A i = U ∩ Z` (`U` open, `Z` closed) is a countable union of
closed sets `F ∩ Z ⊆ A i`, of dimension `≤ n` by the subspace theorem in `A i`, and the countable
closed sum theorem applies. -/
theorem hasCoveringDimLE_of_countable_isLocallyClosed_cover [PerfectlyNormalSpace X]
    {ι : Type*} [Countable ι] {A : ι → Set X} (hA : ∀ i, IsLocallyClosed (A i))
    (hcov : ⋃ i, A i = univ) {n : ℕ} (hdim : ∀ i, HasCoveringDimLE (A i) n) :
    HasCoveringDimLE X n := by
  choose U Z hU hZ hAUZ using hA
  choose F hF hFU using fun i =>
    IsOpen.exists_iUnion_isClosed_of_perfectlyNormalSpace (hU i : IsOpen (U i))
  refine hasCoveringDimLE_of_countable_isClosed_cover (ι := ι × ℕ)
    (F := fun p => F p.1 p.2 ∩ Z p.1) (fun p => (hF p.1 p.2).inter (hZ p.1)) ?_ fun p => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    rw [hAUZ i] at hi
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hFU i).symm ▸ hi.1 : x ∈ ⋃ k, F i k)
    exact mem_iUnion.2 ⟨(i, k), hk, hi.2⟩
  · have hsub : F p.1 p.2 ∩ Z p.1 ⊆ A p.1 := by
      rw [hAUZ p.1, ← hFU p.1]
      exact fun x hx => ⟨mem_iUnion.2 ⟨p.2, hx.1⟩, hx.2⟩
    exact (IsEmbedding.inclusion hsub).hasCoveringDimLE (hdim p.1)

end SumTheorems

/-! ### Orbit spaces -/

section OrbitSpace

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Orbit spaces of separable metric spaces** (as used in the proof of Theorem II.10.1 of
Bredon, *Introduction to Compact Transformation Groups* (p. 111)). For a compact group `G` and a
separable metrizable `G`-space `X`, the orbit space `X/G` is metrizable and separable. -/
theorem metrizableSpace_separableSpace_orbitRel_quotient [MetrizableSpace X] [SeparableSpace X] :
    MetrizableSpace (orbitRel.Quotient G X) ∧ SeparableSpace (orbitRel.Quotient G X) :=
  ⟨metrizableSpace_orbitRel_quotient_of_metrizableSpace, inferInstance⟩

/-- For a compact group `G` and a separable metrizable `G`-space `X`, the orbit space `X/G` is
second countable. -/
theorem secondCountableTopology_orbitRel_quotient [MetrizableSpace X] [SeparableSpace X] :
    SecondCountableTopology (orbitRel.Quotient G X) := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  let _ := metrizableSpaceMetric (orbitRel.Quotient G X)
  exact UniformSpace.secondCountable_of_separable _

/-- **Dimension of the orbit space for one orbit type.** For a compact Lie group `G` acting on a
metrizable space `X` all of whose orbits have type `G/H`, `dim X/G ≤ dim X`: a slice `S` at `x`
maps homeomorphically onto an open neighborhood of `G(x)` in `X/G`
(`IsSlice.isOpenEmbedding_orbitRel_mk`), and `dim S ≤ dim X` (Bredon, *Introduction to Compact
Transformation Groups*, Chapter II, Exercise 3 (p. 112), for one orbit type). -/
theorem hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MetrizableSpace X] {H : Subgroup G}
    (hH : ∀ x : X, orbitTypeOf G x = OrbitType.mk H) {n : ℕ} (hX : HasCoveringDimLE X n) :
    HasCoveringDimLE (orbitRel.Quotient G X) n := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  let _ := metrizableSpaceMetric (orbitRel.Quotient G X)
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hK : ∀ y : X, IsOrbitOfType (orbit G y) (stabilizer G x) := fun y =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ((hH y).trans (hH x).symm)
  have hxK : x ∈ fixedSubMulAction (stabilizer G x) X := fun _ hh => hh
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG x
  have hι := hS.isOpenEmbedding_orbitRel_mk hK hxK
  refine ⟨_, hι.isOpen_range, ⟨⟨x, hS.mem⟩, rfl⟩, ?_⟩
  exact hι.isEmbedding.toHomeomorph.symm.isEmbedding.hasCoveringDimLE
    (IsEmbedding.subtypeVal.hasCoveringDimLE hX)

/-- The set `X_(H)` of points of type `G/H`, as an invariant subspace. -/
def pointsOfTypeSubMulAction (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) : SubMulAction G X where
  carrier := pointsOfType G H
  smul_mem' g _ hx := smul_mem_pointsOfType g hx

/-- **Exercise II.3 for countably many orbit types** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter II, Exercise 3 (p. 112)). For a compact Lie group `G` acting on a
metrizable space `X` with countably many orbit types, `dim X/G ≤ dim X`. The set of orbits of
type `G/H` is locally closed in `X/G` (`isClosed_pointsOfTypeLE`, `isClosed_pointsOfTypeLT`) and
homeomorphic to `X_(H)/G`, of dimension `≤ dim X` by the case of one orbit type; the countable
sum theorem for locally closed sets concludes. -/
theorem hasCoveringDimLE_orbitRel_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MetrizableSpace X] (hcount : (range (orbitTypeOf G : X → OrbitType G)).Countable) {n : ℕ}
    (hX : HasCoveringDimLE X n) : HasCoveringDimLE (orbitRel.Quotient G X) n := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have : Countable (range (orbitTypeOf G : X → OrbitType G)) := hcount.to_subtype
  refine hasCoveringDimLE_of_countable_isLocallyClosed_cover
    (A := fun τ : range (orbitTypeOf G : X → OrbitType G) =>
      orbitStructure G ⁻¹' {(τ : OrbitType G)})
    (fun τ => ?_) ?_ fun τ => ?_
  · obtain ⟨_, x₀, rfl⟩ := τ
    have hH : IsClosed (stabilizer G x₀ : Set G) :=
      TauCeti.isClosed_stabilizer (x := x₀) (continuous_id.smul continuous_const)
    have hLE : IsClosed {q : orbitRel.Quotient G X |
        OrbitType.mk (stabilizer G x₀) ≤ orbitStructure G q} :=
      isQuotientMap_quotient_mk'.isClosed_preimage.1
        (isClosed_pointsOfTypeLE (G := G) (H := stabilizer G x₀))
    have hLT : IsClosed {q : orbitRel.Quotient G X |
        OrbitType.mk (stabilizer G x₀) < orbitStructure G q} :=
      isQuotientMap_quotient_mk'.isClosed_preimage.1
        (isClosed_pointsOfTypeLT (H := stabilizer G x₀) hG)
    refine ⟨_, _, hLT.isOpen_compl, hLE, ?_⟩
    ext q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    have := Set.ext_iff.1 (pointsOfType_eq_diff (X := X) hH) x
    exact this.trans and_comm
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact mem_iUnion.2 ⟨⟨_, x, rfl⟩, rfl⟩
  · obtain ⟨_, x₀, rfl⟩ := τ
    set P := pointsOfTypeSubMulAction G (stabilizer G x₀) (X := X)
    have : MetrizableSpace P := IsEmbedding.subtypeVal.metrizableSpace
    have hP : ∀ p : P, orbitTypeOf G p = OrbitType.mk (stabilizer G x₀) := fun p => by
      rw [orbitTypeOf, SubMulAction.stabilizer_of_subMul]
      exact p.2
    have hPdim : HasCoveringDimLE (orbitRel.Quotient G P) n :=
      hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq hG hP
        (IsEmbedding.subtypeVal.hasCoveringDimLE hX)
    have hj := isEmbedding_orbitSpaceMap_subtype P
    have hrange : range (orbitSpaceMap ((↑) : P → X) fun g s => SubMulAction.val_smul g s) =
        orbitStructure G ⁻¹' {orbitTypeOf G x₀} := by
      ext q
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective q'
        rw [orbitSpaceMap_mk] at hq'
        rw [← hq']
        exact p.2
      · intro hx
        exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
    exact ((Homeomorph.setCongr hrange.symm).trans hj.toHomeomorph.symm).hasCoveringDimLE n |>.2
      hPdim

/-- **Exercise II.3 for countably many orbit types, `coveringDim` form** (Bredon, *Introduction to
Compact Transformation Groups*, Chapter II, Exercise 3 (p. 112)). For a compact Lie group `G`
acting on a metrizable space `X` with countably many orbit types, `dim X/G ≤ dim X`. -/
theorem coveringDim_orbitRel_quotient_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MetrizableSpace X] (hcount : (range (orbitTypeOf G : X → OrbitType G)).Countable) :
    coveringDim (orbitRel.Quotient G X) ≤ coveringDim X :=
  coveringDim_le_of_isEmpty_of_forall_nat
    (fun h => ⟨fun q => Quotient.inductionOn q fun x =>
      (coveringDim_eq_bot_iff.1 h).false x⟩)
    fun _ hn => hasCoveringDimLE_orbitRel_quotient hG hcount (coveringDim_le_iff.1 hn.le)

/-- **Embedding the orbit space in a Euclidean space** (the map `f₁` in the proof of
Theorem II.10.1 of Bredon, *Introduction to Compact Transformation Groups* (p. 111)). For a
compact Lie group `G` acting on a separable metrizable space `X` with countably many orbit types
and `dim X ≤ n`, the orbit space `X/G` embeds in `ℝ^(2n+1)` (Exercise II.3 and the
Nöbeling–Pontryagin embedding theorem). -/
theorem exists_isEmbedding_orbitRel_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MetrizableSpace X] [SeparableSpace X]
    (hcount : (range (orbitTypeOf G : X → OrbitType G)).Countable) {n : ℕ}
    (hX : HasCoveringDimLE X n) :
    ∃ f : orbitRel.Quotient G X → EuclideanSpace ℝ (Fin (2 * n + 1)), IsEmbedding f := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact (hasCoveringDimLE_orbitRel_quotient hG hcount hX).exists_isEmbedding_euclideanSpace

end OrbitSpace

end TopComb
