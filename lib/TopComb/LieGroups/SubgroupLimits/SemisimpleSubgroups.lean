module

public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
public import TopComb.LieGroups.SubgroupLimits.Semisimple
public import TopComb.TransformationGroups.OrbitStructure
import TopComb.LieGroups.BoundedWeylGroups.MaximalRank
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.DerivedLength
import TopComb.LieGroups.SubgroupLimits.ProperSubgroups
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.MaximalRankOrbits

/-!
# Finitely many conjugacy classes of semisimple subgroups

A closed connected subgroup `K` of a compact Lie group is semisimple exactly when `K` is the closure
of its commutator subgroup, that is, `K⁽¹⁾ = K` in the closed derived series
(`isSemisimpleLieGroup_subgroup_iff`).

A compact Lie group `G` has only finitely many conjugacy classes of closed connected semisimple
subgroups (`finite_orbitType_semisimple`). Up to conjugation only finitely many normalizers `N`
of closed connected subgroups occur. Let `N` be one of them and `K` a semisimple subgroup with
normalizer `N`. Then `K` is contained in the last term `R` of the closed derived series of the
identity component of `N`. The group `R` is semisimple and `K` is normal in `R`, and `R` has only
finitely many closed connected normal subgroups.
-/

@[expose] public section

open Set Topology
open scoped ContDiff Manifold commutatorElement

namespace TopComb

/-- A connected subgroup `H ≤ K` of `G` is connected as a subgroup of `K`. -/
theorem isConnected_subgroupOf {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (hHK : H ≤ K) (hH : IsConnected (H : Set G)) : IsConnected (H.subgroupOf K : Set K) := by
  have : ConnectedSpace H := isConnected_iff_connectedSpace.1 hH
  have h1 : (H.subgroupOf K : Set K) = Set.range (Subgroup.inclusion hHK) := by
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  rw [h1]
  exact isConnected_range (continuous_inclusion hHK)

/-- A closed connected subgroup of a compact Lie group is semisimple if and only if it is the
closure of its commutator subgroup. -/
theorem isSemisimpleLieGroup_subgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (hKc : IsConnected (K : Set G)) :
    IsSemisimpleLieGroup K ↔ closedDerivedSeries K 1 = K := by
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKc
  have h1 : ((⁅K, K⁆ : Subgroup G) : Set G) =
      Subtype.val '' ((commutator K : Subgroup K) : Set K) := by
    rw [commutator_def, ← K.coe_subtype, ← Subgroup.coe_map, Subgroup.map_commutator,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h2 : ∀ x : K, x ∈ (commutator K).topologicalClosure ↔ (x : G) ∈ closedDerivedSeries K 1 := by
    intro x
    change x ∈ closure ((commutator K : Subgroup K) : Set K) ↔
      (x : G) ∈ closure ((⁅K, K⁆ : Subgroup G) : Set G)
    rw [h1, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    rfl
  rw [isSemisimpleLieGroup_iff_topologicalClosure_commutator hKL, Subgroup.eq_top_iff']
  refine ⟨fun h => le_antisymm (closedDerivedSeries_antitone hK (Nat.zero_le 1))
    fun x hx => (h2 ⟨x, hx⟩).1 (h ⟨x, hx⟩), fun h x => (h2 x).2 ?_⟩
  rw [h]
  exact x.2

/-- For a compact connected Lie group `M`, the identity component is semisimple if and only if `M`
is semisimple. -/
theorem isSemisimpleLieGroup_connectedComponentOfOne_iff {M : Type*} [Group M] [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [IsTopologicalGroup M]
    (hM : TopologicalGroup.IsFiniteDimRealLieGroup M) :
    IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne M) ↔ IsSemisimpleLieGroup M := by
  have h1 : Subgroup.connectedComponentOfOne M = ⊤ :=
    SetLike.coe_injective (PreconnectedSpace.connectedComponent_eq_univ (1 : M))
  rw [isSemisimpleLieGroup_subgroup_iff hM isClosed_connectedComponent
    isConnected_connectedComponent, h1, isSemisimpleLieGroup_iff_topologicalClosure_commutator hM]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- For a closed subgroup `N` of a compact Lie group there are only finitely many closed connected
semisimple subgroups with normalizer `N`. -/
theorem finite_setOf_semisimple_normalizer_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {N : Subgroup G} (hN : IsClosed (N : Set G)) :
    {K : Subgroup G | IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      closedDerivedSeries K 1 = K ∧ Subgroup.normalizer (K : Set G) = N}.Finite := by
  obtain ⟨N₀, hN₀N, hN₀, hN₀c, -, hi⟩ := exists_identity_component hG hN
  set R := closedSolvableResidual N₀ with hR
  have hRcl : IsClosed (R : Set G) := isClosed_closedSolvableResidual hN₀
  have hRc : IsConnected (R : Set G) := by
    obtain ⟨n, hn⟩ := exists_closedDerivedSeries_eq hG hN₀
    rw [hR, ← hn n le_rfl]
    exact isConnected_closedDerivedSeries hN₀c n
  have hRs : IsSemisimpleLieGroup R := (isSemisimpleLieGroup_subgroup_iff hG hRcl hRc).2
    (closedDerivedSeries_one_closedSolvableResidual hG hN₀)
  have hRL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG R hRcl
  have : CompactSpace R := isCompact_iff_compactSpace.1 hRcl.isCompact
  have : ConnectedSpace R := isConnected_iff_connectedSpace.1 hRc
  refine ((finite_setOf_normal_isConnected hRL
    ((isSemisimpleLieGroup_connectedComponentOfOne_iff hRL).2 hRs)).image
      (Subgroup.map R.subtype)).subset ?_
  rintro K ⟨hK, hKc, hKs, hKN⟩
  have hKN₀ : K ≤ N₀ := inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero hKc
    (Subgroup.le_normalizer.trans hKN.le) hN₀ hi)
  have hKR : K ≤ R := by
    rw [← (closedSolvableResidual_eq_self_iff hK).2 hKs]
    exact le_iInf fun n => (closedSolvableResidual_le_closedDerivedSeries K n).trans
      (closedDerivedSeries_mono hKN₀ n)
  refine ⟨K.subgroupOf R, ⟨?_, hK.preimage continuous_subtype_val, ?_⟩,
    Subgroup.map_subgroupOf_eq_of_le hKR⟩
  · rw [Subgroup.normal_subgroupOf_iff_le_normalizer hKR, hKN]
    exact (closedSolvableResidual_le N₀).trans hN₀N
  · exact isConnected_subgroupOf hKR hKc

/-- **Finitely many conjugacy classes of semisimple subgroups.** The closed connected semisimple
subgroups of a compact Lie group lie in finitely many conjugacy classes. -/
theorem finite_orbitType_semisimple (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (OrbitType.mk '' {K : Subgroup G | IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      closedDerivedSeries K 1 = K}).Finite := by
  have := hG.t2Space
  have hN : (OrbitType.mk '' {N : Subgroup G | ∃ K : Subgroup G, IsClosed (K : Set G) ∧
      IsConnected (K : Set G) ∧ N = Subgroup.normalizer (K : Set G)}).Finite := by
    obtain ⟨-, d, cs, hd⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hd
    exact finite_orbitType_normalizers (𝓡 d)
  obtain ⟨𝒩, h𝒩, h𝒩j, h𝒩i⟩ := (Set.surjOn_image OrbitType.mk {N : Subgroup G |
    ∃ K : Subgroup G, IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      N = Subgroup.normalizer (K : Set G)}).exists_subset_injOn_image_eq
  have h𝒩f : 𝒩.Finite := Set.Finite.of_finite_image (h𝒩i ▸ hN) h𝒩j
  refine (h𝒩f.biUnion fun N hN => (finite_setOf_semisimple_normalizer_eq hG (N := N) (by
    obtain ⟨K, hK, -, rfl⟩ := h𝒩 hN
    exact isClosed_normalizer hK)).image OrbitType.mk).subset ?_
  rintro _ ⟨K, ⟨hK, hKc, hKs⟩, rfl⟩
  obtain ⟨N, hN, hNK⟩ : OrbitType.mk (Subgroup.normalizer (K : Set G)) ∈ OrbitType.mk '' 𝒩 := by
    rw [h𝒩i]
    exact ⟨_, ⟨K, hK, hKc, rfl⟩, rfl⟩
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hNK.symm
  have hemb := isClosedEmbedding_conj (G := G) g
  refine mem_biUnion hN ⟨K.map (MulAut.conj g).toMonoidHom, ⟨hemb.isClosedMap _ hK,
    hKc.image _ hemb.continuous.continuousOn, ?_, ?_⟩,
    (orbitType_mk_eq_mk_iff.2 ⟨g, rfl⟩).symm⟩
  · rw [closedDerivedSeries_map hemb, hKs]
  · rw [← hg]
    exact (Subgroup.map_equiv_normalizer_eq K (MulAut.conj g)).symm

end TopComb
