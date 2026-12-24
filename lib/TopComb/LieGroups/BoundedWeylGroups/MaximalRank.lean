module

public import TopComb.TransformationGroups.LieRank
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.WeylCentralizer

/-!
# Closed connected subgroups of maximal rank

A compact Lie group `G` has only finitely many conjugacy classes of closed connected subgroups `K`
with `rank K = rank G` (`finite_orbitType_maximalRank`). For connected `G` this is a theorem of
A. Borel and J. de Siebenthal; the proof here does not use root systems, and `G` need not be
connected.

* A maximal torus `T` of `K` is a maximal torus of `G`. The centralizer of `K` lies in that of `T`,
  in which `T` has finite index. So `K` has finite index in its normalizer
  (`relIndex_normalizer_ne_zero_of_isMaximalTorus_le`), by the criterion of tom Dieck,
  *Transformation Groups*, IV.(6.10).
* A closed connected subgroup of finite index in `N` is the identity component of `N`
  (`eq_of_isConnected_of_relIndex_ne_zero`), so `K` is determined by its normalizer.
* There are only finitely many conjugacy classes of normalizers of closed connected subgroups
  (tom Dieck, IV.(6.2)).

References: A. Borel, J. de Siebenthal, *Les sous-groupes fermés de rang maximum des groupes de Lie
clos* (1949); T. tom Dieck, *Transformation Groups* (1987), IV.(6.6).
-/

@[expose] public section

open Topology Manifold TauCeti.Lie
open scoped ContDiff

namespace TopComb

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A connected subgroup `K ≤ N` is contained in every closed subgroup `L` of finite index in
`N`. -/
theorem le_of_isConnected_of_relIndex_ne_zero {K L N : Subgroup G} (hKc : IsConnected (K : Set G))
    (hKN : K ≤ N) (hL : IsClosed (L : Set G)) (hi : L.relIndex N ≠ 0) : L ⊓ K = K := by
  have hi' : L.relIndex K ≠ 0 := fun h => hi (Subgroup.relIndex_eq_zero_of_le_right hKN h)
  have hfi : (L.subgroupOf K).FiniteIndex := ⟨hi'⟩
  have hcl : IsClosed (L.subgroupOf K : Set K) := hL.preimage continuous_subtype_val
  have hop := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKc
  have htop : (L.subgroupOf K : Set K) = Set.univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ ⟨1, (L.subgroupOf K).one_mem⟩
  refine inf_eq_right.2 fun k hk => ?_
  have : (⟨k, hk⟩ : K) ∈ (L.subgroupOf K : Set K) := htop ▸ Set.mem_univ _
  exact this

/-- Two closed connected subgroups of finite index in `N` are equal: both are the identity component
of `N`. -/
theorem eq_of_isConnected_of_relIndex_ne_zero {K L N : Subgroup G} (hK : IsClosed (K : Set G))
    (hKc : IsConnected (K : Set G)) (hKN : K ≤ N) (hKi : K.relIndex N ≠ 0)
    (hL : IsClosed (L : Set G)) (hLc : IsConnected (L : Set G)) (hLN : L ≤ N)
    (hLi : L.relIndex N ≠ 0) : K = L :=
  le_antisymm (inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero hKc hKN hL hLi))
    (inf_eq_right.1 (le_of_isConnected_of_relIndex_ne_zero hLc hLN hK hKi))

end Topological

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A maximal torus of a compact Lie group has finite index in its normalizer. -/
theorem relIndex_normalizer_ne_zero_of_isMaximalTorus
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T : Subgroup G} (hT : IsMaximalTorus T) :
    T.relIndex (Subgroup.normalizer (T : Set G)) ≠ 0 := by
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  have : Finite (Subgroup.normalizer (T : Set G) ⧸
    T.subgroupOf (Subgroup.normalizer (T : Set G))) := hT.finite_normalizerQuotient (𝓡 d)
  exact Subgroup.index_ne_zero_of_finite

/-- A closed subgroup `K` of a compact Lie group that contains a maximal torus of the group has
finite index in its normalizer. -/
theorem relIndex_normalizer_ne_zero_of_isMaximalTorus_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T K : Subgroup G} (hT : IsMaximalTorus T)
    (hK : IsClosed (K : Set G)) (hTK : T ≤ K) :
    K.relIndex (Subgroup.normalizer (K : Set G)) ≠ 0 := by
  have hZ : Subgroup.centralizer (K : Set G) ≤ Subgroup.normalizer (T : Set G) :=
    (Subgroup.centralizer_le hTK).trans (Subgroup.centralizer_le_normalizer _)
  have h1 : T.relIndex (Subgroup.centralizer (K : Set G)) ≠ 0 := fun h =>
    relIndex_normalizer_ne_zero_of_isMaximalTorus hG hT (Subgroup.relIndex_eq_zero_of_le_right hZ h)
  have h2 : K.relIndex (Subgroup.centralizer (K : Set G)) ≠ 0 := fun h =>
    h1 (Subgroup.relIndex_eq_zero_of_le_left hTK h)
  have : Finite (Subgroup.centralizer (K : Set G) ⧸
    K.subgroupOf (Subgroup.centralizer (K : Set G))) := Nat.finite_of_card_ne_zero h2
  have := (finite_weyl_iff_finite_centralizer_quotient hG hK).2 this
  exact Subgroup.index_ne_zero_of_finite

/-- A closed subgroup `K` of a compact Lie group with `rank K = rank G` contains a maximal torus of
`G`. -/
theorem exists_isMaximalTorus_le_of_lieRank_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hr : lieRank K = lieRank (⊤ : Subgroup G)) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ K := by
  obtain ⟨T, hT, hTK, hd⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
  exact ⟨T, isMaximalTorusOf_top_iff.1 ((isMaximalTorusOf_iff_coveringDim_eq hG isClosed_univ).2
    ⟨hT, le_top, hd.trans (by rw [hr])⟩), hTK⟩

/-- **Closed connected subgroups of maximal rank** (Borel–de Siebenthal). In a compact Lie group `G`
there are only finitely many conjugacy classes of closed connected subgroups `K` with
`rank K = rank G`. The group `G` need not be connected. -/
theorem finite_orbitType_maximalRank (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (OrbitType.mk '' {K : Subgroup G | IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      lieRank K = lieRank (⊤ : Subgroup G)}).Finite := by
  have hG' := hG
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG'
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  have hidx : ∀ K : Subgroup G, IsClosed (K : Set G) → lieRank K = lieRank (⊤ : Subgroup G) →
      K.relIndex (Subgroup.normalizer (K : Set G)) ≠ 0 := fun K hK hr => by
    obtain ⟨T, hT, hTK⟩ := exists_isMaximalTorus_le_of_lieRank_eq hG hr
    exact relIndex_normalizer_ne_zero_of_isMaximalTorus_le hG hT hK hTK
  -- The conjugacy class of `K` is determined by the conjugacy class of its normalizer.
  let f : OrbitType G → OrbitType G := fun o =>
    OrbitType.mk (Subgroup.normalizer (o.out : Set G))
  have hf : ∀ K : Subgroup G, f (OrbitType.mk K) =
      OrbitType.mk (Subgroup.normalizer (K : Set G)) := fun K => by
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (OrbitType.mk K).out_eq
    refine orbitType_mk_eq_mk_iff.2 ⟨g, ?_⟩
    exact (Subgroup.map_equiv_normalizer_eq _ (MulAut.conj g)).trans
      (congrArg (fun L : Subgroup G => Subgroup.normalizer (L : Set G)) hg)
  refine Set.Finite.of_finite_image (f := f)
    ((finite_orbitType_normalizers (𝓡 d) (G := G)).subset ?_) ?_
  · rintro _ ⟨_, ⟨K, ⟨hK, hKc, -⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨K, hK, hKc, rfl⟩, (hf K).symm⟩
  · rintro _ ⟨K, ⟨hK, hKc, hKr⟩, rfl⟩ _ ⟨L, ⟨hL, hLc, hLr⟩, rfl⟩ h
    simp only [hf] at h
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h
    have hemb := isClosedEmbedding_conj (G := G) g
    have hN : (Subgroup.normalizer (K : Set G)).map (MulAut.conj g).toMonoidHom =
        Subgroup.normalizer ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
      Subgroup.map_equiv_normalizer_eq _ (MulAut.conj g)
    refine orbitType_mk_eq_mk_iff.2 ⟨g, ?_⟩
    refine eq_of_isConnected_of_relIndex_ne_zero (hemb.isClosedMap _ hK)
      (hKc.image _ hemb.continuous.continuousOn) (hg ▸ Subgroup.map_mono Subgroup.le_normalizer)
      ?_ hL hLc Subgroup.le_normalizer (hidx L hL hLr)
    rw [← hg, Subgroup.relIndex_map_map_of_injective _ _ hemb.injective]
    exact hidx K hK hKr

end Lie

end TopComb
