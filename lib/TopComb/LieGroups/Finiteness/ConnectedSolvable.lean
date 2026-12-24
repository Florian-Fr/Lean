module

public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.CompactLie.LieBridge
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.LieGroups.Finiteness.WeylCentralizer
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Connected solvable compact Lie groups are abelian

* `le_center_of_forall_commute_commutator`: let `M` be a compact connected group without small
  subgroups and `D` a subgroup such that `[h, d']` commutes with `d` for all `h ∈ M` and
  `d, d' ∈ D`. Then `D` is central. For `h` near `1` the map `d ↦ [h, d]` is a homomorphism on `D`
  with values near `1`, so it is trivial.
* `isMulCommutative_of_isConnected_of_isSolvable`: a closed connected solvable subgroup of a compact
  Lie group is abelian, that is, a torus.

Reference: T. tom Dieck, *Transformation Groups* (1987), p. 263.
-/

@[expose] public section

open Topology Filter
open scoped commutatorElement

namespace TopComb

/-- **Central subgroups of connected groups.** Let `M` be a compact connected topological group
without small subgroups, and `D` a subgroup such that all commutators `[h, d']` with `h ∈ M` and
`d' ∈ D` commute with the elements of `D`. Then `D` lies in the centre of `M`. -/
theorem le_center_of_forall_commute_commutator {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopologicalGroup.HasNoSmallSubgroups M) {D : Subgroup M}
    (h : ∀ x : M, ∀ d ∈ D, ∀ d' ∈ D, Commute d ⁅x, d'⁆) : D ≤ Subgroup.center M := by
  obtain ⟨U, hU, hUs⟩ := hM
  -- the elements near `1` centralize `D`
  have h1 : (Subgroup.centralizer (D : Set M) : Set M) ∈ 𝓝 (1 : M) := by
    filter_upwards [eventually_forall_commutator_mem isCompact_univ hU] with x hx
    let f : D →* M :=
      { toFun := fun d => ⁅x, (d : M)⁆
        map_one' := by simp
        map_mul' := fun d d' => by
          have h2 := (h x d d.2 d' d'.2).eq
          calc ⁅x, ((d * d' : D) : M)⁆ = ⁅x, (d : M)⁆ * (d * ⁅x, (d' : M)⁆) * (d : M)⁻¹ := by
                simp only [commutatorElement_def, Subgroup.coe_mul]; group
            _ = ⁅x, (d : M)⁆ * ⁅x, (d' : M)⁆ := by rw [h2]; group }
    have h3 : f.range = ⊥ := hUs _ (by
      rintro _ ⟨d, rfl⟩
      exact hx d trivial)
    refine Subgroup.mem_centralizer_iff.2 fun d hd => ?_
    have h4 : ⁅x, d⁆ = 1 := by
      have : f ⟨d, hd⟩ ∈ f.range := ⟨_, rfl⟩
      rwa [h3, Subgroup.mem_bot] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 h4).symm
  have h2 : Subgroup.centralizer (D : Set M) = ⊤ := by
    rw [← Subgroup.closure_eq_top_of_mem_nhds_one h1, Subgroup.closure_eq]
  intro d hd
  rw [Subgroup.mem_center_iff]
  intro x
  have hx : x ∈ Subgroup.centralizer (D : Set M) := h2 ▸ Subgroup.mem_top x
  exact (Subgroup.mem_centralizer_iff.1 hx d hd).symm

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The closure of the commutator subgroup of a connected subgroup is connected. -/
theorem isConnected_topologicalClosure_commutator [IsTopologicalGroup G] {K : Subgroup G}
    (hK : IsConnected (K : Set G)) : IsConnected (⁅K, K⁆.topologicalClosure : Set G) := by
  set P := ⁅K, K⁆.topologicalClosure with hP
  let S : Set G := (fun z : G × G => ⁅z.1, z.2⁆) '' ((K : Set G) ×ˢ (K : Set G))
  have hS : IsConnected S := by
    refine (hK.prod hK).image _ (Continuous.continuousOn ?_)
    simp only [commutatorElement_def]
    fun_prop
  have hSP : S ⊆ P := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
  have h1S : (1 : G) ∈ S := ⟨(1, 1), ⟨K.one_mem, K.one_mem⟩, by simp⟩
  -- the identity component of `P`
  let C : Subgroup G := (Subgroup.connectedComponentOfOne P).map P.subtype
  have hC : IsClosed (C : Set G) := by
    rw [Subgroup.coe_map]
    exact (Subgroup.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  have hSC : S ⊆ C := by
    intro s hs
    have h2 : IsPreconnected ((Subtype.val : P → G) ⁻¹' S) :=
      hS.isPreconnected.preimage_of_isClosedMap Subtype.val_injective
        (Subgroup.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap
        (by rw [Subtype.range_coe]; exact hSP)
    have h3 := h2.subset_connectedComponent (x := (1 : P)) h1S
    exact ⟨⟨s, hSP hs⟩, h3 hs, rfl⟩
  have hPC : P ≤ C := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hC
    rw [Subgroup.commutator_le]
    exact fun a ha b hb => hSC ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have hPC' : (P : Set G) = C := by
    refine Set.Subset.antisymm hPC ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  rw [hPC', Subgroup.coe_map]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- The terms of the closed derived series of a connected subgroup are connected. -/
theorem isConnected_closedDerivedSeries [IsTopologicalGroup G] {K : Subgroup G}
    (hK : IsConnected (K : Set G)) : ∀ n, IsConnected (closedDerivedSeries K n : Set G)
  | 0 => hK
  | n + 1 => isConnected_topologicalClosure_commutator (isConnected_closedDerivedSeries hK n)

/-- A closed connected subgroup `K` of a compact Lie group is abelian if the closure of `[K, K]` is
abelian. -/
theorem commutator_eq_bot_of_commutator_topologicalClosure_eq_bot [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : IsConnected (K : Set G))
    (h : ⁅⁅K, K⁆.topologicalClosure, ⁅K, K⁆.topologicalClosure⁆ = ⊥) : ⁅K, K⁆ = ⊥ := by
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hKc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK
  have hle : ⁅K, K⁆ ≤ K := derivedIter_succ_le K 0
  set P := ⁅K, K⁆.topologicalClosure with hP
  have hPcomm : ∀ a ∈ P, ∀ b ∈ P, Commute a b := fun a ha b hb =>
    commutatorElement_eq_one_iff_commute.1 (by
      have := Subgroup.commutator_mem_commutator ha hb
      rwa [h, Subgroup.mem_bot] at this)
  have hmem : ∀ x y : K, (⁅x, y⁆ : K) ∈ P.subgroupOf K := fun x y =>
    Subgroup.mem_subgroupOf.2 (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator x.2 y.2))
  -- `P` is central in `K`, since it is abelian
  have h1 : P.subgroupOf K ≤ Subgroup.center K :=
    le_center_of_forall_commute_commutator hKL.hasNoSmallSubgroups fun x d hd d' hd' =>
      Subtype.ext (hPcomm _ hd _ (hmem x d'))
  -- hence `K` is nilpotent of class two, and the argument applies again
  have h2 : (⊤ : Subgroup K) ≤ Subgroup.center K :=
    le_center_of_forall_commute_commutator hKL.hasNoSmallSubgroups fun x d _ d' _ =>
      (Subgroup.mem_center_iff.1 (h1 (hmem x d')) d)
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  refine Subgroup.mem_centralizer_iff.2 fun y hy => ?_
  exact congrArg Subtype.val (Subgroup.mem_center_iff.1 (h2 (Subgroup.mem_top ⟨x, hx⟩)) ⟨y, hy⟩)

/-- **Connected solvable compact Lie groups are abelian**: a closed connected solvable subgroup of a
compact Lie group is abelian. -/
theorem commutator_eq_bot_of_isConnected_of_isSolvable [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G}
    (hKc : IsClosed (K : Set G)) (hK : IsConnected (K : Set G)) (hs : Group.IsSolvable K) :
    ⁅K, K⁆ = ⊥ := by
  have := hG.t2Space
  obtain ⟨n, hn⟩ := (isSolvable_iff_exists_closedDerivedSeries_eq_bot hKc).1 hs
  -- the terms of the closed derived series are abelian, by descending induction
  have key : ∀ m k, m + k = n → ⁅closedDerivedSeries K k, closedDerivedSeries K k⁆ = ⊥ := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [zero_add] at hk
      rw [hk, hn, Subgroup.commutator_bot_left]
    | succ m ih =>
      intro k hk
      exact commutator_eq_bot_of_commutator_topologicalClosure_eq_bot hG
        (isClosed_closedDerivedSeries hKc k) (isConnected_closedDerivedSeries hK k)
        (ih (k + 1) (by omega))
  exact key n 0 (by omega)

end TopComb
