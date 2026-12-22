module

public import TopComb.BurnsideRing.CartanSubgroups
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
public import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite

/-!
# Cartan subgroups in compact connected Lie groups

For a compact connected Lie group, a Cartan subgroup in the sense of IV (10.18)
is precisely a maximal torus. Its topological generator lies in a maximal torus,
and the finite Weyl condition forces the whole torus into the subgroup.
Thus there is exactly one conjugacy class, giving IV (10.19) for these groups.
-/

@[expose] public section

noncomputable section

open MulAction TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.BurnsideRing

section Topological

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {S T : Subgroup G}

/-- A connected subgroup of the normalizer of a Cartan subgroup is contained in it. -/
theorem IsCartanSubgroup.le_of_le_normalizer (hS : IsCartanSubgroup S) (hT : IsConnected (T : Set G))
    (hN : T ≤ Subgroup.normalizer (S : Set G)) : T ≤ S := by
  let N := Subgroup.normalizer (S : Set G)
  let F := S.subgroupOf N
  have hf : Finite (N ⧸ F) := hS.2.1
  have := Subgroup.finiteIndex_of_finite_quotient (H := F)
  have hc : IsClosed (F : Set N) := hS.1.preimage continuous_subtype_val
  have hcl : IsClopen (F : Set N) := ⟨hc, F.isOpen_of_isClosed_of_finiteIndex hc⟩
  let f : T → N := Subgroup.inclusion hN
  have hf' : Continuous f := continuous_subtype_val.subtype_mk _
  have := isConnected_iff_connectedSpace.mp hT
  have hu := (hcl.preimage hf').eq_univ ⟨1, S.one_mem⟩
  intro t ht
  exact show (⟨t, ht⟩ : T) ∈ f ⁻¹' (F : Set N) from hu.symm ▸ Set.mem_univ _

/-- Density in the subgroup is equivalent to generating its closure in the ambient group. -/
lemma dense_zpowers_iff_closedZpowers (hS : IsClosed (S : Set G)) (s : S) :
    Dense (Subgroup.zpowers s : Set S) ↔ closedZpowers (s : G) = S := by
  have h (t : S) : t ∈ closure (Subgroup.zpowers s : Set S) ↔ (t : G) ∈ closedZpowers (s : G) := by
    rw [closure_subtype]
    change (t : G) ∈ closure (S.subtype '' (Subgroup.zpowers s : Set S)) ↔ _
    rw [← Subgroup.coe_map, MonoidHom.map_zpowers, closedZpowers_def]
    rfl
  constructor
  · intro hd
    exact le_antisymm ((closedZpowers_le hS).mpr s.2)
      (fun t ht => (h ⟨t, ht⟩).mp (hd _))
  · intro he t
    exact (h t).mpr (he.symm ▸ t.2)

/-- If the identity component is central, every Cartan subgroup contains it.
In a compact locally connected group there are then only finitely many Cartan
subgroups, even before taking conjugacy classes. -/
theorem finite_cartanSubgroups_of_central [CompactSpace G] [LocallyConnectedSpace G]
    (hc : Subgroup.connectedComponentOfOne G ≤ Subgroup.center G) :
    Set.Finite {S : Subgroup G | IsCartanSubgroup S} := by
  let T := Subgroup.connectedComponentOfOne G
  have := Subgroup.quotient_finite_of_isOpen T isOpen_connectedComponent
  refine (Set.finite_range (Subgroup.comap (QuotientGroup.mk' T))).subset ?_
  intro S hS
  have hN : T ≤ Subgroup.normalizer (S : Set G) := by
    intro t ht
    apply Subgroup.centralizer_le_normalizer
    exact Subgroup.mem_centralizer_iff.mpr fun a _ => Subgroup.mem_center_iff.mp (hc ht) a
  have hTS := IsCartanSubgroup.le_of_le_normalizer hS isConnected_connectedComponent hN
  exact ⟨S.map (QuotientGroup.mk' T),
    Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact hTS)⟩

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I

/-- Every maximal torus is a Cartan subgroup, including in disconnected groups. -/
theorem isCartanSubgroup_of_isMaximalTorus {T : Subgroup G} (hT : IsMaximalTorus T) :
    IsCartanSubgroup T := by
  let := I.t2Space_of_lieGroup (G := G) ∞
  let := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨t, ht, he⟩ := hT.isTorus.exists_closedZpowers_eq I
  exact ⟨hT.isTorus.isClosed, hT.finite_normalizerQuotient I, ⟨t, ht⟩,
    (dense_zpowers_iff_closedZpowers hT.isTorus.isClosed _).mpr he⟩

variable [ConnectedSpace G]

/-- In a compact connected Lie group the Cartan subgroups are the maximal tori. -/
theorem isCartanSubgroup_iff_isMaximalTorus (S : Subgroup G) :
    IsCartanSubgroup S ↔ IsMaximalTorus S := by
  let := I.t2Space_of_lieGroup (G := G) ∞
  let := topologicalGroup_of_lieGroup (G := G) I ∞
  refine ⟨fun hS => ?_, isCartanSubgroup_of_isMaximalTorus I⟩
  obtain ⟨s, hs⟩ := hS.2.2
  obtain ⟨T, hT, ht⟩ := exists_isMaximalTorus_mem I (s : G)
  have hST : S ≤ T := by
    rw [← (dense_zpowers_iff_closedZpowers hS.1 s).mp hs]
    exact (closedZpowers_le hT.isTorus.isClosed).mpr ht
  have hN : T ≤ Subgroup.normalizer (S : Set G) := by
    have := hT.isTorus.isMulCommutative
    intro t ht
    apply Subgroup.centralizer_le_normalizer
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    exact congrArg Subtype.val (mul_comm' (⟨a, hST ha⟩ : T) ⟨t, ht⟩)
  rwa [le_antisymm hST (hS.le_of_le_normalizer hT.isTorus.isConnected hN)]

/-- **IV (10.19)** for compact connected Lie groups, with uniqueness of the Cartan class. -/
theorem cartanClasses_eq_singleton :
    ∃ o : OrbitType G, OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S} = {o} := by
  let := I.t2Space_of_lieGroup (G := G) ∞
  obtain ⟨T, hT, _⟩ := exists_isMaximalTorus_mem I (1 : G)
  refine ⟨OrbitType.mk T, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨T, isCartanSubgroup_of_isMaximalTorus I hT, rfl⟩, ?_⟩⟩
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨g, hg⟩ := ((isCartanSubgroup_iff_isMaximalTorus I S).mp hS).exists_map_conj_eq I hT
  exact OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr ⟨g, hg⟩)

end TopComb.BurnsideRing
