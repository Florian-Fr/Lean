module

public import TopComb.BurnsideRingLie.Characters.CyclicCharacters
public import TopComb.BurnsideRingLie.Characters.TopologicallyCyclic
public import TopComb.BurnsideRingLie.CokernelExponent

/-!
# When the equivariant Euler characteristic is an isomorphism

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(2.22) 6 (p. 248): for a
compact Lie group `G`, the homomorphism `χ_G : A(G) → R(G/G₀; ℚ)` is an isomorphism if and only if
`G` is isomorphic to the direct product of a torus and a finite cyclic group
(`LieBurnsideRing.bijective_componentEulerCharacter_iff`).

* `LieBurnsideRing.injective_componentEulerCharacter_iff`: `χ_G` is injective if and only if `G` is
  topologically cyclic, for coefficients in any field `k` of characteristic zero;
* `LieBurnsideRing.surjective_componentEulerCharacter_rat`: `χ_G : A(G) → R(G/G₀; ℚ)` is surjective
  if the component group `G/G₀` is cyclic.

If `G` is not topologically cyclic, the class of `G` has a neighbourhood in the space of conjugacy
classes that does not contain any of the finitely many classes of Cartan subgroups. A multiple of
its characteristic function is an element `x ≠ 0` of `A(G)` with `φ_P(x) = 0` for all Cartan
subgroups `P`, and hence with `χ_G(x) = 0`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.Lie

namespace TopComb

/-- A closed subgroup `H` of a topologically cyclic compact Lie group `G` which contains the
identity component of `G` is topologically cyclic. -/
theorem IsTopologicallyCyclic.subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsTopologicallyCyclic G) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hle : Subgroup.connectedComponentOfOne G ≤ H) : IsTopologicallyCyclic H := by
  have := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  set N := Subgroup.connectedComponentOfOne G with hN
  have hc : IsCyclic (H ⧸ N.subgroupOf H) := by
    have := h.isCyclic_quotient hG
    refine isCyclic_of_injective (QuotientGroup.map (N.subgroupOf H) N H.subtype le_rfl) ?_
    refine (injective_iff_map_eq_one _).2 fun q hq => ?_
    induction q using QuotientGroup.induction_on with | H x => ?_
    exact (QuotientGroup.eq_one_iff x).2 ((QuotientGroup.eq_one_iff (x : G)).1 hq)
  have hNH : N.subgroupOf H ≤ Subgroup.connectedComponentOfOne H := fun x hx => by
    let f : N → H := Subgroup.inclusion hle
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have : ConnectedSpace N := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    exact (isPreconnected_univ.image f hf.continuousOn).subset_connectedComponent
      ⟨1, trivial, rfl⟩ ⟨⟨x, hx⟩, trivial, rfl⟩
  refine isTopologicallyCyclic_of_isCyclic_quotient
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
    (fun a b => Subtype.ext (h.mul_comm a b)) ?_
  refine isCyclic_of_surjective (QuotientGroup.map (N.subgroupOf H)
    (Subgroup.connectedComponentOfOne H) (MonoidHom.id H) hNH) fun q => ?_
  induction q using QuotientGroup.induction_on with | H x => ?_
  exact ⟨(x : H ⧸ N.subgroupOf H), rfl⟩

/-- A closed subgroup of finite index contains the identity component. -/
theorem connectedComponentOfOne_le_of_finite_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G)) [Finite (G ⧸ H)] :
    Subgroup.connectedComponentOfOne G ≤ H := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  exact fun x hx => (IsClopen.connectedComponent_subset
    ⟨hH, H.isOpen_of_isClosed_of_finiteIndex hH⟩ H.one_mem) hx

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

variable (k : Type) [Field k] [CharZero k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- For a topologically cyclic compact Lie group `G` the homomorphism `χ_G : A(G) → R(G/G₀; k)` is
injective. -/
theorem injective_componentEulerCharacter (h : IsTopologicallyCyclic G) :
    Function.Injective (componentEulerCharacter k G) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ext_mark_finite fun H hH => ?_
  rw [componentEulerCharacter_eq_zero_iff] at hx
  have hn : Subgroup.normalizer (H.toSubgroup : Set G) = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun g => Subgroup.mem_normalizer_iff.2 fun a => by
      rw [h.mul_comm g a, mul_inv_cancel_right]
  have : Finite (G ⧸ H.toSubgroup) := by
    have h1 : H.toSubgroup.index ≠ 0 := by
      rw [← Subgroup.relIndex_top_right, ← hn]
      exact Nat.card_pos.ne'
    have : H.toSubgroup.FiniteIndex := ⟨h1⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  have hc := h.subgroup hG.out H.isClosed_toSubgroup
    (connectedComponentOfOne_le_of_finite_quotient H.isClosed_toSubgroup)
  obtain ⟨g, hg⟩ := (isTopologicallyCyclic_subgroup_iff H.isClosed_toSubgroup).1 hc
  rw [show H = .closedCyclic g from SubgroupSpace.toSubgroup_injective (by
    rw [← hg, closedZpowers_def, SubgroupSpace.toSubgroup_closedCyclic]), hx, map_zero]

/-- If the compact Lie group `G` is not topologically cyclic, there is an element `x` of `A(G)` with
`φ_G(x) ≠ 0` and `χ_G(x) = 0`. -/
theorem exists_componentEulerCharacter_eq_zero (h : ¬ IsTopologicallyCyclic G) :
    ∃ x : LieBurnsideRing G, mark (.mk ⊤ isClosed_univ) x ≠ 0 ∧
      componentEulerCharacter k G x = 0 := by
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  let A : Set (SubgroupClassSpace G) := {c | ∃ P : SubgroupSpace G,
    BurnsideRing.IsCartanSubgroup P.toSubgroup ∧ SubgroupClassSpace.mk P = c}
  have hA : A.Finite := by
    refine Set.Finite.of_finite_image ((BurnsideRing.finite_cartanClasses_of_compactLie
      hG.out).subset ?_) SubgroupClassSpace.toOrbitType_injective.injOn
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P.toSubgroup, hP, rfl⟩
  let t : SubgroupClassSpace G := .mk (.mk ⊤ isClosed_univ)
  have ht : t ∉ A := by
    rintro ⟨P, hP, hPt⟩
    have h1 : P.toSubgroup = ⊤ := by
      obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1
        (congrArg SubgroupClassSpace.toOrbitType hPt).symm
      refine hg.symm.trans ?_
      exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
    obtain ⟨g, hg⟩ := (isTopologicallyCyclic_subgroup_iff P.isClosed_toSubgroup).1 hP.2.2
    exact h (isTopologicallyCyclic_iff.2 ⟨g, hg.trans h1⟩)
  obtain ⟨U, hU, htU, hUA⟩ := exists_isClopen_mem_of_isOpen hA.isClosed.isOpen_compl ht
  have htop : t ∈ finiteWeylClasses G := by
    refine mk_mem_finiteWeylClasses_iff.2 (Nat.finite_of_card_ne_zero ?_)
    exact (Subgroup.relIndex_top_left _).trans_ne one_ne_zero
  let z : LocallyConstant (finiteWeylClasses G) ℤ :=
    LocallyConstant.charFn ℤ (hU.preimage continuous_subtype_val)
  obtain ⟨x, hx⟩ := (forall_smul_mem_range_ghost_iff (G := G) (weylExponent G : ℤ)).2 dvd_rfl z
  have hval (K : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G) :
      mark K x = (weylExponent G : ℤ) * z ⟨_, hK⟩ := LocallyConstant.congr_fun hx ⟨_, hK⟩
  refine ⟨x, ?_, (componentEulerCharacter_eq_zero_iff_cartan k x).2 fun P hP => ?_⟩
  · have hz : z ⟨t, htop⟩ = 1 := by
      rw [LocallyConstant.coe_charFn]
      exact indicator_of_mem (s := Subtype.val ⁻¹' U) htU 1
    rw [hval _ htop, hz, mul_one]
    exact_mod_cast weylExponent_ne_zero G
  · have hPf : SubgroupClassSpace.mk P ∈ finiteWeylClasses G :=
      mk_mem_finiteWeylClasses_iff.2 hP.2.1
    rw [hval P hPf, LocallyConstant.coe_charFn, indicator_of_notMem, mul_zero]
    exact fun hPU => hUA hPU ⟨P, hP, rfl⟩

/-- **`χ_G : A(G) → R(G/G₀; k)` is injective if and only if `G` is topologically cyclic.** -/
theorem injective_componentEulerCharacter_iff :
    Function.Injective (componentEulerCharacter k G) ↔ IsTopologicallyCyclic G := by
  refine ⟨fun h => by_contra fun hn => ?_, injective_componentEulerCharacter k⟩
  obtain ⟨x, hx, h0⟩ := exists_componentEulerCharacter_eq_zero k hn
  exact hx (by rw [(map_eq_zero_iff _ h).1 h0, map_zero])

/-- The image of `χ_G : A(G) → R(G/G₀; k)` contains the integral linear combinations of the
permutation representations of the finite group `G/G₀`. -/
theorem linearization_mem_range [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (z : BurnsideRing (G ⧸ Subgroup.connectedComponentOfOne G)) :
    BurnsideRing.linearization k _ z ∈ (componentEulerCharacter k G).range := by
  have : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
    QuotientGroup.discreteTopology isOpen_connectedComponentOfOne
  have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup (G ⧸ Subgroup.connectedComponentOfOne G)) :=
    ⟨isFiniteDimRealLieGroup_of_finite⟩
  refine ⟨res (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)) QuotientGroup.continuous_mk
    (finiteEquiv _ z), (componentEulerCharacter_eq_iff k _ _).2 fun g => ?_⟩
  refine Eq.trans ?_ (congrArg (Int.cast (R := k)) (mark_closedCyclic_res (QuotientGroup.mk' _)
    QuotientGroup.continuous_mk g (finiteEquiv _ z)).symm)
  rw [mark_finiteEquiv, BurnsideRing.character_linearization,
    SubgroupSpace.toSubgroup_closedCyclic_of_discrete]
  rfl

/-- **`χ_G : A(G) → R(G/G₀; ℚ)` is surjective** if the component group `G/G₀` is cyclic. -/
theorem surjective_componentEulerCharacter_rat
    [IsCyclic (G ⧸ Subgroup.connectedComponentOfOne G)] :
    Function.Surjective (componentEulerCharacter ℚ G) := fun y => by
  have := finite_quotient_connectedComponentOfOne (G := G)
  obtain ⟨z, rfl⟩ := BurnsideRing.linearization_rat_surjective y
  exact linearization_mem_range ℚ z

variable (G) in
/-- **Exercise 6 of (2.22)** (tom Dieck, *Transformation Groups*, p. 248): the equivariant Euler
characteristic `χ_G : A(G) → R(G/G₀; ℚ)` is an isomorphism if and only if the compact Lie group `G`
is isomorphic to the direct product of a torus and a finite cyclic group. -/
theorem bijective_componentEulerCharacter_iff :
    Function.Bijective (componentEulerCharacter ℚ G) ↔
      ∃ k n : ℕ, n ≠ 0 ∧ Nonempty (G ≃ₜ* (Fin k → Circle) × Multiplicative (ZMod n)) := by
  rw [← isTopologicallyCyclic_iff_exists_continuousMulEquiv hG.out]
  refine ⟨fun h => (injective_componentEulerCharacter_iff ℚ).1 h.1, fun h => ?_⟩
  have := h.isCyclic_quotient hG.out
  exact ⟨injective_componentEulerCharacter ℚ h, surjective_componentEulerCharacter_rat⟩

end LieBurnsideRing

end TopComb
