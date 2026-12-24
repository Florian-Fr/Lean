module

public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
import TopComb.CompactLie.LieBridge
import TopComb.LieGroups.Finiteness.ConjugacyClasses
import TopComb.LieGroups.Finiteness.ConnectedSolvable
import TopComb.LieGroups.Finiteness.Jordan
import TopComb.LieGroups.Finiteness.QuotientLieGroup
import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# A uniform bound for the closed derived series

For a compact Lie group `G` there is a number `n` with `H⁽ⁿ⁾ = H_s` for all closed subgroups `H` of
`G` (`exists_forall_closedDerivedSeries_eq`), where `H⁽ⁿ⁾` is the closed derived series and `H_s` the
solvable residual.

* `closedDerivedSeries_eq_of_relIndex`: if `H` has a normal subgroup `A` of finite index `a` with
  `[A, A] ≤ C` for a closed connected subgroup `C ≤ H`, then `n = a + 2` suffices for `H`. In the
  solvable group `H/H_s` the image of `C` is a closed connected solvable group, hence abelian.
* `exists_forall_abelian_modulo_normal`: in a compact Lie group `N` there is a bound for the least
  index of such a subgroup `A`, for all closed normal subgroups `C` of `N` and all `H ≥ C` with `H/C`
  finite. This is Jordan's theorem for the groups `N/C`, whose dimensions and numbers of components
  are bounded.
* One applies this to the identity component `C` of `H` and to its normalizer `N`. Up to conjugation
  only finitely many `N` occur, by `finite_orbitType_normalizers`.

Reference: T. tom Dieck, *Transformation Groups* (1987), IV(6.8).
-/

@[expose] public section

open Topology Module Manifold
open scoped commutatorElement ContDiff

namespace TopComb

/-- In a solvable group `S` let `B` be a normal subgroup of finite index `b` and `D` an abelian
subgroup that contains `[B, B]`. Then the derived series of `S` is trivial from the term `b + 2`
on. -/
theorem derivedSeries_eq_bot_of_index {S : Type*} [Group S] [Group.IsSolvable S] {B D : Subgroup S}
    [B.Normal] (hB : B.index ≠ 0) (hBD : ⁅B, B⁆ ≤ D) (hD : ⁅D, D⁆ = ⊥) {n : ℕ}
    (hn : B.index + 2 ≤ n) : Subgroup.derivedSeries S n = ⊥ := by
  have hf : Finite (S ⧸ B) := Nat.finite_of_card_ne_zero hB
  obtain ⟨m, hm⟩ := Group.isSolvable_def (S ⧸ B) |>.1 inferInstance
  have h0 : ∀ k, derivedIter (⊤ : Subgroup (S ⧸ B)) k = Subgroup.derivedSeries (S ⧸ B) k := by
    intro k
    induction k with
    | zero => rw [derivedIter_zero, Subgroup.derivedSeries_zero]
    | succ k ih => rw [derivedIter_succ, Subgroup.derivedSeries_succ, ih]
  have h1 : Subgroup.derivedSeries (S ⧸ B) B.index = ⊥ := by
    rw [← h0, eq_bot_iff, ← hm, ← h0]
    rcases le_total m (Nat.card (S ⧸ B)) with h | h
    · exact derivedIter_antitone _ h
    · exact (derivedIter_eq_solvableResidual _ h).ge
  have h2 : Subgroup.derivedSeries S B.index ≤ B := by
    rwa [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective B), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at h1
  refine le_bot_iff.1 ((Subgroup.derivedSeries_antitone S hn).trans ?_)
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, ← hD]
  exact Subgroup.commutator_mono ((Subgroup.commutator_mono h2 h2).trans hBD)
    ((Subgroup.commutator_mono h2 h2).trans hBD)

section

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **A bound for one subgroup.** Let `H` be a closed subgroup of a compact Lie group, `A ≤ H` a
normal subgroup of finite index `a` and `C ≤ H` a closed connected subgroup with `[A, A] ≤ C`. Then
`H⁽ⁿ⁾ = H_s` for all `n ≥ a + 2`. -/
theorem closedDerivedSeries_eq_of_relIndex [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H A C : Subgroup G}
    (hH : IsClosed (H : Set G)) (hA : (A.subgroupOf H).Normal)
    (hAi : A.relIndex H ≠ 0) (hC : IsClosed (C : Set G)) (hCH : C ≤ H)
    (hCc : IsConnected (C : Set G)) (hAC : ⁅A, A⁆ ≤ C) {n : ℕ} (hn : A.relIndex H + 2 ≤ n) :
    closedDerivedSeries H n = closedSolvableResidual H := by
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hR := isClosed_closedSolvableResidual hH
  have := closedSolvableResidual_subgroupOf_normal H
  have hs := isSolvable_quotient_closedSolvableResidual hG hH
  refine le_antisymm ((closedDerivedSeries_le_iff hH hR).2 (derivedSeries_quotient_eq_bot_iff.1 ?_))
    (closedSolvableResidual_le_closedDerivedSeries H n)
  have hR' : IsClosed ((closedSolvableResidual H).subgroupOf H : Set H) :=
    hR.preimage continuous_subtype_val
  have hQ := isFiniteDimRealLieGroup_quotient hHL hR'
  have := hQ.t2Space
  let f := QuotientGroup.mk' ((closedSolvableResidual H).subgroupOf H)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hfc : Continuous f := QuotientGroup.continuous_mk
  have hBd : ((A.subgroupOf H).map f).index ∣ A.relIndex H := Subgroup.index_map_dvd _ hf
  have : ((A.subgroupOf H).map f).Normal := hA.map f hf
  have hC' : IsConnected (C.subgroupOf H : Set H) := by
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCc
    have h1 : (C.subgroupOf H : Set H) = Set.range (Subgroup.inclusion hCH) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2
    rw [h1]
    exact isConnected_range (continuous_inclusion hCH)
  refine derivedSeries_eq_bot_of_index (B := (A.subgroupOf H).map f) (D := (C.subgroupOf H).map f)
    (ne_zero_of_dvd_ne_zero hAi hBd) ?_ ?_
    ((Nat.add_le_add_right (Nat.le_of_dvd (Nat.pos_of_ne_zero hAi) hBd) 2).trans hn)
  · rw [← Subgroup.map_commutator]
    refine Subgroup.map_mono (Subgroup.commutator_le.2 fun a ha b hb => ?_)
    exact hAC (Subgroup.commutator_mem_commutator ha hb)
  · refine commutator_eq_bot_of_isConnected_of_isSolvable hQ ?_ ?_ inferInstance
    · exact ((hC.preimage continuous_subtype_val).isCompact.image hfc).isClosed
    · exact hC'.image _ hfc.continuousOn

/-- **Jordan's theorem modulo closed normal subgroups.** For every compact Lie group `N` there is a
number `b` such that for every closed normal subgroup `C` of `N` and every subgroup `H ≥ C` with
`H/C` finite, there is a normal subgroup `A` of `H` of index less than `b` with `[A, A] ≤ C`. -/
theorem exists_forall_abelian_modulo_normal (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, ∀ C : Subgroup G, C.Normal → IsClosed (C : Set G) → ∀ H : Subgroup G, C ≤ H →
      C.relIndex H ≠ 0 → ∃ A ≤ H, (A.subgroupOf H).Normal ∧ A.relIndex H ≠ 0 ∧
        A.relIndex H < b ∧ ⁅A, A⁆ ≤ C := by
  have hG' := hG
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG'
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  choose m hm using exists_forall_isJordanFamily_lieGroup
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
  have hfin : Finite (ConnectedComponents G) := by
    have h1 := (finiteIndex_iff_connectedComponentOfOne_le (L := G)
      (H := Subgroup.connectedComponentOfOne G) isClosed_connectedComponent).2 le_rfl
    have h2 := h1.index_ne_zero
    rw [index_connectedComponentOfOne] at h2
    exact Nat.finite_of_card_ne_zero h2
  refine ⟨Nat.card (ConnectedComponents G) * ∑ k ∈ Finset.range (d + 1), m k,
    fun C hCn hC H hCH hi => ?_⟩
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (𝓡 d) hC
  have := lieGroup_quotientOfIsClosed (𝓡 d) hC
  have hdim : finrank ℝ (Subgroup.QuotientModelSpace (𝓡 d) C) ≤ d := by
    simpa only [finrank_euclideanSpace_fin] using finrank_quotientModelSpace_le (𝓡 d) hC
  obtain ⟨A, hA⟩ := hm _ 𝓘(ℝ, Subgroup.QuotientModelSpace (𝓡 d) C) (G ⧸ C) rfl
  have hcard : Nat.card (ConnectedComponents (G ⧸ C)) ≤ Nat.card (ConnectedComponents G) :=
    Nat.card_le_card_of_surjective _ (Continuous.connectedComponentsMap_surjective
      (f := (QuotientGroup.mk : G → G ⧸ C)) QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective)
  have hA' := hA.mono_bound (Nat.mul_le_mul hcard (Finset.single_le_sum
    (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hdim))))
  let f := QuotientGroup.mk' C
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective C
  have hHF : (H.map f).comap f = H := by
    rw [QuotientGroup.comap_map_mk', sup_eq_right.2 hCH]
  have hF : Finite (H.map f) := by
    refine Nat.finite_of_card_ne_zero ?_
    have h1 : C.relIndex H = Nat.card (H.map f) := by
      rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_comap, MonoidHom.comap_bot,
        QuotientGroup.ker_mk']
    rwa [← h1]
  have hidx : ((A (H.map f)).comap f).relIndex H = (A (H.map f)).relIndex (H.map f) :=
    Subgroup.relIndex_comap _ _ _
  refine ⟨(A (H.map f)).comap f, (Subgroup.comap_mono (hA.le _)).trans hHF.le, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a ha x => ?_⟩
    exact (hA.normal (H.map f)).conj_mem ⟨f a, ⟨a, a.2, rfl⟩⟩ ha ⟨f x, ⟨x, x.2, rfl⟩⟩
  · rw [hidx]
    exact Nat.card_pos.ne'
  · rw [hidx]
    exact hA'.relIndex_lt _ hF
  · rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [← QuotientGroup.eq_one_iff]
    exact commutatorElement_eq_one_iff_mul_comm.2 (hA.comm _ hF _ ha _ hb)

/-- The identity component of a closed subgroup `H` of a compact Lie group, as a subgroup `C` of the
whole group: it is closed, connected, normal in `H` and of finite index in `H`. -/
theorem exists_identity_component (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ C ≤ H, IsClosed (C : Set G) ∧ IsConnected (C : Set G) ∧
      H ≤ Subgroup.normalizer (C : Set G) ∧ C.relIndex H ≠ 0 := by
  have := hG.isTopologicalGroup
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hle : (Subgroup.connectedComponentOfOne H).map H.subtype ≤ H := Subgroup.map_subtype_le _
  have hsub : ((Subgroup.connectedComponentOfOne H).map H.subtype).subgroupOf H =
      Subgroup.connectedComponentOfOne H :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  refine ⟨_, hle, ?_, ?_, ?_, ?_⟩
  · exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  · rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hle, hsub]
    refine ⟨fun a ha x => ?_⟩
    have h1 := (IsTopologicalGroup.continuous_conj x).image_connectedComponent_subset 1
      ⟨a, ha, rfl⟩
    simpa using h1
  · change (Subgroup.subgroupOf _ H).index ≠ 0
    rw [hsub]
    have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hHL
    exact ((finiteIndex_iff_connectedComponentOfOne_le (L := H)
      (H := Subgroup.connectedComponentOfOne H) isClosed_connectedComponent).2
        le_rfl).index_ne_zero

/-- **A uniform bound for the closed derived series.** For every compact Lie group `G` there is a
number `n` such that `H⁽ᵏ⁾ = H_s` for all closed subgroups `H` of `G` and all `k ≥ n`. -/
theorem exists_forall_closedDerivedSeries_eq [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ n : ℕ, ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ k, n ≤ k →
      closedDerivedSeries H k = closedSolvableResidual H := by
  -- the bound for the subgroups whose identity component is normal in `N`
  have hN : ∀ N : Subgroup G, IsClosed (N : Set G) → ∃ n : ℕ, ∀ H C : Subgroup G,
      IsClosed (H : Set G) → C ≤ H → H ≤ N → IsClosed (C : Set G) → IsConnected (C : Set G) →
      N ≤ Subgroup.normalizer (C : Set G) → C.relIndex H ≠ 0 → ∀ k, n ≤ k →
        closedDerivedSeries H k = closedSolvableResidual H := by
    intro N hNc
    have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hNc
    have : CompactSpace N := isCompact_iff_compactSpace.mp hNc.isCompact
    obtain ⟨b, hb⟩ := exists_forall_abelian_modulo_normal hNL
    refine ⟨b + 2, fun H C hH hCH hHN hC hCc hNC hi k hk => ?_⟩
    have hsub : ∀ {K : Subgroup G}, K ≤ N → (K.subgroupOf N).map N.subtype = K := fun h =>
      Subgroup.map_subgroupOf_eq_of_le h
    obtain ⟨A, hAH, hAn, hA0, hAb, hAC⟩ := hb (C.subgroupOf N)
      ((Subgroup.normal_subgroupOf_iff_le_normalizer (hCH.trans hHN)).2 hNC)
      (hC.preimage continuous_subtype_val) (H.subgroupOf N) (Subgroup.comap_mono hCH)
      (by rwa [Subgroup.relIndex_subgroupOf hHN])
    have hA1 : (A.map N.subtype).relIndex H = A.relIndex (H.subgroupOf N) := by
      conv_lhs => rw [← hsub hHN]
      exact Subgroup.relIndex_map_map_of_injective _ _ N.subtype_injective
    refine closedDerivedSeries_eq_of_relIndex hG hH (A := A.map N.subtype) (C := C) ?_ ?_ hC hCH hCc
      ?_ (by omega)
    · refine ⟨fun a ha x => ?_⟩
      obtain ⟨a', ha', h⟩ := ha
      refine ⟨⟨x, hHN x.2⟩ * a' * ⟨x, hHN x.2⟩⁻¹, ?_, ?_⟩
      · exact hAn.conj_mem ⟨a', hAH ha'⟩ ha' ⟨⟨x, hHN x.2⟩, x.2⟩
      · simpa using h
    · rwa [hA1]
    · rw [← Subgroup.map_commutator, ← hsub (hCH.trans hHN)]
      exact Subgroup.map_mono hAC
  choose! n hn using hN
  -- finitely many normalizers up to conjugation
  have hG' := hG
  have := hG.t2Space
  obtain ⟨-, d, cs, hd⟩ := hG'
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hd
  have hfin := finite_orbitType_normalizers (𝓡 d) (G := G)
  obtain ⟨𝒩, h𝒩, h𝒩j, h𝒩i⟩ := (Set.surjOn_image OrbitType.mk {N : Subgroup G | ∃ K : Subgroup G,
    IsClosed (K : Set G) ∧ IsConnected (K : Set G) ∧
      N = Subgroup.normalizer (K : Set G)}).exists_subset_injOn_image_eq
  have h𝒩f : 𝒩.Finite := Set.Finite.of_finite_image (h𝒩i ▸ hfin) h𝒩j
  refine ⟨∑ N ∈ h𝒩f.toFinset, n N, fun H hH k hk => ?_⟩
  obtain ⟨C, hCH, hC, hCc, hHC, hi⟩ := exists_identity_component hG hH
  obtain ⟨N, hN𝒩, hN⟩ : OrbitType.mk (Subgroup.normalizer (C : Set G)) ∈ OrbitType.mk '' 𝒩 := by
    rw [h𝒩i]
    exact ⟨_, ⟨C, hC, hCc, rfl⟩, rfl⟩
  obtain ⟨K, hK, -, rfl⟩ := h𝒩 hN𝒩
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hN.symm
  have hemb := isClosedEmbedding_conj (G := G) g
  have hinj : Function.Injective (Subgroup.map (MulAut.conj g).toMonoidHom) :=
    Subgroup.map_injective hemb.injective
  apply hinj
  rw [← closedDerivedSeries_map hemb, ← closedSolvableResidual_map_conj]
  refine hn _ (isClosed_normalizer hK) _ (C.map (MulAut.conj g).toMonoidHom) ?_
    (Subgroup.map_mono hCH) ?_ ?_ ?_ ?_ ?_ k ((Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (h𝒩f.mem_toFinset.2 hN𝒩)).trans hk)
  · exact hemb.isClosedMap _ hH
  · rw [← hg]
    exact Subgroup.map_mono hHC
  · exact hemb.isClosedMap _ hC
  · exact hCc.image _ hemb.continuous.continuousOn
  · rw [← hg]
    exact Subgroup.le_normalizer_map _
  · rwa [Subgroup.relIndex_map_map_of_injective _ _ hemb.injective]

end

end TopComb
