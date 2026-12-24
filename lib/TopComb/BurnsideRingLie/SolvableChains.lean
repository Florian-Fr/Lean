module

public import TopComb.BurnsideRingLie.NormalExtensions
public import TopComb.TransformationGroups.SubgroupSpaceContinuity.DerivedSubgroups

/-!
# Chains from the solvable residual to a subgroup

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), proofs of Proposition IV.(7.1) (p. 267)
and Theorem IV.(7.5) (p. 268). Let `H_s` be the smallest closed normal subgroup of the closed
subgroup `H` of a compact Lie group with solvable quotient. There is a finite chain of closed
subgroups `H_s = K₀ ⊴ K₁ ⊴ ⋯ ⊴ K_r = H` such that every quotient `K_{i+1}/K_i` is a torus or a
group of prime order. `solvableResidual_chain` states this as an induction principle: a reflexive
and transitive relation between closed subgroups which holds for extensions by tori and by groups
of prime order relates `H_s` and `H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

open scoped commutatorElement

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A relation between closed subgroups that is reflexive, transitive, and holds for extensions by
tori and by groups of prime order. -/
structure IsSolvableChainRelation (R : SubgroupSpace G → SubgroupSpace G → Prop) : Prop where
  refl : ∀ H, R H H
  trans : ∀ H K L, R H K → R K L → R H L
  torus : ∀ H K : SubgroupSpace G, IsTorusExtension H.toSubgroup K.toSubgroup → R H K
  prime : ∀ (p : ℕ) (H K : SubgroupSpace G), IsPrimeExtension p H.toSubgroup K.toSubgroup → R H K

variable {R : SubgroupSpace G → SubgroupSpace G → Prop}

section Finite

omit [TopologicalSpace G] in
/-- If `C ≤ K` contains the commutators of `K` and has finite index `≠ 1` in `K`, then there is a
subgroup `C ≤ L ≤ K` such that `C` has prime index in `L`. -/
theorem exists_isPrimeExtension {C K : Subgroup G} (hCK : C ≤ K) (hcomm : ⁅K, K⁆ ≤ C)
    (hfin : C.relIndex K ≠ 0) (hne : C.relIndex K ≠ 1) :
    ∃ (p : ℕ) (L : Subgroup G), IsPrimeExtension p C L ∧ L ≤ K := by
  have hN : (C.subgroupOf K).Normal := ⟨fun c hc k => by
    have h : ⁅(k : G), (c : G)⁆ ∈ C := hcomm (Subgroup.commutator_mem_commutator k.2 c.2)
    have := mul_mem h (Subgroup.mem_subgroupOf.1 hc)
    rw [Subgroup.mem_subgroupOf]
    simpa [commutatorElement_def] using this⟩
  have hKn := (Subgroup.normal_subgroupOf_iff_le_normalizer hCK).1 hN
  have : Finite (K ⧸ C.subgroupOf K) := Nat.finite_of_card_ne_zero hfin
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := K ⧸ C.subgroupOf K) p hpd
  let L' : Subgroup K := (Subgroup.zpowers q).comap (QuotientGroup.mk' (C.subgroupOf K))
  have hCL' : C.subgroupOf K ≤ L' := fun x hx => by
    change ((x : K ⧸ C.subgroupOf K)) ∈ Subgroup.zpowers q
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem _
  have hCL : C ≤ L'.map K.subtype := fun x hx => ⟨⟨x, hCK hx⟩, hCL' hx, rfl⟩
  have hLK : L'.map K.subtype ≤ K := Subgroup.map_subtype_le _
  refine ⟨p, L'.map K.subtype, ⟨hp, hCL, hLK.trans hKn, ?_⟩, hLK⟩
  have h₁ : (C.subgroupOf K).map K.subtype = C := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hCK]
  calc C.relIndex (L'.map K.subtype)
      = ((C.subgroupOf K).map K.subtype).relIndex (L'.map K.subtype) := by rw [h₁]
    _ = (C.subgroupOf K).relIndex L' :=
        Subgroup.relIndex_map_map_of_injective _ _ K.subtype_injective
    _ = ((⊥ : Subgroup (K ⧸ C.subgroupOf K)).comap (QuotientGroup.mk' _)).relIndex
          ((Subgroup.zpowers q).comap (QuotientGroup.mk' _)) := by
        rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    _ = (⊥ : Subgroup (K ⧸ C.subgroupOf K)).relIndex (Subgroup.zpowers q) := by
        rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
          (QuotientGroup.mk'_surjective _)]
    _ = p := by rw [Subgroup.relIndex_bot_left, Nat.card_zpowers, hq]

end Finite

variable [IsTopologicalGroup G]

/-- A subgroup which contains a closed subgroup of finite index is closed. -/
theorem isClosed_of_relIndex_ne_zero {C L : Subgroup G} (hC : IsClosed (C : Set G)) (hCL : C ≤ L)
    (hfin : C.relIndex L ≠ 0) : IsClosed (L : Set G) := by
  have : Finite (L ⧸ C.subgroupOf L) := Nat.finite_of_card_ne_zero hfin
  have : (L : Set G) = ⋃ q : L ⧸ C.subgroupOf L, (fun h => (q.out : G) * h) '' C := by
    ext x
    simp only [mem_iUnion, mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      have hq : ((((⟨x, hx⟩ : L) : L ⧸ C.subgroupOf L).out : L) : L ⧸ C.subgroupOf L) =
        (⟨x, hx⟩ : L) := Quotient.out_eq _
      exact ⟨((⟨x, hx⟩ : L) : L ⧸ C.subgroupOf L), _,
        Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hq), by simp⟩
    · rintro ⟨q, h, hh, rfl⟩
      exact mul_mem q.out.2 (hCL hh)
  rw [this]
  exact isClosed_iUnion_of_finite fun q => (Homeomorph.mulLeft (q.out : G)).isClosedMap _ hC

/-- Finite abelian quotients. -/
theorem IsSolvableChainRelation.of_finite (hR : IsSolvableChainRelation R) (n : ℕ) :
    ∀ C K : SubgroupSpace G, C ≤ K → ⁅K.toSubgroup, K.toSubgroup⁆ ≤ C.toSubgroup →
      C.toSubgroup.relIndex K.toSubgroup ≠ 0 → C.toSubgroup.relIndex K.toSubgroup ≤ n →
        R C K := by
  induction n with
  | zero => exact fun C K _ _ h h' => absurd (Nat.le_zero.1 h') h
  | succ n ih =>
    intro C K hCK hcomm hfin hn
    by_cases h1 : C.toSubgroup.relIndex K.toSubgroup = 1
    · obtain rfl : C = K := le_antisymm hCK (Subgroup.relIndex_eq_one.1 h1)
      exact hR.refl C
    · obtain ⟨p, L, hL, hLK⟩ := exists_isPrimeExtension hCK hcomm hfin h1
      have hcl : IsClosed (L : Set G) := isClosed_of_relIndex_ne_zero C.isClosed hL.2.1
        (hL.2.2.2 ▸ hL.1.ne_zero)
      have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hL.2.1 hLK
      rw [hL.2.2.2] at hmul
      change p * L.relIndex K.toSubgroup = C.toSubgroup.relIndex K.toSubgroup at hmul
      have h0 : L.relIndex K.toSubgroup ≠ 0 := fun h => hfin (hmul.symm.trans (by rw [h, mul_zero]))
      refine hR.trans C (.mk L hcl) K (hR.prime p _ _ hL)
        (ih _ _ hLK (hcomm.trans hL.2.1) h0 ?_)
      have := hL.1.two_le
      have : 0 < L.relIndex K.toSubgroup := Nat.pos_of_ne_zero h0
      change L.relIndex K.toSubgroup ≤ n
      nlinarith

variable [CompactSpace G]

/-- **Abelian quotients**: a compact abelian Lie group is an extension of a torus by a finite
abelian group. -/
theorem IsSolvableChainRelation.of_commutator_le (hR : IsSolvableChainRelation R)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : SubgroupSpace G} (hHK : H ≤ K)
    (hcomm : ⁅K.toSubgroup, K.toSubgroup⁆ ≤ H.toSubgroup) : R H K := by
  have := hG.t2Space
  let N := H.toSubgroup.subgroupOf K.toSubgroup
  have hNc : IsClosed (N : Set K.toSubgroup) := H.isClosed.preimage continuous_subtype_val
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isClosed.isCompact
  have hN : N.Normal := ⟨fun c hc k => by
    have h : ⁅(k : G), (c : G)⁆ ∈ H.toSubgroup :=
      hcomm (Subgroup.commutator_mem_commutator k.2 c.2)
    have := mul_mem h (Subgroup.mem_subgroupOf.1 hc)
    rw [Subgroup.mem_subgroupOf]
    simpa [commutatorElement_def] using this⟩
  have hQ : TopologicalGroup.IsFiniteDimRealLieGroup (K.toSubgroup ⧸ N) :=
    isFiniteDimRealLieGroup_quotient (G := K.toSubgroup) (N := N)
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K.toSubgroup K.isClosed) hNc
  have hab : ∀ x y : K.toSubgroup ⧸ N, x * y = y * x := fun x y => by
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    have : ⁅((y : G))⁻¹, ((x : G))⁻¹⁆ ∈ H.toSubgroup :=
      hcomm (Subgroup.commutator_mem_commutator (inv_mem y.2) (inv_mem x.2))
    simpa [commutatorElement_def, mul_assoc] using this
  -- the preimage `P` of the identity component of `K/H`
  obtain ⟨C, -, hC, hCconn, -, hCfin⟩ :=
    exists_identity_component hQ (H := ⊤) isClosed_univ
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCconn
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : IsMulCommutative C := ⟨⟨fun x y => Subtype.ext (hab x y)⟩⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hQ C hC)
  let S : Subgroup K.toSubgroup := C.comap (QuotientGroup.mk' N)
  have hSc : IsClosed (S : Set K.toSubgroup) := hC.preimage QuotientGroup.continuous_mk
  let P : SubgroupSpace G :=
    .mk (S.map K.toSubgroup.subtype) (K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hSc)
  have hPK : P ≤ K := Subgroup.map_subtype_le S
  have hHP : H ≤ P := fun x hx => ⟨⟨x, hHK hx⟩, by
    change (((⟨x, hHK hx⟩ : K.toSubgroup) : K.toSubgroup ⧸ N)) ∈ C
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hx)]
    exact one_mem _, rfl⟩
  have hPS : P.toSubgroup.subgroupOf K.toSubgroup = S :=
    Subgroup.comap_map_eq_self_of_injective K.toSubgroup.subtype_injective S
  refine hR.trans H P K (hR.torus H P ⟨hHP, d, ?_⟩)
    (hR.of_finite _ P K hPK (hcomm.trans hHP) ?_ le_rfl)
  · let j : P.toSubgroup →* K.toSubgroup := Subgroup.inclusion hPK
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hjC : ∀ p, (QuotientGroup.mk' N).comp j p ∈ C := by
      rintro ⟨_, ⟨n, hn, rfl⟩⟩
      exact hn
    let k : P.toSubgroup →* C := ((QuotientGroup.mk' N).comp j).codRestrict C hjC
    refine ⟨e.toMulEquiv.toMonoidHom.comp k,
      e.continuous.comp ((QuotientGroup.continuous_mk.comp hj).subtype_mk _), ?_, ?_⟩
    · refine e.surjective.comp fun c => ?_
      obtain ⟨q, hq⟩ := c
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨n, ⟨n, hq, rfl⟩⟩, rfl⟩
    · ext p
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      refine (e.map_eq_one_iff (x := k p)).trans ?_
      rw [Subtype.ext_iff]
      exact (QuotientGroup.eq_one_iff (j p)).trans Subgroup.mem_subgroupOf
  · change (P.toSubgroup.subgroupOf K.toSubgroup).index ≠ 0
    rw [hPS, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
    rwa [Subgroup.relIndex_top_right] at hCfin

/-- **The chain from `H_s` to `H`** (tom Dieck, *Transformation Groups*, proofs of Proposition
IV.(7.1) (p. 267) and Theorem IV.(7.5) (p. 268)): a reflexive and transitive relation between closed
subgroups of a compact Lie group which holds for extensions by tori and by groups of prime order
relates `H_s` and `H`. -/
theorem IsSolvableChainRelation.solvableResidual (hR : IsSolvableChainRelation R)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : SubgroupSpace G) :
    R H.solvableResidual H := by
  obtain ⟨n, hn⟩ := SubgroupSpace.exists_closedDerived_eq_solvableResidual hG
  rw [← hn]
  clear hn
  induction n with
  | zero => exact hR.refl H
  | succ n ih =>
    refine hR.trans _ _ _ (hR.of_commutator_le hG ?_ ?_) ih
    · exact closedDerivedSeries_antitone H.isClosed (Nat.le_succ n)
    · exact Subgroup.le_topologicalClosure _

end TopComb
