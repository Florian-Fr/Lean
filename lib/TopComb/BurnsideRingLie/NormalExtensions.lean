module

public import TopComb.BurnsideRingLie.Marks
public import TopComb.EulerCharacteristic.TorusAction

/-!
# Fixed point sets of extensions by tori and by groups of prime order

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(4.5)(i) (p. 252). Let `X`
be a compact `G`-ENR of a compact Lie group `G`, and let `H ⊴ K` be closed subgroups.

* `IsGENR.fixedEulerChar_eq_of_torus`: if `K/H` is a torus, then `χ(X^H) = χ(X^K)`;
* `IsGENR.fixedEulerChar_modEq_of_prime`: if `K/H` has prime order `p`, then
  `χ(X^H) ≡ χ(X^K) mod p`.

The quotient `K/H` acts on `X^H` with fixed point set `X^K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

universe u

namespace TopComb

open Cech

/-! ### Actions of a quotient group -/

section QuotientAction

variable {P C Z : Type*} [Group P] [Group C] [MulAction P Z] (π : P →* C)
  (hπ : Function.Surjective π) (htriv : ∀ p ∈ π.ker, ∀ z : Z, p • z = z)

/-- The action of `C` on `Z` for a surjective homomorphism `π : P → C` whose kernel acts trivially
on the `P`-space `Z`. -/
@[implicit_reducible]
def quotientAction : MulAction C Z :=
  have key : ∀ (p q : P) (z : Z), π p = π q → p • z = q • z := fun p q z h => by
    have := htriv (q⁻¹ * p) (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]) z
    rwa [mul_smul, inv_smul_eq_iff] at this
  { smul := fun c z => Function.surjInv hπ c • z
    one_smul := fun z => (key _ 1 z (by rw [Function.surjInv_eq hπ, map_one])).trans (one_smul P z)
    mul_smul := fun c d z => (key _ (Function.surjInv hπ c * Function.surjInv hπ d) z (by
      rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ])).trans
        (mul_smul _ _ _) }

/-- The element `π(k)` of the quotient group acts as `k`. -/
theorem quotientAction_smul (p : P) (z : Z) :
    letI := quotientAction π hπ htriv
    π p • z = p • z := by
  have := htriv (p⁻¹ * Function.surjInv hπ (π p))
    (by rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, inv_mul_cancel]) z
  rwa [mul_smul, inv_smul_eq_iff] at this

/-- The action of the quotient group has the same fixed points. -/
theorem fixedPoints_quotientAction :
    letI := quotientAction π hπ htriv
    fixedPoints C Z = fixedPoints P Z := by
  ext z
  exact ⟨fun h p => (quotientAction_smul π hπ htriv p z).symm.trans (h (π p)),
    fun h c => h (Function.surjInv hπ c)⟩

/-- The action of the quotient group is continuous. -/
theorem continuousSMul_quotientAction [TopologicalSpace P] [CompactSpace P] [TopologicalSpace C]
    [T2Space C] [TopologicalSpace Z] [ContinuousSMul P Z] (hc : Continuous π) :
    letI := quotientAction π hπ htriv
    ContinuousSMul C Z := by
  let _ := quotientAction π hπ htriv
  have hq : IsQuotientMap (Prod.map π id : P × Z → C × Z) :=
    ((hc.isProperMap.prodMap isProperMap_id).isClosedMap).isQuotientMap
      (hc.prodMap continuous_id) (hπ.prodMap Function.surjective_id)
  refine ⟨hq.continuous_iff.2 (continuous_smul.congr fun x => ?_)⟩
  exact (quotientAction_smul π hπ htriv x.1 x.2).symm

end QuotientAction

section Euler

variable {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P] {Z : Type u}
  [TopologicalSpace Z] [CompactSpace Z] [MulAction P Z]

/-- **Torus quotients**: let `P` act on the compact `P`-ENR `Z` through a torus. Then
`χ(Z^P) = χ(Z)`. -/
theorem IsGENR.eulerChar_fixedPoints_of_torus (hP : TopologicalGroup.IsFiniteDimRealLieGroup P)
    (h : IsGENR P Z) {n : ℕ} (π : P →* (Fin n → Circle)) (hπ : Function.Surjective π)
    (hc : Continuous π) (htriv : ∀ p ∈ π.ker, ∀ z : Z, p • z = z) :
    eulerChar (MulAction.fixedPoints P Z) ∅ = eulerChar Z ∅ := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  let _ := quotientAction π hπ htriv
  have := continuousSMul_quotientAction π hπ htriv hc
  have hst : ∀ z : Z, stabilizer (Fin n → Circle) z = (stabilizer P z).map π := fun z => by
    ext c
    obtain ⟨p, rfl⟩ := hπ c
    rw [mem_stabilizer_iff, quotientAction_smul π hπ htriv]
    refine ⟨fun hp => ⟨p, hp, rfl⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    rw [← quotientAction_smul π hπ htriv, ← hqp, quotientAction_smul π hπ htriv]
    exact hq
  have hfin : (range fun z : Z => stabilizer (Fin n → Circle) z).Finite := by
    have hF := h.finite_range_orbitTypeOf hP
    refine (hF.image fun o => (Quotient.out o : Subgroup P).map π).subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨orbitTypeOf P z, mem_range_self z, ?_⟩
    have hz : OrbitType.mk (Quotient.out (orbitTypeOf P z)) = OrbitType.mk (stabilizer P z) :=
      Quotient.out_eq _
    obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.1 hz
    dsimp only
    rw [hst, ← hg]
    ext c
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨g * q * g⁻¹, ⟨q, hq, rfl⟩, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by
        change π q = π (g * q * g⁻¹)
        rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩
  have := (eulerChar_fixedPoints_torus hfin isClosed_empty (fun g => by simp)
    h.isENR.cohomologyFG).2
  rw [← this]
  exact eulerChar_eq_of_homeomorph
    (Homeomorph.setCongr (fixedPoints_quotientAction π hπ htriv).symm) preimage_empty

/-- **Quotients of prime order**: let `P` act on the compact `P`-ENR `Z` through a group of prime
order `p`. Then `χ(Z^P) ≡ χ(Z) mod p`. -/
theorem IsGENR.eulerChar_fixedPoints_modEq_of_prime (h : IsGENR P Z) {p : ℕ} (hp : p.Prime)
    {C : Type*} [Group C] [TopologicalSpace C] [DiscreteTopology C] (hC : Nat.card C = p)
    (π : P →* C) (hπ : Function.Surjective π) (hc : Continuous π)
    (htriv : ∀ p ∈ π.ker, ∀ z : Z, p • z = z) :
    eulerChar (MulAction.fixedPoints P Z) ∅ ≡ eulerChar Z ∅ [ZMOD p] := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : Fact p.Prime := ⟨hp⟩
  have : Finite C := Nat.finite_of_card_ne_zero (hC ▸ hp.ne_zero)
  let _ := quotientAction π hπ htriv
  have := continuousSMul_quotientAction π hπ htriv hc
  obtain ⟨g, hg⟩ : ∃ g : C, g ≠ 1 := by
    have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (hC ▸ hp.one_lt)
    exact exists_ne 1
  have key := floyd_euler_modEq (G := C) (g := g) (A := (∅ : Set Z)) (fun g => by simp)
    (Smith.fieldCoeff.{0, u} (ZMod p)) isClosed_empty hC
    (fun x => mem_zpowers_of_prime_card hC hg) finitistic_of_compactSpace
    (tsum_rankENat_lt_top_of_gradedFG (gradedFG_cohomology_mod p h.isENR.cohomologyFG))
  have h' : IsENR (MulAction.fixedPoints C Z) := by
    have h₁ := (h.fixedPoints (⊤ : Subgroup P)).isENR
    refine h₁.of_homeomorph (Homeomorph.setCongr (Set.ext fun z => ?_))
    rw [fixedPoints_quotientAction π hπ htriv]
    exact ⟨fun hz p => hz p (Subgroup.mem_top p), fun hz p _ => hz p⟩
  have hcl : IsClosed (MulAction.fixedPoints C Z) := by
    rw [show MulAction.fixedPoints C Z = ⋂ c : C, {z | c • z = z} by
      ext; simp [mem_fixedPoints]]
    exact isClosed_iInter fun c => isClosed_eq (continuous_const_smul c) continuous_id
  have : CompactSpace (MulAction.fixedPoints C Z) := isCompact_iff_compactSpace.1 hcl.isCompact
  have h₂ : CohomologyFG (MulAction.fixedPoints C Z)
    (Subtype.val ⁻¹' (∅ : Set Z)) intCoeff.{u} := h'.cohomologyFG
  have h₃ : eulerChar (MulAction.fixedPoints P Z) ∅ =
      eulerChar (MulAction.fixedPoints C Z) (Subtype.val ⁻¹' (∅ : Set Z)) :=
    eulerChar_eq_of_homeomorph
      (Homeomorph.setCongr (fixedPoints_quotientAction π hπ htriv).symm) rfl
  rw [eulerChar_eq_mod p h.isENR.cohomologyFG, h₃, eulerChar_eq_mod p h₂]
  exact key

end Euler

/-! ### Extensions by tori and by groups of prime order -/

section Extension

variable {G : Type u} [Group G]

/-- **Extensions by tori**: `H` is a normal subgroup of `K` and `K/H` is a torus, that is, `H` is
the kernel of a continuous surjective homomorphism from `K` to a torus `(S¹)ⁿ`. -/
def IsTorusExtension [TopologicalSpace G] (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∃ (n : ℕ) (π : K →* (Fin n → Circle)),
    Continuous π ∧ Function.Surjective π ∧ π.ker = H.subgroupOf K

/-- **Extensions of prime order**: `H` is a normal subgroup of `K` of prime index `p`. -/
def IsPrimeExtension (p : ℕ) (H K : Subgroup G) : Prop :=
  p.Prime ∧ H ≤ K ∧ K ≤ Subgroup.normalizer (H : Set G) ∧ H.relIndex K = p

/-- If `K/H` is a torus, then `K` normalizes `H`. -/
theorem IsTorusExtension.le_normalizer [TopologicalSpace G] {H K : Subgroup G}
    (h : IsTorusExtension H K) : K ≤ Subgroup.normalizer (H : Set G) := by
  obtain ⟨hHK, n, π, -, -, hker⟩ := h
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hHK, ← hker]
  infer_instance

/-- For closed subgroups `H ≤ K` of a compact Hausdorff group, `H` is normal in `K` with quotient
isomorphic to a torus if and only if `IsTorusExtension H K`. -/
theorem isTorusExtension_iff [TopologicalSpace G] {H K : Subgroup G}
    (hK : IsCompact (K : Set G)) (hHK : H ≤ K) : IsTorusExtension H K ↔
      ∃ (_ : (H.subgroupOf K).Normal) (n : ℕ),
        Nonempty ((K ⧸ H.subgroupOf K) ≃ₜ* (Fin n → Circle)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  constructor
  · rintro ⟨-, n, π, hc, hs, hker⟩
    have hN : (H.subgroupOf K).Normal := hker ▸ inferInstance
    refine ⟨hN, n, ⟨?_⟩⟩
    let f : K ⧸ H.subgroupOf K →* (Fin n → Circle) :=
      QuotientGroup.lift _ π (hker.symm ▸ le_rfl)
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_one f).2 fun x hx => ?_, fun y => ?_⟩
      · induction x using QuotientGroup.induction_on with | H x => ?_
        exact (QuotientGroup.eq_one_iff x).2 (hker ▸ (MonoidHom.mem_ker.2 hx))
      · obtain ⟨x, rfl⟩ := hs y
        exact ⟨x, rfl⟩
    have hfc : Continuous f := continuous_quot_lift _ hc
    exact { MulEquiv.ofBijective f hf with
      continuous_toFun := hfc
      continuous_invFun := (Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := Equiv.ofBijective f hf) hfc) }
  · rintro ⟨hN, n, ⟨e⟩⟩
    refine ⟨hHK, n, (e.toMulEquiv.toMonoidHom).comp (QuotientGroup.mk' _),
      e.continuous.comp QuotientGroup.continuous_mk,
      e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
    ext x
    rw [MonoidHom.mem_ker]
    exact (e.map_eq_one_iff (x := (x : K ⧸ H.subgroupOf K))).trans (QuotientGroup.eq_one_iff x)

variable [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [CompactSpace X]
  [MulAction G X] {H K : Subgroup G}

/-- For `H ⊴ K` the group `K` acts on `X^H`, which is a compact `K`-ENR with fixed point set
`X^K`. -/
theorem IsGENR.exists_action_fixedPoints (h : IsGENR G X) (hHK : H ≤ K)
    (hn : K ≤ Subgroup.normalizer (H : Set G)) :
    ∃ _ : MulAction K (fixedSubMulAction H X), IsGENR K (fixedSubMulAction H X) ∧
      CompactSpace (fixedSubMulAction H X) ∧
      (∀ (k : K) (x : fixedSubMulAction H X), ((k • x : fixedSubMulAction H X) : X) =
        (k : G) • (x : X)) ∧
      eulerChar (MulAction.fixedPoints K (fixedSubMulAction H X)) ∅ = fixedEulerChar K X := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  let φ : K →* Subgroup.normalizer (H : Set G) := Subgroup.inclusion hn
  have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
  let _ : MulAction K (fixedSubMulAction H X) := MulAction.compHom _ φ
  refine ⟨inferInstance, (h.fixedPoints H).of_monoidHom φ hφ fun _ _ => rfl,
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := X)).isCompact,
    fun _ _ => rfl, ?_⟩
  exact eulerChar_eq_of_homeomorph (B := ∅)
    { toFun := fun z => ⟨z.1.1, fun k hk => congrArg Subtype.val (z.2 ⟨k, hk⟩)⟩
      invFun := fun z => ⟨⟨z.1, fun k hk => z.2 k (hHK hk)⟩, fun k => Subtype.ext (z.2 k k.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } preimage_empty

/-- **Extensions by tori do not change the Euler characteristic of the fixed point set** (tom Dieck,
*Transformation Groups*, Proposition IV.(4.5)(i) (p. 252), for a torus): `χ(X^H) = χ(X^K)` for a
compact `G`-ENR `X`, if `H ⊴ K` and `K/H` is a torus. -/
theorem IsGENR.fixedEulerChar_eq_of_torus [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hK : IsClosed (K : Set G)) (hHK : IsTorusExtension H K) :
    fixedEulerChar H X = fixedEulerChar K X := by
  obtain ⟨_, h₁, _, hval, h₂⟩ := h.exists_action_fixedPoints hHK.1 hHK.le_normalizer
  obtain ⟨hle, n, π, hc, hs, hker⟩ := hHK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  rw [← h₂, h₁.eulerChar_fixedPoints_of_torus (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hK)
    π hs hc fun k hk z => Subtype.ext ((hval k z).trans (z.2 k ?_))]
  · rfl
  · rw [hker] at hk
    exact hk

/-- **Extensions of prime order** (tom Dieck, *Transformation Groups*, Proposition IV.(4.5)(i)
(p. 252), for a group of prime order): `χ(X^H) ≡ χ(X^K) mod p` for a compact `G`-ENR `X`, if
`H ⊴ K` and `K/H` has prime order `p`. -/
theorem IsGENR.fixedEulerChar_modEq_of_prime [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {p : ℕ}
    (hHK : IsPrimeExtension p H K) : fixedEulerChar H X ≡ fixedEulerChar K X [ZMOD p] := by
  obtain ⟨hp, hle, hn, hp'⟩ := hHK
  have := hG.isTopologicalGroup
  obtain ⟨_, h₁, _, hval, h₂⟩ := h.exists_action_fixedPoints hle hn
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hN : (H.subgroupOf K).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 hn
  have hcl : IsClosed (H.subgroupOf K : Set K) := hH.preimage continuous_subtype_val
  have : (H.subgroupOf K).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex, hp']
    exact hp.ne_zero⟩
  have hop : IsOpen (H.subgroupOf K : Set K) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  have : DiscreteTopology (K ⧸ H.subgroupOf K) := QuotientGroup.discreteTopology hop
  rw [← h₂]
  refine (h₁.eulerChar_fixedPoints_modEq_of_prime hp (C := K ⧸ H.subgroupOf K) hp'
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) QuotientGroup.continuous_mk
    fun k hk z => Subtype.ext ((hval k z).trans (z.2 k ?_))).symm
  rwa [QuotientGroup.ker_mk'] at hk

end Extension

end TopComb
