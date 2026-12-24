module

public import TopComb.BurnsideRing.CartanCharacters
public import TauCeti.RepresentationTheory.Simple.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Irreducible representations as differences of two permutation representations

Let `V` be an irreducible representation of a finite group `G` over a field of characteristic zero,
and let `z` be a central involution of `G` which acts as `-1` on `V`. If a subgroup `C` which does
not contain `z` fixes a nonzero vector of `V`, and if `|G| ≤ 2 |C| dim V`, then
`[V] = [k[G/C]] - [k[G/CZ]]` with `Z = ⟨z⟩` (`of_eq_linearization_sub`). In fact the vector defines
an epimorphism `k[G/C] → V`, which together with the projection `k[G/C] → k[G/CZ]` gives an
epimorphism `k[G/C] → V ⊕ k[G/CZ]`, and the inequality shows that it is an isomorphism.
-/

@[expose] public section

noncomputable section

open MulAction CategoryTheory TauCeti Module

namespace TopComb.RitterSegal

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G]

section GSets

variable {X Y : Type*} [MulAction G X] [MulAction G Y] {V : FDRep k G} {φ : X → V} {π : X → Y}
  {z : G}

/-- The linear map `k[X] → V ⊕ k[Y]` with components the linear extension of `φ : X → V` and the
map induced by `π : X → Y`. -/
def permutationPairMap (φ : X → V) (π : X → Y) : MonoidAlgebra k X →ₗ[k] V × MonoidAlgebra k Y :=
  (MonoidAlgebra.basis X k).constr k fun x => (φ x, MonoidAlgebra.single (π x) 1)

omit [CharZero k] [MulAction G X] [MulAction G Y] in
/-- The value of `permutationPairMap` at a point of `X`. -/
theorem permutationPairMap_single (x : X) :
    permutationPairMap φ π (MonoidAlgebra.single x 1) = (φ x, MonoidAlgebra.single (π x) 1) := by
  rw [← MonoidAlgebra.basis_apply]
  exact (MonoidAlgebra.basis X k).constr_basis k _ x

omit [CharZero k] in
/-- `permutationPairMap` is equivariant if `φ` and `π` are. -/
theorem permutationPairMap_smul (hφ : ∀ (g : G) x, φ (g • x) = V.ρ g (φ x))
    (hπ : ∀ (g : G) x, π (g • x) = g • π x) (g : G) (a : MonoidAlgebra k X) :
    permutationPairMap φ π (Representation.ofMulAction k G X g a) =
      Representation.prod V.ρ (Representation.ofMulAction k G Y) g (permutationPairMap φ π a) := by
  refine LinearMap.congr_fun ((MonoidAlgebra.basis X k).ext
    (f₁ := permutationPairMap φ π ∘ₗ Representation.ofMulAction k G X g)
    (f₂ := Representation.prod V.ρ (Representation.ofMulAction k G Y) g ∘ₗ permutationPairMap φ π)
    fun x => ?_) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidAlgebra.basis_apply,
    Representation.ofMulAction_single, permutationPairMap_single, permutationPairMap_single, hφ, hπ]
  exact Prod.ext rfl (Representation.ofMulAction_single g (π x) 1).symm

/-- `permutationPairMap` is surjective if `V` is irreducible, `φ` is not zero, `π` is surjective,
and an element `z` acts as `-1` on `V` and trivially on `Y`. -/
theorem permutationPairMap_surjective [Simple V] (hφ : ∀ (g : G) x, φ (g • x) = V.ρ g (φ x))
    (hπ : ∀ (g : G) x, π (g • x) = g • π x) (hs : Function.Surjective π) (hz : V.ρ z = -1)
    (hY : ∀ y : Y, z • y = y) {x₀ : X} (h0 : φ x₀ ≠ 0) :
    Function.Surjective (permutationPairMap (k := k) φ π) := by
  let R := LinearMap.range (permutationPairMap (k := k) φ π)
  have h1 (x : X) : ((φ x, 0) : V × MonoidAlgebra k Y) ∈ R := by
    refine ⟨(2⁻¹ : k) • (MonoidAlgebra.single x 1 - MonoidAlgebra.single (z • x) 1), ?_⟩
    rw [map_smul, map_sub, permutationPairMap_single, permutationPairMap_single, hφ, hπ, hY, hz,
      Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero, LinearMap.neg_apply, one_apply_eq_self,
      sub_neg_eq_add, ← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let S : Subrepresentation (V.ρ : Representation k G V) :=
    ⟨R.comap (LinearMap.inl k V (MonoidAlgebra k Y)), fun g v ⟨a, ha⟩ =>
      ⟨Representation.ofMulAction k G X g a, by
        rw [permutationPairMap_smul hφ hπ, ha]
        exact Prod.ext rfl (map_zero (Representation.ofMulAction k G Y g))⟩⟩
  have hirr : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h => h0 (by
    have h2 : φ x₀ ∈ S.toSubmodule := h1 x₀
    rwa [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at h2)
  have h2 (v : V) : ((v, 0) : V × MonoidAlgebra k Y) ∈ R := by
    have h3 : v ∈ S.toSubmodule := by
      rw [hS, Subrepresentation.toSubmodule_top]
      exact Submodule.mem_top
    exact h3
  have h3 (b : MonoidAlgebra k Y) : ((0, b) : V × MonoidAlgebra k Y) ∈ R := by
    have h4 : (⊤ : Submodule k (MonoidAlgebra k Y)) ≤ R.comap (LinearMap.inr k V _) := by
      rw [← (MonoidAlgebra.basis Y k).span_eq, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hs y
      have h5 := R.sub_mem ⟨MonoidAlgebra.single x 1, permutationPairMap_single x⟩ (h1 x)
      rw [Prod.mk_sub_mk, sub_self, sub_zero] at h5
      rw [MonoidAlgebra.basis_apply]
      exact h5
    exact h4 Submodule.mem_top
  intro ⟨v, b⟩
  have h4 := R.add_mem (h2 v) (h3 b)
  rwa [Prod.mk_add_mk, add_zero, zero_add] at h4

/-- If moreover `|X| ≤ dim V + |Y|`, then `[V] = [k[X]] - [k[Y]]`. -/
theorem of_eq_permutationClass_sub [Finite G] [Finite X] [Finite Y] [Simple V]
    (hφ : ∀ (g : G) x, φ (g • x) = V.ρ g (φ x)) (hπ : ∀ (g : G) x, π (g • x) = g • π x)
    (hs : Function.Surjective π) (hz : V.ρ z = -1) (hY : ∀ y : Y, z • y = y) {x₀ : X}
    (h0 : φ x₀ ≠ 0) (hc : Nat.card X ≤ finrank k V + Nat.card Y) :
    (SplitK0.of V : repRing k G) =
      BurnsideRing.permutationClass k X - BurnsideRing.permutationClass k Y := by
  have fX : Module.Finite k (MonoidAlgebra k X) := .of_basis (MonoidAlgebra.basis X k)
  have fY : Module.Finite k (MonoidAlgebra k Y) := .of_basis (MonoidAlgebra.basis Y k)
  have hsurj := permutationPairMap_surjective hφ hπ hs hz hY h0
  have hd : finrank k (MonoidAlgebra k X) = finrank k (V × MonoidAlgebra k Y) := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hsurj)
    rwa [finrank_prod, finrank_eq_nat_card_basis (MonoidAlgebra.basis X k),
      finrank_eq_nat_card_basis (MonoidAlgebra.basis Y k)]
  let e : MonoidAlgebra k X ≃ₗ[k] V × MonoidAlgebra k Y :=
    LinearEquiv.ofBijective (permutationPairMap φ π)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hsurj, hsurj⟩
  let E : (Representation.ofMulAction k G X).Equiv
      (Representation.prod V.ρ (Representation.ofMulAction k G Y)) :=
    .mk e fun g => LinearMap.ext fun a => permutationPairMap_smul hφ hπ g a
  refine repRingCharacter_injective (funext fun g => ?_)
  have h1 := congrFun (Representation.char_iso E) g
  rw [Representation.char_prod, char_ofMulAction, char_ofMulAction] at h1
  rw [map_sub, Pi.sub_apply, BurnsideRing.character_permutationClass,
    BurnsideRing.character_permutationClass, BurnsideRing.fixedPointsSet_zpowers,
    BurnsideRing.fixedPointsSet_zpowers, repRingCharacter_of, eq_sub_iff_add_eq]
  exact h1.symm

end GSets

variable [Finite G]

/-- **An irreducible representation as a difference.** Let `V` be irreducible, `z` a central
involution which acts as `-1` on `V`, and `C` a subgroup which does not contain `z` and which fixes
a vector `v ≠ 0` of `V`. If `|G| ≤ 2 |C| dim V`, then `[V] = [k[G/C]] - [k[G/C⟨z⟩]]`. -/
theorem of_eq_linearization_sub (V : FDRep k G) [Simple V] {z : G} (hzc : z ∈ Subgroup.center G)
    (ho : orderOf z = 2) (hz : V.ρ z = -1) {C : Subgroup G} (hzC : z ∉ C) {v : V} (hv : v ≠ 0)
    (hC : ∀ c ∈ C, V.ρ c v = v) (hc : Nat.card G ≤ 2 * Nat.card C * finrank k V) :
    (SplitK0.of V : repRing k G) = BurnsideRing.linearization k G
      (BurnsideRing.classOf (G ⧸ C) - BurnsideRing.classOf (G ⧸ (C ⊔ Subgroup.zpowers z))) := by
  let D := C ⊔ Subgroup.zpowers z
  have hN : (Subgroup.zpowers z).Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hzc)
  have hdisj : C ⊓ Subgroup.zpowers z = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x ⟨hx, i, hi⟩ => ?_
    have hz2 : z ^ (2 : ℤ) = 1 := by exact_mod_cast ho ▸ pow_orderOf_eq_one z
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · rw [← hi]; simp [zpow_mul, hz2]
    · refine absurd ?_ hzC
      have : x = z := by rw [← hi]; simp [zpow_add, zpow_mul, hz2]
      exact this ▸ hx
  have hcard : Nat.card D = 2 * Nat.card C := by
    have h1 := Subgroup.card_mul_index ((Subgroup.zpowers z).subgroupOf D)
    have h2 : ((Subgroup.zpowers z).subgroupOf D).index = Nat.card C := by
      change (Subgroup.zpowers z).relIndex (C ⊔ Subgroup.zpowers z) = _
      rw [Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, inf_comm, hdisj,
        Subgroup.relIndex_bot_left]
    rw [h2, Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv, Nat.card_zpowers,
      ho] at h1
    exact h1.symm
  rw [map_sub, BurnsideRing.linearization_classOf, BurnsideRing.linearization_classOf]
  let φ : G ⧸ C → V := Quotient.lift (fun g : G => V.ρ g v) fun a b hab => by
    have h := hC _ (QuotientGroup.leftRel_apply.1 hab)
    change V.ρ a v = V.ρ b v
    conv_lhs => rw [← h]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let π : G ⧸ C → G ⧸ D := Subgroup.quotientMapOfLE le_sup_left
  refine of_eq_permutationClass_sub (φ := φ) (π := π) (z := z) (x₀ := ((1 : G) : G ⧸ C))
    ?_ ?_ ?_ hz ?_ ?_ ?_
  · intro g x
    induction x using QuotientGroup.induction_on with | H x => ?_
    change V.ρ (g * x) v = V.ρ g (V.ρ x v)
    rw [map_mul, mul_apply_eq_comp]
  · intro g x
    induction x using QuotientGroup.induction_on with | H x => rfl
  · intro y
    induction y using QuotientGroup.induction_on with | H y => exact ⟨(y : G ⧸ C), rfl⟩
  · intro y
    induction y using QuotientGroup.induction_on with | H y => ?_
    change ((z * y : G) : G ⧸ D) = y
    rw [← Subgroup.mem_center_iff.1 hzc y, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  · change V.ρ 1 v ≠ 0
    rwa [map_one, one_apply_eq_self]
  · have h1 := C.card_mul_index
    have h2 := D.card_mul_index
    rw [hcard] at h2
    change C.index ≤ finrank k V + D.index
    have hp : 0 < Nat.card C := Nat.card_pos
    have h3 : C.index = 2 * D.index := by
      refine Nat.eq_of_mul_eq_mul_left hp ?_
      rw [h1, ← h2]; ring
    have h4 : C.index ≤ 2 * finrank k V := by
      refine Nat.le_of_mul_le_mul_left ?_ hp
      rw [h1]; linarith
    omega

end TopComb.RitterSegal
