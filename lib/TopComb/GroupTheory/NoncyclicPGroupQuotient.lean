module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Subgroup.Order

/-!
# A non-cyclic `p`-group has a quotient `ℤ/p × ℤ/p`

A finite `p`-group which is not cyclic has two distinct subgroups `H₁ ≠ H₂` of index `p`
(Mathlib's `IsPGroup.not_isCyclic_iff_exists_ne_index_eq_prime`). They are normal, and
`G → G/H₁ × G/H₂` is onto because `H₁ ∩ H₂` has index `p²`. Hence
`G/(H₁ ∩ H₂) ≅ ℤ/p × ℤ/p` (`TopComb.exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic`).

This is Lemma III.(5.3) of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 211.
-/

@[expose] public section

namespace TopComb

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- The index of the intersection of two distinct subgroups of index `p` of a finite `p`-group
is `p²`. -/
theorem index_inf_eq_sq_of_ne (hG : IsPGroup p G) {H₁ H₂ : Subgroup G} (hne : H₁ ≠ H₂)
    (h₁ : H₁.index = p) (h₂ : H₂.index = p) : (H₁ ⊓ H₂).index = p ^ 2 := by
  have hle := Subgroup.index_inf_le (H := H₁) (K := H₂)
  rw [h₁, h₂] at hle
  have hdvd : p ∣ (H₁ ⊓ H₂).index := h₁ ▸ Subgroup.index_dvd_of_le inf_le_left
  obtain ⟨k, hk⟩ := IsPGroup.index hG (H₁ ⊓ H₂)
  have hne' : (H₁ ⊓ H₂).index ≠ p := by
    intro h
    have hrel := Subgroup.relIndex_mul_index (H := H₁ ⊓ H₂) (K := H₁) inf_le_left
    rw [h, h₁] at hrel
    have h1 : (H₁ ⊓ H₂).relIndex H₁ = 1 := by
      have := hp.out.pos
      nlinarith
    rw [Subgroup.relIndex_eq_one] at h1
    have hle₁ : H₁ ≤ H₂ := le_trans h1 inf_le_right
    have hrel₂ := Subgroup.relIndex_mul_index hle₁
    rw [h₁, h₂] at hrel₂
    have h2 : H₁.relIndex H₂ = 1 := by
      have := hp.out.pos
      nlinarith
    rw [Subgroup.relIndex_eq_one] at h2
    exact hne (le_antisymm hle₁ h2)
  rw [hk] at hle hdvd hne' ⊢
  have hp2 := hp.out.two_le
  rcases k with _ | _ | _ | k
  · simp at hdvd
    exact absurd hdvd (Nat.Prime.ne_one hp.out)
  · simp at hne'
  · rfl
  · exfalso
    have : p ^ (k + 3) = p * p * p ^ (k + 1) := by ring
    rw [this] at hle
    have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : p * p * 2 ≤ p * p * p ^ (k + 1) := by
      apply Nat.mul_le_mul_left
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

/-- **A non-cyclic finite `p`-group has a quotient isomorphic to `ℤ/p × ℤ/p`** (tom Dieck,
*Transformation Groups*, Lemma III.(5.3)). -/
theorem exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) :
    ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (G ⧸ N ≃* Multiplicative (ZMod p × ZMod p)) := by
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨H₁, H₂, hne, h₁, h₂⟩ := hG.not_isCyclic_iff_exists_ne_index_eq_prime.mp hnc
  have hn₁ : H₁.Normal := Subgroup.NormalizerCondition.normal_of_coatom _
    (Group.normalizerCondition_of_isNilpotent (G := G))
    (hG.isCoatom_iff_index_eq_prime.mpr h₁)
  have hn₂ : H₂.Normal := Subgroup.NormalizerCondition.normal_of_coatom _
    (Group.normalizerCondition_of_isNilpotent (G := G))
    (hG.isCoatom_iff_index_eq_prime.mpr h₂)
  let f : G →* (G ⧸ H₁) × (G ⧸ H₂) := (QuotientGroup.mk' H₁).prod (QuotientGroup.mk' H₂)
  have hker : f.ker = H₁ ⊓ H₂ := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  have hc₁ : Nat.card (G ⧸ H₁) = p := by rw [← Subgroup.index, h₁]
  have hc₂ : Nat.card (G ⧸ H₂) = p := by rw [← Subgroup.index, h₂]
  have hrange : Nat.card f.range = p ^ 2 := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, ← Subgroup.index,
      hker, index_inf_eq_sq_of_ne hG hne h₁ h₂]
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    apply Subgroup.eq_top_of_card_eq
    rw [hrange, Nat.card_prod, hc₁, hc₂, sq]
  refine ⟨f.ker, f.normal_ker, ⟨?_⟩⟩
  have hz : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (QuotientGroup.quotientKerEquivOfSurjective f hsurj).trans
    (((mulEquivOfPrimeCardEq hc₁ hz).prodCongr (mulEquivOfPrimeCardEq hc₂ hz)).trans
      (MulEquiv.prodMultiplicative (G := ZMod p) (H := ZMod p)).symm)

end TopComb
