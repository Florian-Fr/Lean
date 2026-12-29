module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.Index

/-! # Translations of the subsets of a finite group

A finite group `G` acts by left translation on its subsets with `t` elements. The number of such
subsets that are fixed by a subgroup `K` is a binomial coefficient if `|K|` divides `t`, and it
vanishes otherwise (`card_filter_le_stabilizer`). Burnside's lemma gives a congruence for the
numbers of elements of given order (`dvd_sum_choose_mul_card_orderOf`).

## References

* M. van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydin*, arXiv:1907.00513.
-/

@[expose] public section

namespace TopComb

open Finset
open scoped Pointwise

namespace SubsetTranslations

section Fibres

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- If all fibres of `q` have `c` elements, then the preimage of `U` has `c * |U|` elements. -/
theorem card_filter_mem_eq_mul (q : α → β) {c : ℕ} (hc : ∀ b, #{a | q a = b} = c) (U : Finset β) :
    #{a | q a ∈ U} = c * #U := by
  rw [card_eq_sum_card_fiberwise (f := q) (t := U) (by intro a ha; simpa using ha),
    sum_congr rfl (g := fun _ => c), sum_const, smul_eq_mul, mul_comm]
  intro b hb
  rw [← hc b, filter_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩

/-- If all fibres of `q : α → β` have `c > 0` elements, then the number of unions of fibres with
`c * d` elements is `choose |β| d`. -/
theorem card_filter_saturated [Fintype β] [DecidableEq α] (q : α → β) {c : ℕ}
    (hc : ∀ b, #{a | q a = b} = c) (h0 : 0 < c) (d : ℕ) :
    #{T ∈ powersetCard (c * d) (univ : Finset α) | ∀ a b, q a = q b → a ∈ T → b ∈ T} =
      (Fintype.card β).choose d := by
  rw [← card_univ, ← card_powersetCard]
  have hs : ∀ b, ∃ a, q a = b := fun b => by
    have := hc b ▸ h0
    obtain ⟨a, ha⟩ := card_pos.mp this
    exact ⟨a, by simpa using ha⟩
  have himg (T : Finset α) (hT : ∀ a b, q a = q b → a ∈ T → b ∈ T) :
      ({a | q a ∈ T.image q} : Finset α) = T := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨b, hb, h⟩ => hT b a h hb, fun h => ⟨a, h, rfl⟩⟩
  refine card_bij' (fun T _ => T.image q) (fun U _ => ({a | q a ∈ U} : Finset α)) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powersetCard_univ] at hT ⊢
    have := card_filter_mem_eq_mul q hc (T.image q)
    rw [himg T hT.2, hT.1] at this
    exact (Nat.eq_of_mul_eq_mul_left h0 this).symm
  · intro U hU
    simp only [mem_filter, mem_powersetCard_univ] at hU ⊢
    refine ⟨by rw [card_filter_mem_eq_mul q hc, hU], fun a b h ha => ?_⟩
    simpa [← h] using ha
  · intro T hT
    exact himg T (mem_filter.mp hT).2
  · intro U _
    ext b
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => (hs b).imp fun a ha => ⟨?_, ha⟩⟩
    rwa [ha]

end Fibres

section Group

variable {G : Type*} [Group G]

/-- A subset is fixed by the left translations by `K` if and only if it is a union of right cosets
of `K`. -/
theorem le_stabilizer_iff [DecidableEq G] (K : Subgroup G) (T : Finset G) :
    K ≤ MulAction.stabilizer G T ↔ ∀ k ∈ K, ∀ x ∈ T, k * x ∈ T := by
  constructor
  · intro h k hk x hx
    have h1 : k • T = T := h hk
    rw [← h1]
    exact smul_mem_smul_finset hx
  · intro h k hk
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_smul_finset k T).ge
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hy
    exact h k hk x hx

/-- An invariant finite set is divisible by every common divisor of the lengths of its orbits. -/
theorem dvd_card_of_dvd_index_stabilizer {X : Type*} [MulAction G X] {S : Finset X} {N : ℕ}
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hN : ∀ x ∈ S, N ∣ (MulAction.stabilizer G x).index) :
    N ∣ #S := by
  classical
  let q : X → Quotient (MulAction.orbitRel G X) := Quotient.mk _
  rw [card_eq_sum_card_image q S]
  refine dvd_sum fun b hb => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  convert hN x hx
  rw [MulAction.index_stabilizer, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [coe_filter, Set.mem_ofPred_eq]
  constructor
  · exact fun h => MulAction.orbitRel_apply.mp (Quotient.exact h.2)
  · intro h
    refine ⟨?_, Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩
    obtain ⟨g, rfl⟩ := h
    exact hS g x hx

variable [Fintype G]

/-- Every right coset of `K` has `|K|` elements. -/
theorem card_filter_mk_rightRel (K : Subgroup G) [DecidableEq (Quotient (QuotientGroup.rightRel K))]
    (b : Quotient (QuotientGroup.rightRel K)) :
    #{a : G | (Quotient.mk (QuotientGroup.rightRel K) a) = b} = Nat.card K := by
  classical
  induction b using Quotient.inductionOn with | _ x
  have h1 : #(K : Set G).toFinset = Nat.card K := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rfl
  rw [← h1, ← card_map (s := (K : Set G).toFinset) (mulRightEmbedding x)]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_map, Set.mem_toFinset, SetLike.mem_coe,
    mulRightEmbedding_apply, Quotient.eq, QuotientGroup.rightRel_apply]
  constructor
  · intro h
    exact ⟨a * x⁻¹, by simpa using K.inv_mem h, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    simpa using K.inv_mem hk

/-- **Fixed subsets.** The number of subsets of `G` with `t` elements that are fixed by the left
translations by `K` is `choose [G : K] (t / |K|)` if `|K|` divides `t`, and `0` otherwise. -/
theorem card_filter_le_stabilizer [DecidableEq G] (K : Subgroup G) (t : ℕ)
    [DecidablePred fun T : Finset G => K ≤ MulAction.stabilizer G T] :
    #{T ∈ powersetCard t (univ : Finset G) | K ≤ MulAction.stabilizer G T} =
      if Nat.card K ∣ t then K.index.choose (t / Nat.card K) else 0 := by
  classical
  let q : G → Quotient (QuotientGroup.rightRel K) := Quotient.mk _
  have hq := card_filter_mk_rightRel K
  have hsat (T : Finset G) :
      K ≤ MulAction.stabilizer G T ↔ ∀ a b, q a = q b → a ∈ T → b ∈ T := by
    rw [le_stabilizer_iff]
    constructor
    · intro h a b hab ha
      have h1 : b * a⁻¹ ∈ K := QuotientGroup.rightRel_apply.mp (Quotient.exact hab)
      simpa using h _ h1 a ha
    · intro h k hk x hx
      refine h x _ (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)) hx
      simpa using hk
  have h0 : 0 < Nat.card K := Nat.card_pos
  simp only [hsat]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    rw [card_filter_saturated q hq h0, Nat.mul_div_cancel_left _ h0, Subgroup.index,
      ← Nat.card_eq_fintype_card,
      Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel K)]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun T hT hs => h ?_)
    rw [mem_powersetCard_univ] at hT
    refine ⟨#(T.image q), ?_⟩
    rw [← card_filter_mem_eq_mul q hq, ← hT]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, h⟩ => hs b a h hb⟩

/-- `choose (d * m) d = m * choose (d * m - 1) (d - 1)`. -/
theorem choose_mul_eq {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (d * m).choose d = m * (d * m - 1).choose (d - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by lia⟩
  obtain ⟨k, hk⟩ : ∃ k, (e + 1) * m = k + 1 := ⟨(e + 1) * m - 1, by have := Nat.mul_pos hd hm; lia⟩
  have := Nat.add_one_mul_choose_eq k e
  rw [hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [← hk, mul_assoc, mul_comm (_ : ℕ) (e + 1)] at this
  rw [← hk]
  exact (Nat.eq_of_mul_eq_mul_left hd this).symm

/-- **Burnside's lemma for the subsets with `t` elements.** If `|G| = t * m`, then `t` divides
`∑_{d ∣ t} choose (d * m - 1) (d - 1) * χ (t / d)`, where `χ k` is the number of elements of order
`k`. Proposition 2.1 of arXiv:1907.00513 (M. van der Lee). -/
theorem dvd_sum_choose_mul_card_orderOf {t m : ℕ} (hG : Fintype.card G = t * m) :
    t ∣ ∑ d ∈ t.divisors, (d * m - 1).choose (d - 1) * #{g : G | orderOf g = t / d} := by
  classical
  have h0 : 0 < t * m := hG ▸ Fintype.card_pos
  have ht : 0 < t := Nat.pos_of_mul_pos_right h0
  have hm : 0 < m := Nat.pos_of_mul_pos_left h0
  let X := Set.powersetCard G t
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hfix (g : G) : Fintype.card (MulAction.fixedBy X g) =
      if orderOf g ∣ t then (Subgroup.zpowers g).index.choose (t / orderOf g) else 0 := by
    rw [← Nat.card_zpowers, ← card_filter_le_stabilizer, ← Fintype.card_coe]
    have h1 (T : Finset G) : Subgroup.zpowers g ≤ MulAction.stabilizer G T ↔ g • T = T := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    refine Fintype.card_congr ⟨fun T => ⟨T.1.1, ?_⟩, fun T => ⟨⟨T.1, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [mem_filter, mem_powersetCard_univ, h1]
      exact ⟨T.1.2, congrArg Subtype.val T.2⟩
    · exact mem_powersetCard_univ.mp (mem_filter.mp T.2).1
    · exact Subtype.ext ((h1 _).mp (mem_filter.mp T.2).2)
    · exact fun T => rfl
    · exact fun T => rfl
  have hsum : ∑ g : G, Fintype.card (MulAction.fixedBy X g) =
      m * ∑ d ∈ t.divisors, (d * m - 1).choose (d - 1) * #{g : G | orderOf g = t / d} := by
    rw [sum_congr rfl fun g _ => hfix g, ← sum_filter,
      ← sum_fiberwise_of_maps_to (g := fun g : G => t / orderOf g) (t := t.divisors)
        fun g hg => Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (mem_filter.mp hg).2, ht.ne'⟩, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdt := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hset : ({g ∈ ({g : G | orderOf g ∣ t} : Finset G) | t / orderOf g = d} : Finset G) =
        ({g : G | orderOf g = t / d} : Finset G) := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact (Nat.div_div_self h ht.ne').symm
      · intro h
        rw [h]
        exact ⟨Nat.div_dvd_of_dvd hdt, Nat.div_div_self hdt ht.ne'⟩
    rw [hset, sum_congr rfl (g := fun _ => m * (d * m - 1).choose (d - 1)), sum_const,
      smul_eq_mul]
    · ring
    · intro g hg
      have hg' : orderOf g = t / d := (mem_filter.mp hg).2
      have h2 : (Subgroup.zpowers g).index = d * m := by
        have h3 := (Subgroup.zpowers g).card_mul_index
        rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hG, hg'] at h3
        refine Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd ht hdt) hd0) (h3.trans ?_)
        rw [← mul_assoc, Nat.div_mul_cancel hdt]
      rw [h2, hg', Nat.div_div_self hdt ht.ne', choose_mul_eq hd0 hm]
  rw [hsum, hG] at hb
  exact ⟨_, Nat.eq_of_mul_eq_mul_left hm (hb.trans (by ring :
    _ = m * (t * Fintype.card (Quotient (MulAction.orbitRel G X)))))⟩

end Group

end SubsetTranslations

end TopComb
