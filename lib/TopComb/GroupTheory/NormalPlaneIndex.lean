module

public import TopComb.GroupTheory.NormalPlaneTwo
import Mathlib.Tactic.IntervalCases

/-!
# Cyclic subgroups of index two

In the two-group case of tom Dieck III(5.11), elements outside a maximal
cyclic normal subgroup invert the elements of order four in it. Their products
therefore belong to the cyclic subgroup. The square of any outside element and
the product of a generator with its conjugate are fixed by the outside action,
so are each either one or the central involution.
-/

@[expose] public section

namespace TopComb.NormalPlane

open Subgroup

variable {G : Type*} [Group G] [Finite G] {A : Subgroup G} [IsCyclic A] [A.Normal]
    {z x d : G}

omit [A.Normal] in
private theorem moves_four (hcen : centralizer (four A : Set G) = A)
    (hz : z ∈ A) (ho : orderOf z = 2) (hc : z ∈ center G) (hx : x ∉ A) :
    ∃ b ∈ A, orderOf b = 4 := by
  have hn : x ∉ centralizer (four A : Set G) := hcen.symm ▸ hx
  rw [mem_centralizer_iff] at hn
  push Not at hn
  obtain ⟨b,hb,hm⟩ := hn
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (show b ^ 4 = 1 from hb.2)
  have hne : ¬ orderOf b ∣ 2 := by
    intro h
    have hbc : b ∈ center G := zpowers_le.mpr hc
      (mem_line hz ho hb.1 (orderOf_dvd_iff_pow_eq_one.mp h))
    exact hm (mem_center_iff.mp hbc x).symm
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hd
  refine ⟨b,hb.1,?_⟩
  rw [he] at hne ⊢
  interval_cases k <;> first | rfl | exact (hne (by decide)).elim

private theorem conjugates_four (hcen : centralizer (four A : Set G) = A)
    (hd : d ∈ A) (ho : orderOf d = 4) (hx : x ∉ A) : MulAut.conj x d = d⁻¹ := by
  classical
  let t := MulAut.conj x d
  have ht : t ∈ A := Normal.conj_mem d hd x
  have hto : orderOf t = 4 := ((MulAut.conj x).orderOf_eq d).trans ho
  have hne : t ≠ d := by
    intro he
    apply hx
    rw [← hcen, mem_centralizer_iff]
    intro y hy
    have hy' := mem_zpowers_of_order_dvd hy.1 hd
      (ho.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr (show y ^ 4 = 1 from hy.2))
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy'
    have hcom : Commute x d := (mul_inv_eq_iff_eq_mul.mp he)
    exact hcom.symm.zpow_left k
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
    (mem_zpowers_of_order_dvd ht hd (hto.trans ho.symm).dvd))
  rw [Finset.mem_range,ho] at hk
  change t = d⁻¹
  rw [← he] at hto ⊢
  interval_cases k
  · simp at hto
  · exact (hne (by simpa using he.symm)).elim
  · rw [orderOf_pow,ho] at hto
    contradiction
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd

theorem cyclic_index_two (hcen : centralizer (four A : Set G) = A)
    (hz : z ∈ A) (ho : orderOf z = 2) (hc : z ∈ center G) (hx : x ∉ A) :
    A.index = 2 ∧ x ^ 2 ∈ A ∧ 4 ∣ Nat.card A := by
  obtain ⟨b,hb,hb4⟩ := moves_four hcen hz ho hc hx
  have hm (y : G) (hy : y ∉ A) : x * y ∈ A := by
    rw [← hcen, mem_centralizer_iff]
    intro a ha
    have hfix : MulAut.conj (x * y) b = b := by
      rw [map_mul, MulAut.mul_apply, conjugates_four hcen hb hb4 hy, map_inv,
        conjugates_four hcen hb hb4 hx, inv_inv]
    have hcom : Commute (x * y) b := mul_inv_eq_iff_eq_mul.mp hfix
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (mem_zpowers_of_order_dvd ha.1 hb
      (hb4.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr (show a ^ 4 = 1 from ha.2)))
    exact hcom.symm.zpow_left k
  refine ⟨index_eq_two_iff'.mpr ⟨x, fun y => ?_⟩, by rw [sq]; exact hm _ hx, ?_⟩
  · by_cases hy : y ∈ A
    · exact Or.inr ⟨hy, fun h => hx ((A.mul_mem_cancel_right hy).mp h)⟩
    · exact Or.inl ⟨hm y hy, hy⟩
  · rw [← hb4, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le (zpowers_le.mpr hb)

/-- Only the identity and the central involution can be fixed inside the
cyclic subgroup by conjugation by an outside element. -/
theorem fixed_in_cyclic (hG : IsPGroup 2 G) (hcen : centralizer (four A : Set G) = A)
    (hz : z ∈ A) (ho : orderOf z = 2) (hx : x ∉ A)
    (hd : d ∈ A) (h : Commute x d) : d = 1 ∨ d = z := by
  classical
  have hs : d ^ 2 = 1 := by
    by_contra hn
    obtain ⟨k,hk⟩ := fourth_power_element hG hn
    have hinv := conjugates_four hcen (A.pow_mem hd k) hk hx
    rw [MulAut.conj_apply, (h.pow_right k).eq, mul_inv_cancel_right] at hinv
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr (show (d ^ k) ^ 2 = 1 by
      rw [sq]
      exact (congrArg (· * d ^ k) hinv).trans (inv_mul_cancel _))
    rw [hk] at hdvd
    contradiction
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (mem_line hz ho hd hs))
  rw [Finset.mem_range,ho] at hk
  interval_cases k
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr (by simpa using he.symm)

end TopComb.NormalPlane
