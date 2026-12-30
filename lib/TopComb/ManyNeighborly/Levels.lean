module

public import TopComb.ManyNeighborly.Pattern
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

/-!
# A large set of switches with the same weight

Take all k-subsets of the even labels and group them by the sum of their
elements. The largest class supplies the independent switches in the proof
of Theorem 1.2 of arXiv:2104.04476.
-/

@[expose] public section

open Finset

namespace TopComb.ManyNeighborly

variable {n k w : ℕ} {E : Finset (Finset ℕ)}

/-- A collection of positions at the same rank. -/
def AtWeight (n k w : ℕ) (E : Finset (Finset ℕ)) :=
  ∀ X ∈ E, Tag n k X ∧ weight X = w

/-- Constant in the exponent of the counting estimate. -/
def cost (k : ℕ) := 5 ^ k * k.factorial * (k + 1)

theorem cost_pos : 0 < cost k :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)) (Nat.succ_pos _)

private theorem group_size (hi : ∀ X ∈ E, Tag n k X) :
    ∃ w F, AtWeight n k w F ∧ E.card ≤ (n*k+1) * F.card := by
  let V := range (n*k+1)
  let count := fun w => (E.filter fun X => weight X = w).card
  have hn : V.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨w,_,hw⟩ := V.exists_max_image count hn
  refine ⟨w,E.filter (fun X => weight X = w),fun X hx => ?_,?_⟩
  · exact ⟨hi X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hm : (E : Set (Finset ℕ)).MapsTo weight V := by
    intro X hx
    have ht := hi _ hx
    have he := X.sum_le_card_nsmul id n (ht.hi)
    rw [ht.card,nsmul_eq_mul,mul_comm] at he
    exact mem_range.mpr (Nat.lt_succ_of_le he)
  rw [card_eq_sum_card_fiberwise hm]
  exact (V.sum_le_card_nsmul count (count w) hw).trans_eq
    (by simp [V,count])

private theorem even_tags (n k : ℕ) :
    ∃ E : Finset (Finset ℕ), E.card = (n/2).choose k ∧ ∀ X ∈ E, Tag n k X := by
  let f := fun i : ℕ => 2*i
  have hf : Function.Injective f := fun i j h => by unfold f at h; omega
  refine ⟨((range (n/2)).powersetCard k).image (image f),?_,?_⟩
  · rw [card_image_of_injective _ (image_injective hf),card_powersetCard,card_range]
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
  refine ⟨by rw [card_image_of_injective _ hf,hc],?_,?_⟩
  · intro i hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    unfold f at he
    omega
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have := mem_range.mp (hs ha)
  unfold f
  omega

/-- A common weight with at least `(n+2)^(k-1)/cost k` switches. -/
theorem many_switches (hk : 2 ≤ k) (hn : 4*k ≤ n) :
    ∃ w E, AtWeight n k w E ∧ (n+2) ^ (k-1) ≤ cost k * E.card := by
  obtain ⟨F,hc,hf⟩ := even_tags n k
  obtain ⟨w,E,he,hl⟩ := group_size hf
  rw [hc] at hl
  refine ⟨w,E,he,Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (n+1))⟩
  have h₁ : (n/2+1-k)^k ≤ k.factorial * (n/2).choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have h₂ : n*k+1 ≤ (n+2) * (k+1) := by rw [add_mul,mul_add]; omega
  calc
    (n+2) * (n+2)^(k-1) = (n+2)^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ (5 * (n/2+1-k))^k := Nat.pow_le_pow_left (by omega) _
    _ = 5^k * (n/2+1-k)^k := mul_pow _ _ _
    _ ≤ 5^k * (k.factorial * (n/2).choose k) := Nat.mul_le_mul_left _ h₁
    _ ≤ 5^k * (k.factorial * ((n+2) * (k+1) * E.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_right _ h₂)))
    _ = (n+2) * (cost k * E.card) := by unfold cost; ring

end TopComb.ManyNeighborly
