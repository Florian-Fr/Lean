module

public import Mathlib.Algebra.Order.Ring.GeomSum
public import TopComb.Combinatorics.SpreadFamilies
public import TopComb.Combinatorics.Sunflowers

/-!
# Sunflowers in families of bounded VC dimension

By a conjecture of P. Erdős and R. Rado, a family of more than `K(r) ^ ℓ` sets with `ℓ` elements
contains an `r`-sunflower. G. Ge, J. Wang, Z. Xu and X. Zhao prove it for families of bounded VC
dimension, with `K = 50 d r` for VC dimension at most `d`.

* `TopComb.exists_isSunflower_of_vcDim_le`: every family of more than `(50 d r) ^ ℓ` sets with `ℓ`
  elements and VC dimension at most `d` contains an `r`-sunflower;
* `TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le` and
  `TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le`: a family of sets with at most `ℓ`
  elements, VC dimension at most `d` and no `r`-sunflower has at most `∑_{k ≤ ℓ} (50 d r) ^ k`
  members, and this is less than `2 (50 d r) ^ ℓ`.

The VC dimension is `Finset.vcDim`. The families are finite families of finite subsets of an
arbitrary type.

## References

* G. Ge, J. Wang, Z. Xu, X. Zhao, *Bounded VC-dimension implies the Erdős–Rado sunflower
  conjecture*, arXiv:2609.18995.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α : Type*} [DecidableEq α] {𝓗 : Finset (Finset α)} {d r ℓ : ℕ}

/-- **Sunflowers in uniform families of bounded VC dimension** (G. Ge, J. Wang, Z. Xu, X. Zhao,
*Bounded VC-dimension implies the Erdős–Rado sunflower conjecture*, arXiv:2609.18995, Theorem 1.1,
second part). For `d ≥ 1` and `r ≥ 1`, every family of more than `(50 d r) ^ ℓ` sets with `ℓ`
elements and VC dimension at most `d` contains `r` members that form a sunflower. -/
theorem exists_isSunflower_of_vcDim_le (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hs : (𝓗 : Set (Finset α)).Sized ℓ) (hV : 𝓗.vcDim ≤ d) (h : (50 * d * r) ^ ℓ < #𝓗) :
    ∃ 𝓢 ⊆ 𝓗, #𝓢 = r ∧ IsSunflower 𝓢 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdr : 1 ≤ (d : ℝ) * r := one_le_mul_of_one_le_of_one_le hd1 hr1
  have hQ : (0 : ℝ) < 50 * d * r := by positivity
  obtain ⟨C, hC, hspread, hsized⟩ := exists_isSpread_familyLink (q := (50 * d * r : ℝ)⁻¹)
    (inv_pos.2 hQ) hs (by rw [inv_pow, inv_inv]; exact_mod_cast h)
  obtain ⟨𝓜, hM, hdisj, hcard⟩ := hspread.exists_pairwiseDisjoint (d := d)
    (fun h0 => by have := hsized h0; rw [card_empty] at this; omega) (inv_pos.2 hQ)
    (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)) hd
    ((vcDim_familyLink_le 𝓗 C).trans hV)
  have hrM : r ≤ #𝓜 := by
    have h1 : (r : ℝ) ≤ 1 / (49 * d * (50 * d * r : ℝ)⁻¹) := by
      rw [le_div_iff₀ (by positivity)]
      field_simp
      norm_num
    exact_mod_cast (h1.trans_lt hcard).le
  obtain ⟨𝓣, hT, hTr⟩ := exists_subset_card_eq hrM
  have hlink : ∀ G ∈ 𝓣, Disjoint C G ∧ C ∪ G ∈ 𝓗 := fun G hG => mem_familyLink_iff.1 (hM (hT hG))
  refine ⟨𝓣.image (C ∪ ·), image_subset_iff.2 fun G hG => (hlink G hG).2, ?_, ?_⟩
  · rw [card_image_of_injOn, hTr]
    intro A hA B hB hAB
    rw [← union_sdiff_cancel_left (hlink A hA).1, ← union_sdiff_cancel_left (hlink B hB).1]
    exact congrArg (· \ C) hAB
  · refine isSunflower_iff_exists_kernel.2 ⟨C, fun A hA B hB hAB => ?_⟩
    obtain ⟨A, hA', rfl⟩ := mem_image.1 hA
    obtain ⟨B, hB', rfl⟩ := mem_image.1 hB
    have h1 : Disjoint A B := hdisj (hT hA') (hT hB') fun h => hAB (by rw [h])
    rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.1 h1, union_empty]

/-- Uniform families without sunflowers: a family of sets with `ℓ` elements, VC dimension at most
`d ≥ 1` and no `r`-sunflower, `r ≥ 1`, has at most `(50 d r) ^ ℓ` members. -/
theorem card_le_pow_of_sunflowerFree_of_vcDim_le (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hs : (𝓗 : Set (Finset α)).Sized ℓ) (hV : 𝓗.vcDim ≤ d) (h : SunflowerFree r 𝓗) :
    #𝓗 ≤ (50 * d * r) ^ ℓ := by
  by_contra! hlt
  obtain ⟨𝓢, hS, hc, hsun⟩ := exists_isSunflower_of_vcDim_le hd hr hs hV hlt
  exact h 𝓢 hS hc hsun

/-- **Sunflower-free families of bounded VC dimension** (G. Ge, J. Wang, Z. Xu, X. Zhao, *Bounded
VC-dimension implies the Erdős–Rado sunflower conjecture*, arXiv:2609.18995, Theorem 1.1). Let
`d ≥ 1` and `r ≥ 1`. A family of sets with at most `ℓ` elements, VC dimension at most `d` and no
`r`-sunflower has at most `∑_{k ≤ ℓ} (50 d r) ^ k` members. -/
theorem card_le_sum_pow_of_sunflowerFree_of_vcDim_le (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hs : ∀ H ∈ 𝓗, #H ≤ ℓ) (hV : 𝓗.vcDim ≤ d) (h : SunflowerFree r 𝓗) :
    #𝓗 ≤ ∑ k ∈ range (ℓ + 1), (50 * d * r) ^ k := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (ℓ + 1))
    fun H hH => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (hs H hH)))]
  refine sum_le_sum fun k _ => ?_
  exact card_le_pow_of_sunflowerFree_of_vcDim_le hd hr (fun H hH => (mem_filter.1 hH).2)
    ((vcDim_mono (filter_subset _ _)).trans hV) (h.mono (filter_subset _ _))

/-- **Sunflower-free families of bounded VC dimension**, the bound without a sum (G. Ge, J. Wang,
Z. Xu, X. Zhao, arXiv:2609.18995, Theorem 1.1): for `d ≥ 1` and `r ≥ 1`, a family of sets with at
most `ℓ` elements, VC dimension at most `d` and no `r`-sunflower has less than `2 (50 d r) ^ ℓ`
members. -/
theorem card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hs : ∀ H ∈ 𝓗, #H ≤ ℓ) (hV : 𝓗.vcDim ≤ d) (h : SunflowerFree r 𝓗) :
    #𝓗 < 2 * (50 * d * r) ^ ℓ := by
  refine (card_le_sum_pow_of_sunflowerFree_of_vcDim_le hd hr hs hV h).trans_lt ?_
  have hQ : 2 ≤ 50 * d * r := by nlinarith [Nat.mul_le_mul hd hr]
  rw [sum_range_succ, two_mul]
  exact Nat.add_lt_add_right (Nat.geomSum_lt hQ fun k hk => mem_range.1 hk) _

end TopComb
