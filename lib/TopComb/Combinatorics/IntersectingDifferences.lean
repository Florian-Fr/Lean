module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Uniform families with intersecting symmetric differences

Let `𝓕` be a family of sets with `k` elements, on a ground set of any size, such that
`(A ∆ B) ∩ (C ∆ D)` is not empty for any four different members `A, B, C, D`. Then `𝓕` has at most
`2.148 ^ k` members if `k` is large.

* `TopComb.card_le_two_add_sum_choose`: if `t` is the largest size of the intersection of two
  different members, then `|𝓕| ≤ 2 + ∑_{j ≤ t + 1} C(2 (k - t), j)`;
* `TopComb.sum_choose_mul_pow_le`: `z ^ d ∑_{j ≤ d} C(n, j) ≤ (1 + z) ^ n` for `0 ≤ z ≤ 1`;
* `TopComb.card_le_two_add_pow_div`: the bound `2 + (1 + z) ^ {2 k} / z` for all `z ∈ (0, 1]` with
  `z (1 + z)² ≥ 1`;
* `TopComb.exists_forall_ncard_le_pow`: the bound `2.148 ^ k` for large `k`.

For the first bound let `A` and `B` be members with `|A ∩ B| = t`. Any two other members differ
within `A ∆ B`, and they have at most `t` common elements. Hence they are determined by their traces
on `A ∆ B`, where of a trace with more than `t` elements only `t + 1` elements are needed.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset Filter
open scoped symmDiff

namespace TopComb

variable {α : Type*} [DecidableEq α]

/-- **Traces on a symmetric difference.** Let `𝓕` be a family of sets with `k` elements such that
`(A ∆ B) ∩ (C ∆ D) ≠ ∅` for any four different members. If `A ≠ B` are members with the largest
intersection, and `t = |A ∩ B|`, then `|𝓕| ≤ 2 + ∑_{j ≤ t + 1} C(2 (k - t), j)`. -/
theorem card_le_two_add_sum_choose {𝓕 : Finset (Finset α)} {k : ℕ} (hk : ∀ A ∈ 𝓕, #A = k)
    (h : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ C ∈ 𝓕, ∀ D ∈ 𝓕, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      ((A ∆ B) ∩ (C ∆ D)).Nonempty)
    {A B : Finset α} (hA : A ∈ 𝓕) (hB : B ∈ 𝓕) (hAB : A ≠ B)
    (hmax : ∀ C ∈ 𝓕, ∀ D ∈ 𝓕, C ≠ D → #(C ∩ D) ≤ #(A ∩ B)) :
    #𝓕 ≤ 2 + ∑ j ∈ range (#(A ∩ B) + 2), (2 * (k - #(A ∩ B))).choose j := by
  set t := #(A ∩ B) with ht
  set X := A ∆ B with hX
  have hXc : #X = 2 * (k - t) := by
    have h1 : #X = #(A \ B) + #(B \ A) := by
      rw [hX, symmDiff_def]
      rw [card_union_of_disjoint disjoint_sdiff_sdiff]
    have h2 := card_sdiff_add_card_inter A B
    have h3 := card_sdiff_add_card_inter B A
    rw [hk A hA] at h2
    rw [hk B hB, inter_comm] at h3
    omega
  -- the trace, cut down to at most `t + 1` elements
  have hf : ∀ C : Finset α, ∃ S ⊆ C ∩ X, #S ≤ t + 1 ∧ (#(C ∩ X) ≤ t → S = C ∩ X) ∧
      (t < #(C ∩ X) → #S = t + 1) := fun C => by
    rcases le_or_gt #(C ∩ X) t with h1 | h1
    · exact ⟨C ∩ X, Subset.rfl, by omega, fun _ => rfl, fun h => by omega⟩
    · obtain ⟨S, hS, hS'⟩ := exists_subset_card_eq (s := C ∩ X) (n := t + 1) h1
      exact ⟨S, hS, hS'.le, fun h => by omega, fun _ => hS'⟩
  choose f hfs hfc hf1 hf2 using hf
  have h1 : #((𝓕.erase A).erase B) ≤ ∑ j ∈ range (t + 2), (2 * (k - t)).choose j := by
    have h2 : #((range (t + 2)).biUnion fun j => X.powersetCard j) ≤
        ∑ j ∈ range (t + 2), (2 * (k - t)).choose j := by
      refine card_biUnion_le.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [card_powersetCard, hXc]
    refine le_trans (card_le_card_of_injOn f (fun C _ => ?_) fun C hC D hD hCD => ?_) h2
    · exact mem_biUnion.2 ⟨#(f C), mem_range.2 (Nat.lt_succ_of_le (hfc C)),
        mem_powersetCard.2 ⟨(hfs C).trans inter_subset_right, rfl⟩⟩
    · by_contra hne
      obtain ⟨⟨hC, hCA⟩, hCB⟩ : (C ∈ 𝓕 ∧ C ≠ A) ∧ C ≠ B := by simpa using hC
      obtain ⟨⟨hD, hDA⟩, hDB⟩ : (D ∈ 𝓕 ∧ D ≠ A) ∧ D ≠ B := by simpa using hD
      have h3 := hmax C hC D hD hne
      have h4 : #(f C) ≤ t := by
        refine (card_le_card (subset_inter ((hfs C).trans inter_subset_left) ?_)).trans h3
        exact hCD ▸ (hfs D).trans inter_subset_left
      have h5 : f C = C ∩ X := hf1 C (by by_contra! h6; have := hf2 C h6; omega)
      have h6 : f D = D ∩ X := hf1 D (by
        by_contra! h6
        have := hf2 D h6
        rw [← hCD] at this
        omega)
      obtain ⟨x, hx⟩ := h A hA B hB C hC D hD hAB hCA.symm hDA.symm hCB.symm hDB.symm hne
      obtain ⟨hxX, hx⟩ := mem_inter.1 hx
      have h7 := Finset.ext_iff.1 (h5.symm.trans (hCD.trans h6)) x
      simp only [mem_inter, hX, hxX, and_true] at h7
      rcases mem_symmDiff.1 hx with h8 | h8
      · exact h8.2 (h7.1 h8.1)
      · exact h8.2 (h7.2 h8.1)
  rw [card_erase_of_mem (mem_erase.2 ⟨hAB.symm, hB⟩), card_erase_of_mem hA] at h1
  omega

/-- A bound for sums of binomial coefficients: `z ^ d ∑_{j ≤ d} C(n, j) ≤ (1 + z) ^ n` for
`0 ≤ z ≤ 1`. -/
theorem sum_choose_mul_pow_le {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (n d : ℕ) :
    z ^ d * ∑ j ∈ range (d + 1), (n.choose j : ℝ) ≤ (1 + z) ^ n := by
  have h1 : z ^ d * ∑ j ∈ range (d + 1), (n.choose j : ℝ) ≤
      ∑ j ∈ range (d + 1), z ^ j * n.choose j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hz hz1 (Nat.lt_succ_iff.1 (mem_range.1 hj))) (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [add_comm 1 z, add_pow]
  simp only [one_pow, mul_one]
  rcases le_total d n with h2 | h2
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by
      positivity
  · refine le_of_eq (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, mul_zero]

/-- Let `𝓕` be a family of sets with `k` elements such that `(A ∆ B) ∩ (C ∆ D) ≠ ∅` for any four
different members. Then `|𝓕| ≤ 2 + (1 + z) ^ {2 k} / z` for all `z ∈ (0, 1]` with
`z (1 + z)² ≥ 1`. -/
theorem card_le_two_add_pow_div {𝓕 : Finset (Finset α)} {k : ℕ} (hk : ∀ A ∈ 𝓕, #A = k)
    (h : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ C ∈ 𝓕, ∀ D ∈ 𝓕, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      ((A ∆ B) ∩ (C ∆ D)).Nonempty)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hz2 : 1 ≤ z * (1 + z) ^ 2) :
    (#𝓕 : ℝ) ≤ 2 + (1 + z) ^ (2 * k) / z := by
  rcases le_or_gt #𝓕 1 with h1 | h1
  · have h2 : (#𝓕 : ℝ) ≤ 1 := by exact_mod_cast h1
    have h3 : 0 ≤ (1 + z) ^ (2 * k) / z := by positivity
    linarith
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := one_lt_card.1 h1
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := exists_max_image 𝓕.offDiag (fun p => #(p.1 ∩ p.2))
    ⟨(A₀, B₀), mem_offDiag.2 ⟨hA₀, hB₀, hAB₀⟩⟩
  obtain ⟨hA, hB, hAB⟩ := mem_offDiag.1 hAB
  have h2 := card_le_two_add_sum_choose hk h hA hB hAB
    fun C hC D hD hne => hmax (C, D) (mem_offDiag.2 ⟨hC, hD, hne⟩)
  set t := #(A ∩ B)
  have ht : t ≤ k := hk A hA ▸ card_le_card inter_subset_left
  have h3 := sum_choose_mul_pow_le hz.le hz1 (2 * (k - t)) (t + 1)
  have h4 : z ^ t * (1 + z) ^ (2 * (k - t)) ≤ z ^ t * (1 + z) ^ (2 * k) * z ^ t := by
    have h5 : (1 + z) ^ (2 * k) = (1 + z) ^ (2 * (k - t)) * ((1 + z) ^ 2) ^ t := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h6 : 1 ≤ ((1 + z) ^ 2) ^ t * z ^ t := by
      rw [← mul_pow, mul_comm]
      exact one_le_pow₀ hz2
    rw [h5]
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ z ^ t * (1 + z) ^ (2 * (k - t)))
    linarith
  have h5 : ∑ j ∈ range (t + 1 + 1), ((2 * (k - t)).choose j : ℝ) ≤ (1 + z) ^ (2 * k) / z := by
    rw [le_div_iff₀ hz]
    have h6 : 0 < z ^ t := by positivity
    have h7 : (1 + z) ^ (2 * (k - t)) ≤ (1 + z) ^ (2 * k) * z ^ t := by
      rw [mul_assoc] at h4
      exact le_of_mul_le_mul_left h4 h6
    refine le_of_mul_le_mul_left ?_ h6
    rw [pow_succ] at h3
    linarith
  have h6 : (#𝓕 : ℝ) ≤ 2 + ∑ j ∈ range (t + 1 + 1), ((2 * (k - t)).choose j : ℝ) := by
    exact_mod_cast h2
  linarith

omit [DecidableEq α] in
/-- **Uniform families with intersecting symmetric differences.** There is a number `K` such that
for `k ≥ K` every family `𝓕` of sets with `k` elements, on a ground set of any size, in which
`(A ∆ B) ∩ (C ∆ D) ≠ ∅` for any four different members, is finite and has at most `2.148 ^ k`
members. Theorem 6.2 of arXiv:2010.05992. -/
theorem exists_forall_ncard_le_pow : ∃ K : ℕ, ∀ k ≥ K, ∀ (α : Type*) [DecidableEq α]
    (𝓕 : Set (Finset α)), (∀ A ∈ 𝓕, #A = k) →
    (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ C ∈ 𝓕, ∀ D ∈ 𝓕, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      ((A ∆ B) ∩ (C ∆ D)).Nonempty) →
    𝓕.Finite ∧ (𝓕.ncard : ℝ) ≤ 2.148 ^ k := by
  -- `z = 0.4656` satisfies `z (1 + z)² ≥ 1` and `(1 + z)² < 2.148`
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) * (1 / 2.148) ^ k + (1.4656 ^ 2 / 2.148) ^ k / 0.4656)
      atTop (nhds (2 * 0 + 0 / 0.4656)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const _)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by norm_num :
    (2 : ℝ) * 0 + 0 / 0.4656 < 1)))
  refine ⟨K, fun k hk α _ 𝓕 h𝓕 h => ?_⟩
  have h2 : ∀ 𝓖 : Finset (Finset α), (𝓖 : Set (Finset α)) ⊆ 𝓕 → (#𝓖 : ℝ) ≤ 2.148 ^ k := by
    intro 𝓖 hG
    have h3 := card_le_two_add_pow_div (𝓕 := 𝓖) (k := k) (fun A hA => h𝓕 A (hG hA))
      (fun A hA B hB C hC D hD => h A (hG hA) B (hG hB) C (hG hC) D (hG hD))
      (z := 0.4656) (by norm_num) (by norm_num) (by norm_num)
    have h4 := (hK k hk).le
    have h5 : (0 : ℝ) < 2.148 ^ k := by positivity
    refine h3.trans ?_
    have h6 := mul_le_mul_of_nonneg_right h4 h5.le
    have h7 : ((1 : ℝ) / 2.148) ^ k * 2.148 ^ k = 1 := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num), one_pow]
    have h8 : ((1.4656 : ℝ) ^ 2 / 2.148) ^ k * 2.148 ^ k = (1 + 0.4656) ^ (2 * k) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num), pow_mul]
      norm_num
    rw [one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [← h8]
    linear_combination (-2) * h7
  have hfin : 𝓕.Finite := by
    by_contra hinf
    obtain ⟨𝓖, hG, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(2.148 : ℝ) ^ k⌋₊ + 1)
    have h3 := h2 𝓖 hG
    rw [hc] at h3
    have h4 := Nat.lt_floor_add_one ((2.148 : ℝ) ^ k)
    push_cast at h3
    linarith
  refine ⟨hfin, ?_⟩
  have h3 := h2 hfin.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card 𝓕 hfin] at h3

end TopComb
