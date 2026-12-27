module

public import TopComb.Piercing.RandomFunctions
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Random subsets and deletion

Let `r` be a symmetric relation on a finite set, and let the elements `i` be chosen independently
with probabilities `x i`. If one element of every chosen pair of different related elements is
deleted, the remaining elements are pairwise unrelated. Hence there is a set of pairwise unrelated
elements whose size is at least the expected number of chosen elements minus the expected number of
chosen pairs of related elements.

* `TopComb.Piercing.sum_prod_ite_mul`: the probability that all elements of a set are chosen.
* `TopComb.Piercing.exists_pairwise_not_card_le`: deletion in a given set.
* `TopComb.Piercing.exists_pairwise_not_le_card`: the statement for random sets.

In arXiv:2612.25000 this is the second sample in the proof of the bound for the number of rectangles
in terms of the depth and the matching number.
-/

noncomputable section

open Finset

namespace TopComb.Piercing

variable {ι : Type*} [Fintype ι]

/-- If the elements `i` are chosen independently with probabilities `x i`, then all elements of `T`
are chosen with probability `∏ i ∈ T, x i`. The subsets are written as functions to `Bool`. -/
theorem sum_prod_ite_mul [DecidableEq ι] (x : ι → ℝ) (T : Finset ι) :
    ∑ f : ι → Bool, (∏ i, if f i then x i else 1 - x i) * ∏ i ∈ T, (if f i then 1 else 0) =
      ∏ i ∈ T, x i := by
  have h := sum_prod_apply (ι := ι) (α := Bool) fun i b =>
    (if b then x i else 1 - x i) * if i ∈ T then (if b then 1 else 0) else 1
  have h1 (f : ι → Bool) : ∏ i, (if f i then x i else 1 - x i) *
      (if i ∈ T then (if f i then 1 else 0) else 1) =
        (∏ i, if f i then x i else 1 - x i) * ∏ i ∈ T, (if f i then (1 : ℝ) else 0) := by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  rw [sum_congr rfl fun f _ => h1 f] at h
  rw [h, ← univ_inter T, ← prod_ite_mem]
  refine prod_congr rfl fun i _ => ?_
  rw [univ_inter, Fintype.sum_bool]
  by_cases hi : i ∈ T <;> simp [hi]

open scoped Classical in
/-- Deletion of one element from every pair of different related elements of `A`. -/
theorem exists_pairwise_not_card_le {r : ι → ι → Prop} (hr : ∀ i j, r i j → r j i)
    (A : Finset ι) : ∃ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) ∧
      2 * #A ≤ 2 * #s + #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ r p.1 p.2} := by
  induction A using Finset.strongInduction with
  | H A ih =>
  by_cases h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ r i j
  · exact ⟨A, h, Nat.le_add_right _ _⟩
  push Not at h
  obtain ⟨i, hi, j, hj, hij, hrij⟩ := h
  obtain ⟨s, hs, hcard⟩ := ih (A.erase i) (erase_ssubset hi)
  refine ⟨s, hs, ?_⟩
  have h1 : #{p ∈ A.erase i ×ˢ A.erase i | p.1 ≠ p.2 ∧ r p.1 p.2} + #{(i, j), (j, i)} ≤
      #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ r p.1 p.2} := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun p hp => ?_
      rw [mem_union, mem_filter, mem_product, mem_erase, mem_erase, mem_insert, mem_singleton] at hp
      rw [mem_filter, mem_product]
      rcases hp with hp | rfl | rfl
      · exact ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2⟩
      · exact ⟨⟨hi, hj⟩, hij, hrij⟩
      · exact ⟨⟨hj, hi⟩, hij.symm, hr _ _ hrij⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      rw [mem_filter, mem_product, mem_erase, mem_erase] at hp
      rw [mem_insert, mem_singleton] at hp'
      rcases hp' with rfl | rfl
      · exact hp.1.1.1 rfl
      · exact hp.1.2.1 rfl
  rw [card_pair fun h => hij (Prod.ext_iff.1 h).1] at h1
  have h2 := card_erase_add_one hi
  omega

open scoped Classical in
/-- **Sampling and deletion.** For a symmetric relation `r` and probabilities `x i` there is a set
of pairwise unrelated elements with at least `∑ x i - ∑ x i * x j` elements, where the second sum is
over the unordered pairs of different related elements. -/
theorem exists_pairwise_not_le_card {r : ι → ι → Prop} (hr : ∀ i j, r i j → r j i) {x : ι → ℝ}
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    ∃ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j) ∧
      ∑ i, x i - 1 / 2 * ∑ i, ∑ j, (if i ≠ j ∧ r i j then x i * x j else 0) ≤ #s := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image
    ({s | ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ r i j} : Finset (Finset ι)) card ⟨∅, by simp⟩
  refine ⟨s, by simpa using hs, ?_⟩
  let w : (ι → Bool) → ℝ := fun f => ∏ i, if f i then x i else 1 - x i
  let e : (ι → Bool) → ι → ℝ := fun f i => if f i then 1 else 0
  have hw0 (f : ι → Bool) : 0 ≤ w f := prod_nonneg fun i _ => by
    split_ifs
    exacts [h0 i, sub_nonneg.2 (h1 i)]
  have hw1 : ∑ f, w f = 1 := by simpa [w] using sum_prod_ite_mul x ∅
  have hwi (i : ι) : ∑ f, w f * e f i = x i := by simpa [w, e] using sum_prod_ite_mul x {i}
  have hwij {i j : ι} (hij : i ≠ j) : ∑ f, w f * (e f i * e f j) = x i * x j := by
    have := sum_prod_ite_mul x {i, j}
    rw [prod_pair hij] at this
    rw [← this]
    exact sum_congr rfl fun f _ => by rw [prod_pair hij]
  -- the value for a given set of chosen elements
  have hval (f : ι → Bool) :
      ∑ i, e f i - 1 / 2 * ∑ i, ∑ j, (if i ≠ j ∧ r i j then e f i * e f j else 0) ≤ #s := by
    obtain ⟨t, ht, hcard⟩ := exists_pairwise_not_card_le hr {i | f i}
    have h2 := hmax t (by simpa using ht)
    have h3 : ∑ i, e f i = #{i | f i} := by simp [e]
    have h4 : ∑ i, ∑ j, (if i ≠ j ∧ r i j then e f i * e f j else 0) =
        #{p ∈ ({i | f i} : Finset ι) ×ˢ ({i | f i} : Finset ι) | p.1 ≠ p.2 ∧ r p.1 p.2} := by
      rw [card_filter, sum_product, sum_filter]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : f i
      · rw [ite_eq_left hi, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : f j <;> simp [e, hi, hj]
      · simp [e, hi]
    rw [h3, h4]
    have h5 : (2 : ℝ) * #{i | f i} ≤ 2 * #t +
        #{p ∈ ({i | f i} : Finset ι) ×ˢ ({i | f i} : Finset ι) | p.1 ≠ p.2 ∧ r p.1 p.2} := by
      exact_mod_cast hcard
    have h6 : (#t : ℝ) ≤ #s := by exact_mod_cast h2
    linarith
  calc _ = ∑ f, w f *
        (∑ i, e f i - 1 / 2 * ∑ i, ∑ j, (if i ≠ j ∧ r i j then e f i * e f j else 0)) := by
        simp only [mul_sub, sum_sub_distrib]
        congr 1
        · simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => (hwi i).symm
        · simp only [mul_sum]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          by_cases hij : i ≠ j ∧ r i j
          · simp only [ite_eq_left hij]
            rw [← hwij hij.1, mul_sum]
            exact sum_congr rfl fun f _ => by ring
          · simp [ite_eq_right hij]
    _ ≤ ∑ f, w f * #s := sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hval f) (hw0 f)
    _ = #s := by rw [← sum_mul, hw1, one_mul]

end TopComb.Piercing
