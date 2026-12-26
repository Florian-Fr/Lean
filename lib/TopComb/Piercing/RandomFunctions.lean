module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Random functions between finite sets

Sums over all functions `f : ι → α` between finite sets, that is, expectations for a sequence of
independent uniformly distributed elements of `α`.

* `TopComb.Piercing.card_filter_eqOn_mul_pow`: the number of functions with prescribed values on a
  set `T` is `|α|^(-|T|)` times the number of all functions.
* `TopComb.Piercing.sum_prod_apply`: the expectation of a product of functions of different values.
* `TopComb.Piercing.card_filter_lt_mul_le`: **a lower bound for the number of hits**. If `S`
  contains at least `ε |α|` elements and `ε s ≥ 8`, then for at least half of the functions `y : ι →
  α`, `s = |ι|`, at least `ε s / 2` of the values lie in `S`. This is Chebyshev's inequality.
-/

noncomputable section

open Finset

namespace TopComb.Piercing

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The number of functions with prescribed values on a set `T`. -/
theorem card_filter_eqOn_mul_pow [DecidableEq α] (T : Finset ι) (a : ι → α) :
    #{f : ι → α | ∀ i ∈ T, f i = a i} * Fintype.card α ^ #T = Fintype.card (ι → α) := by
  have h1 : ({f : ι → α | ∀ i ∈ T, f i = a i} : Finset _) =
      Fintype.piFinset fun i => if i ∈ T then {a i} else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    split_ifs with hi <;> simp [hi]
  have h2 (i : ι) : #(if i ∈ T then {a i} else (univ : Finset α)) =
      if i ∈ T then 1 else Fintype.card α := by
    split_ifs <;> simp
  rw [h1, Fintype.card_piFinset, prod_congr rfl fun i _ => h2 i, prod_ite, prod_const_one, one_mul,
    prod_const, ← pow_add, Fintype.card_fun, filter_not, filter_mem_eq_inter,
    univ_inter, card_sdiff_add_card_eq_card (subset_univ T), card_univ]

/-- The sum over all functions of a product of functions of the values. -/
theorem sum_prod_apply (g : ι → α → ℝ) :
    ∑ f : ι → α, ∏ i, g i (f i) = ∏ i, ∑ x, g i x := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- The sum over all functions of a function of one value. -/
theorem sum_apply_mul_card (g : α → ℝ) (i : ι) :
    (∑ f : ι → α, g (f i)) * Fintype.card α = Fintype.card (ι → α) * ∑ x, g x := by
  have h := sum_prod_apply (ι := ι) fun j x => if j = i then g x else 1
  have h1 (f : ι → α) : ∏ j, (if j = i then g (f j) else 1) = g (f i) := by simp
  have h2 : ∏ j : ι, ∑ x : α, (if j = i then g x else 1) =
      (∑ x, g x) * (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    rw [prod_congr rfl (g := fun _ => (Fintype.card α : ℝ)) fun j hj => by
      simp [ne_of_mem_erase hj], prod_const, card_erase_of_mem (mem_univ i), card_univ]
  simp only [h1, h2] at h
  have h3 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [h, Fintype.card_fun, mul_assoc, ← pow_succ, Nat.sub_add_cancel h3]
  push_cast
  ring

/-- Different values are uncorrelated. -/
theorem sum_apply_mul_apply (g : α → ℝ) (hg : ∑ x, g x = 0) {i j : ι} (hij : i ≠ j) :
    ∑ f : ι → α, g (f i) * g (f j) = 0 := by
  have h := sum_prod_apply (ι := ι) fun k x => if k = i ∨ k = j then g x else 1
  rw [prod_eq_zero (mem_univ i) (by simpa using hg)] at h
  rw [← h]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_ite, prod_const_one, mul_one, filter_or, filter_eq', filter_eq',
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), ← insert_eq, prod_pair hij]

/-- **Many hits.** Let `S` contain at least `ε |α|` elements of `α`, and let `ε |ι| ≥ 8`. For at
most half of the functions `y : ι → α` less than `ε |ι| / 2` of the values lie in `S`. -/
theorem card_filter_lt_mul_le [DecidableEq α] (S : Finset α) {ε : ℝ}
    (hS : ε * Fintype.card α ≤ #S) (hs : 8 ≤ ε * Fintype.card ι) :
    2 * #{y : ι → α | (#{i | y i ∈ S} : ℝ) < ε * Fintype.card ι / 2} ≤ Fintype.card (ι → α) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at hs
      linarith
    simp
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hε : 0 < ε := by
    by_contra! h
    nlinarith
  set n : ℝ := (Fintype.card α : ℝ) with hndef
  set s : ℝ := (Fintype.card ι : ℝ) with hsdef
  have hs0 : 0 < s := by
    by_contra! h
    nlinarith
  set p : ℝ := #S / n with hp
  have hpε : ε ≤ p := (le_div_iff₀ hn).2 hS
  have hp1 : p ≤ 1 := (div_le_one hn).2 (by rw [hndef]; exact_mod_cast card_le_univ S)
  let g : α → ℝ := fun x => (if x ∈ S then 1 else 0) - p
  have hg : ∑ x, g x = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_boole,
      filter_mem_eq_inter, univ_inter]
    rw [← hndef, hp]
    field_simp
    ring
  have hg2 : ∑ x, g x ^ 2 ≤ n * p := by
    have h1 (x : α) : g x ^ 2 = (if x ∈ S then 1 else 0) * (1 - 2 * p) + p ^ 2 := by
      simp only [g]
      split_ifs <;> ring
    simp only [h1, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, sum_boole,
      filter_mem_eq_inter, univ_inter]
    have h2 : (#S : ℝ) = n * p := by
      rw [hp]
      field_simp
    rw [← hndef, h2]
    nlinarith [mul_pos hn (hε.trans_le hpε), sq_nonneg p,
      mul_nonneg hn.le (sq_nonneg p)]
  set M : ℝ := (Fintype.card (ι → α) : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the variance
  have hvar : ∑ y : ι → α, (∑ i, g (y i)) ^ 2 ≤ M * (s * p) := by
    have h1 : ∑ y : ι → α, (∑ i, g (y i)) ^ 2 = ∑ i, ∑ y : ι → α, g (y i) ^ 2 := by
      simp_rw [sq (∑ i, _), sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, sum_eq_single i (fun j _ hj => sum_apply_mul_apply g hg hj.symm)
        fun h => (h (mem_univ i)).elim]
      exact sum_congr rfl fun y _ => (sq _).symm
    have h2 (i : ι) : ∑ y : ι → α, g (y i) ^ 2 ≤ M * p := by
      have h3 := sum_apply_mul_card (fun x => g x ^ 2) i
      refine le_of_mul_le_mul_right ?_ hn
      rw [h3, mul_assoc, mul_comm p]
      exact mul_le_mul_of_nonneg_left hg2 hM0
    rw [h1]
    refine (sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
    ring
  -- Chebyshev's inequality
  set B : Finset (ι → α) := {y | (#{i | y i ∈ S} : ℝ) < ε * s / 2} with hB
  have hsum (y : ι → α) : ∑ i, g (y i) = #{i | y i ∈ S} - s * p := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_boole]
    rfl
  have h1 : #B * (s * p / 2) ^ 2 ≤ M * (s * p) := by
    refine le_trans ?_ hvar
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum B (fun y => (∑ i, g (y i)) ^ 2) _ fun y hy => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => sq_nonneg _)
    have h2 := (mem_filter.1 hy).2
    rw [hsum, ← neg_sq (_ - _)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith [mul_le_mul_of_nonneg_left hpε hs0.le]
  have hsp : 8 ≤ s * p := hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hpε hs0.le])
  have h3 : (#B : ℝ) * (s * p) ≤ 4 * M := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < s * p)
    nlinarith
  have h4 : 2 * (#B : ℝ) ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg (α := ℝ) #B)]
  rw [hM] at h4
  exact_mod_cast h4

end TopComb.Piercing
