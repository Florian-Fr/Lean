module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

/-!
# Sets of roots with a prescribed number of negative values

Let `S` be a set of `n` elements of a linearly ordered field, and let `T` be a subset of `S` with
`D` elements. The monic polynomial `P_T(x) = ∏_{t ∈ T} (x - t)` vanishes at the points of `T`, and
it is negative at a point `s ∈ S` outside of `T` if and only if an odd number of elements of `T` is
larger than `s`. The points of `T` divide the line into `D + 1` intervals; `P_T` is negative on
`⌈D/2⌉` of them and positive on the other `⌊D/2⌋ + 1`. So there are
`multichoose ⌈D/2⌉ k * multichoose (⌊D/2⌋ + 1) (n - D - k)` sets `T` for which `P_T` is negative at
exactly `k` points of `S`.

## Main results

* `TopComb.card_filter_neg_prod_sub`: **the number of the sets `T`** for which `k` values are
  negative and `m` values are positive.
* `TopComb.succ_pow_le_factorial_mul_multichoose`: `(k + 1) ^ b ≤ b! * multichoose (b + 1) k`.
* `TopComb.pow_mul_pow_le_mul_multichoose`: a lower bound for the number of the sets `T` for one
  value of `k`.
* `TopComb.pow_mul_pow_le_sum_multichoose`: a lower bound for the number of the sets `T` with at
  most `k` negative values.

These are the numbers of the facets and `k`-facets of points on the moment curve.
-/

public section

open Finset Nat

namespace TopComb

/-! ### The number of the sets -/

section Count

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S T : Finset K} {a : K}

private theorem filter_neg_insert (hT : T ⊆ S) (ha : ∀ x ∈ S, x < a) :
    #{s ∈ insert a S | ∏ t ∈ T, (s - t) < 0} = #{s ∈ S | ∏ t ∈ T, (s - t) < 0} ∧
    #{s ∈ insert a S | 0 < ∏ t ∈ T, (s - t)} = #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} + 1 := by
  have h : 0 < ∏ t ∈ T, (a - t) := prod_pos fun t ht => sub_pos.2 (ha t (hT ht))
  have h1 : a ∉ S := fun h => (ha a h).false
  rw [filter_insert, filter_insert, ite_eq_right h.not_gt, ite_eq_left h,
    card_insert_of_notMem (by simp [h1])]
  exact ⟨rfl, rfl⟩

private theorem filter_insert_root (hT : T ⊆ S) (ha : ∀ x ∈ S, x < a) :
    #{s ∈ insert a S | ∏ t ∈ insert a T, (s - t) < 0} = #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} ∧
    #{s ∈ insert a S | 0 < ∏ t ∈ insert a T, (s - t)} = #{s ∈ S | ∏ t ∈ T, (s - t) < 0} := by
  have h1 : a ∉ T := fun h => (ha a (hT h)).false
  simp only [prod_insert h1, filter_insert, sub_self, zero_mul, lt_irrefl, ite_false]
  constructor <;> refine congrArg _ (filter_congr fun s hs => ?_)
  · have h2 := sub_neg.2 (ha s hs)
    exact ⟨fun h => not_le.1 fun h3 => (mul_nonneg_of_nonpos_of_nonpos h2.le h3).not_gt h,
      mul_neg_of_neg_of_pos h2⟩
  · have h2 := sub_neg.2 (ha s hs)
    exact ⟨fun h => not_le.1 fun h3 => (mul_nonpos_of_nonpos_of_nonneg h2.le h3).not_gt h,
      mul_pos_of_neg_of_neg h2⟩

/-- **The number of sets of roots with `k` negative and `m` positive values**: let `S` be a set of
`D + k + m` elements of a linearly ordered field. The number of the subsets `T` with `D` elements
for which `∏_{t ∈ T} (s - t)` is negative for `k` elements `s ∈ S` and positive for `m` elements is
the number of the ways to distribute `k` elements among `⌈D/2⌉` intervals and `m` elements among
`⌊D/2⌋ + 1` intervals. -/
theorem card_filter_neg_prod_sub (S : Finset K) (D k m : ℕ) (hS : #S = D + k + m) :
    #{T ∈ powersetCard D S | #{s ∈ S | ∏ t ∈ T, (s - t) < 0} = k ∧
      #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} = m} =
        multichoose ((D + 1) / 2) k * multichoose (D / 2 + 1) m := by
  induction S using Finset.induction_on_max generalizing D k m with
  | empty =>
    rw [card_empty] at hS
    obtain ⟨rfl, rfl, rfl⟩ : D = 0 ∧ k = 0 ∧ m = 0 := by omega
    simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    rw [card_insert_of_notMem haS] at hS
    cases D with
    | zero =>
      cases k with
      | zero =>
        have h1 : #(insert a S) = m := by rw [card_insert_of_notMem haS]; omega
        simp [filter_singleton, h1]
      | succ k => simp [filter_singleton, zero_lt_one.not_gt]
    | succ D =>
      have key : #{T ∈ powersetCard (D + 1) (insert a S) |
          #{s ∈ insert a S | ∏ t ∈ T, (s - t) < 0} = k ∧
            #{s ∈ insert a S | 0 < ∏ t ∈ T, (s - t)} = m} =
          #{T ∈ powersetCard (D + 1) S | #{s ∈ S | ∏ t ∈ T, (s - t) < 0} = k ∧
            #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} + 1 = m} +
          #{T ∈ powersetCard D S | #{s ∈ S | ∏ t ∈ T, (s - t) < 0} = m ∧
            #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} = k} := by
        rw [powersetCard_succ_insert haS, filter_union, card_union_of_disjoint, filter_image,
          card_image_of_injOn]
        · congr 2
          · refine filter_congr fun T hT => ?_
            have h := filter_neg_insert (mem_powersetCard.1 hT).1 ha
            rw [h.1, h.2]
          · refine filter_congr fun T hT => ?_
            have h := filter_insert_root (mem_powersetCard.1 hT).1 ha
            rw [h.1, h.2, and_comm]
        · intro T hT T' hT' h
          have h1 := (mem_powersetCard.1 (mem_filter.1 hT).1).1
          have h2 := (mem_powersetCard.1 (mem_filter.1 hT').1).1
          rw [← erase_insert (fun h => haS (h1 h)), ← erase_insert (fun h => haS (h2 h))]
          exact congrArg (fun U => erase U a) h
        · refine disjoint_left.2 fun T hT hT' => ?_
          obtain ⟨T', -, rfl⟩ := mem_image.1 (mem_filter.1 hT').1
          exact haS ((mem_powersetCard.1 (mem_filter.1 hT).1).1 (mem_insert_self a T'))
      rw [key, ih D m k (by omega), show (D + 1 + 1) / 2 = D / 2 + 1 by omega]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_right_cancel_iff]
        rw [ih (D + 1) k m (by omega), show (D + 1 + 1) / 2 = D / 2 + 1 by omega,
          multichoose_succ_succ ((D + 1) / 2) m]
        ring

/-- The values are zero exactly at the elements of `T`. -/
theorem card_add_card_filter_prod_sub (hT : T ⊆ S) :
    #T + #{s ∈ S | ∏ t ∈ T, (s - t) < 0} + #{s ∈ S | 0 < ∏ t ∈ T, (s - t)} = #S := by
  have h1 : {s ∈ S | ∏ t ∈ T, (s - t) = 0} = T := by
    ext s
    simp only [mem_filter, prod_eq_zero_iff, sub_eq_zero, exists_eq_right']
    exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  have h2 := card_filter_add_card_filter_not (s := S) fun s => ∏ t ∈ T, (s - t) = 0
  have h3 := card_filter_add_card_filter_not (s := {s ∈ S | ¬∏ t ∈ T, (s - t) = 0})
    fun s => ∏ t ∈ T, (s - t) < 0
  rw [filter_filter, filter_filter] at h3
  rw [h1] at h2
  have h4 : {s ∈ S | (¬∏ t ∈ T, (s - t) = 0) ∧ ∏ t ∈ T, (s - t) < 0} =
      {s ∈ S | ∏ t ∈ T, (s - t) < 0} := filter_congr fun s _ => ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have h5 : {s ∈ S | (¬∏ t ∈ T, (s - t) = 0) ∧ ¬∏ t ∈ T, (s - t) < 0} =
      {s ∈ S | 0 < ∏ t ∈ T, (s - t)} := filter_congr fun s _ =>
    ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) (Ne.symm h.1), fun h => ⟨h.ne', h.not_gt⟩⟩
  rw [h4, h5] at h3
  omega

/-- The number of the sets for an injective family `t` of elements of the field. -/
theorem card_filter_neg_prod_sub_family {ι : Type*} [Fintype ι] {t : ι → K}
    (ht : Function.Injective t) (D k m : ℕ) (hι : Fintype.card ι = D + k + m) :
    #{T : Finset ι | #T = D ∧ #{i | ∏ j ∈ T, (t i - t j) < 0} = k} =
        multichoose ((D + 1) / 2) k * multichoose (D / 2 + 1) m := by
  let e : ι ↪ K := ⟨t, ht⟩
  rw [← card_filter_neg_prod_sub (univ.map e) D k m (by simpa using hι), powersetCard_map,
    filter_map, card_map]
  congr 1
  ext T
  have h1 : #{s ∈ univ.map e | ∏ x ∈ T.map e, (s - x) < 0} =
      #{i | ∏ j ∈ T, (t i - t j) < 0} := by
    rw [filter_map, card_map]
    simp [e]
  have h2 := card_add_card_filter_prod_sub (map_subset_map.2 (subset_univ T) :
    T.map e ⊆ univ.map e)
  rw [card_map, card_map, card_univ, hι, h1] at h2
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ,
    Function.comp_apply]
  rw [show (mapEmbedding e).toEmbedding T = T.map e from rfl, h1]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h3, h4, by omega⟩
  · rintro ⟨h3, h4, -⟩
    exact ⟨h3, h4⟩

end Count

/-! ### Lower bounds for the numbers -/

/-- `(k + 1) ^ b / b!` is a lower bound for the number of the multisets of size `k` in a set with
`b + 1` elements. -/
theorem succ_pow_le_factorial_mul_multichoose (b k : ℕ) :
    (k + 1) ^ b ≤ b ! * multichoose (b + 1) k := by
  have h := pow_succ_le_ascFactorial (k + 1) b
  rw [ascFactorial_eq_factorial_mul_choose] at h
  rwa [multichoose_eq, show b + 1 + k - 1 = k + b by omega, choose_symm_add]

/-- The sum of the numbers of multisets of size at most `m`. -/
theorem sum_range_multichoose (b m : ℕ) :
    ∑ j ∈ range (m + 1), multichoose b j = multichoose (b + 1) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, multichoose_succ_succ, add_comm]

/-- **The lower bound for one value of `k`**: for `D ≥ 1`, `k + D ≤ n` and `2 k ≤ n` the number of
the sets with `k` negative values is at least `c n ^ ⌊D/2⌋ (k + 1) ^ (⌈D/2⌉ - 1)`, with
`c = 1 / ((2 D) ^ ⌊D/2⌋ ⌊D/2⌋! (⌈D/2⌉ - 1)!)`. -/
theorem pow_mul_pow_le_mul_multichoose {D n k : ℕ} (hD : 1 ≤ D) (hk : k + D ≤ n)
    (hkn : 2 * k ≤ n) :
    n ^ (D / 2) * (k + 1) ^ ((D + 1) / 2 - 1) ≤
      (2 * D) ^ (D / 2) * (D / 2)! * ((D + 1) / 2 - 1)! *
        (multichoose ((D + 1) / 2) k * multichoose (D / 2 + 1) (n - D - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + D + m - D - k = m by omega]
  have h1 : k + D + m ≤ 2 * D * (m + 1) := by
    have : m ≤ D * m := Nat.le_mul_of_pos_left m hD
    linarith
  have h2 := succ_pow_le_factorial_mul_multichoose ((D + 1) / 2 - 1) k
  rw [show (D + 1) / 2 - 1 + 1 = (D + 1) / 2 by omega] at h2
  calc _ ≤ (2 * D * (m + 1)) ^ (D / 2) * (((D + 1) / 2 - 1)! * multichoose ((D + 1) / 2) k) := by
        gcongr
    _ ≤ (2 * D) ^ (D / 2) * ((D / 2)! * multichoose (D / 2 + 1) m) *
        (((D + 1) / 2 - 1)! * multichoose ((D + 1) / 2) k) := by
      rw [mul_pow]
      gcongr
      exact succ_pow_le_factorial_mul_multichoose _ _
    _ = _ := by ring

/-- **The lower bound for all values up to `k`**: for `D ≥ 1` and `k + D ≤ n` the number of the sets
with at most `k` negative values is at least `c n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉`, with
`c = 1 / ((D + 1) ^ ⌊D/2⌋ 2 ^ ⌈D/2⌉ ⌊D/2⌋! ⌈D/2⌉!)`. -/
theorem pow_mul_pow_le_sum_multichoose {D n k : ℕ} (hD : 1 ≤ D) (hk : k + D ≤ n) :
    n ^ (D / 2) * (k + 1) ^ ((D + 1) / 2) ≤
      (D + 1) ^ (D / 2) * 2 ^ ((D + 1) / 2) * (D / 2)! * ((D + 1) / 2)! *
        ∑ j ∈ range (k + 1), multichoose ((D + 1) / 2) j * multichoose (D / 2 + 1) (n - D - j) := by
  set b := (D + 1) / 2
  set a := D / 2
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (show D ≤ n by omega)
  have hkN : k ≤ N := by omega
  let m := min k (N / 2)
  have hm : k + 1 ≤ 2 * (m + 1) := by omega
  have h1 : ∀ j ∈ range (m + 1), (D + N) ^ a ≤
      (D + 1) ^ a * (a ! * multichoose (a + 1) (D + N - D - j)) := fun j hj => by
    have hj' : 2 * j ≤ N := by
      have := mem_range.1 hj
      omega
    have h2 : D + N ≤ (D + 1) * (D + N - D - j + 1) := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show j ≤ N by omega)
      rw [show D + N - D - j = i by omega]
      have : i ≤ D * i := Nat.le_mul_of_pos_left i hD
      nlinarith
    calc _ ≤ ((D + 1) * (D + N - D - j + 1)) ^ a := by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        exact succ_pow_le_factorial_mul_multichoose _ _
  calc (D + N) ^ a * (k + 1) ^ b ≤ (D + N) ^ a * (2 * (m + 1)) ^ b := by gcongr
    _ ≤ (D + N) ^ a * (2 ^ b * (b ! * ∑ j ∈ range (m + 1), multichoose b j)) := by
      rw [mul_pow, sum_range_multichoose]
      gcongr
      exact succ_pow_le_factorial_mul_multichoose _ _
    _ = 2 ^ b * b ! * ∑ j ∈ range (m + 1), (D + N) ^ a * multichoose b j := by
      rw [← mul_sum]
      ring
    _ ≤ 2 ^ b * b ! * ∑ j ∈ range (m + 1),
        (D + 1) ^ a * (a ! * multichoose (a + 1) (D + N - D - j)) * multichoose b j := by
      gcongr with j hj
      exact h1 j hj
    _ = (D + 1) ^ a * 2 ^ b * a ! * b ! *
        ∑ j ∈ range (m + 1), multichoose b j * multichoose (a + 1) (D + N - D - j) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      gcongr
      exact min_le_left _ _

end TopComb
