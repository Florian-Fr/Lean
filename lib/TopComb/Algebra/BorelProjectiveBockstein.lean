/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Alternating sums in `ℤ₄` of lifts from `ℤ₂`

Let `s : ℤ₂ → ℤ₄` be the section with values `0`, `1` and `ι : ℤ₂ → ℤ₄` the injection. For
`b₀, …, b_{N-1} ∈ ℤ₂` we compute `∑ᵢ (-1)ⁱ s(bᵢ)`, which is the value of the coboundary of `s ∘ a`
for a cochain `a` with values in `ℤ₂` (`TopComb.alternating_sum_four`), we compute quadratic
expressions `∑ᵢⱼ cᵢⱼ bᵢ bⱼ` for `∑ᵢ bᵢ = 0` (`TopComb.quadratic_sum`), and we show that a cochain
operation `a ↦ ∑ᵢ lᵢ a(∂ᵢ)` that takes the coboundaries to cocycles has constant coefficients
(`TopComb.sum_triple_faces`).

This is the arithmetic of the identification of `Sq¹` with the Bockstein map of
`0 → ℤ₂ → ℤ₄ → ℤ₂ → 0`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The section `ℤ₂ → ℤ₄` with the values `0` and `1`. -/
def twoSection (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

/-- The injection `ℤ₂ → ℤ₄`. -/
def twoInclusion : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * twoSection x
  map_zero' := by decide
  map_add' := by decide

/-- The injection is `x ↦ 2 s(x)`. -/
theorem twoInclusion_apply (x : ZMod 2) : twoInclusion x = 2 * twoSection x := rfl

/-- The map `ℤ₂ → ℤ₄`, `x ↦ 2 s(x)`, is injective. -/
theorem twoInclusion_injective : Function.Injective twoInclusion := by decide

/-- The elements of the image of `ℤ₂` in `ℤ₄` have order at most two. -/
theorem neg_twoInclusion : ∀ x, -twoInclusion x = twoInclusion x := by decide

/-- The section takes `0` to `0`. -/
theorem twoSection_zero : twoSection 0 = 0 := by decide

/-- The section is additive up to the product: `s(x + y) = s(x) + s(y) + 2 x y`. -/
theorem twoSection_add : ∀ x y, twoSection (x + y) =
    twoSection x + twoSection y + twoInclusion (y * x) := by decide

/-- The negative of the section: `-s(x) = s(x) + 2 s(x)`. -/
theorem neg_twoSection : ∀ x, -twoSection x = twoSection x + twoInclusion x := by decide

/-- The section with a sign: `(-1)ⁱ s(x) = s(x) + 2 i x`. -/
theorem neg_one_pow_twoSection (i : ℕ) (x : ZMod 2) :
    (-1) ^ i * twoSection x = twoSection x + twoInclusion (i * x) := by
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, one_mul, (ZMod.natCast_eq_zero_iff_even).2 h, zero_mul, map_zero, add_zero]
  · rw [h.neg_one_pow, neg_one_mul, (ZMod.natCast_eq_one_iff_odd).2 h, one_mul, neg_twoSection]

/-- **The alternating sum of the lifts**: `∑ᵢ (-1)ⁱ s(bᵢ) = s(∑ᵢ bᵢ) + ι(∑_{i<j} bᵢ bⱼ + ∑ᵢ i bᵢ)`
in `ℤ₄`. -/
theorem alternating_sum_four (b : ℕ → ZMod 2) (N : ℕ) :
    ∑ i ∈ range N, (-1) ^ i * twoSection (b i) = twoSection (∑ i ∈ range N, b i) +
      twoInclusion (∑ j ∈ range N, b j * ∑ i ∈ range j, b i +
        ∑ i ∈ range N, (i : ZMod 2) * b i) := by
  induction N with
  | zero => simp [twoSection_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ,
      neg_one_pow_twoSection, twoSection_add]
    simp only [map_add]
    generalize ∑ i ∈ range N, b i = S
    have h2 : twoInclusion (b N * S) + twoInclusion (b N * S) = 0 := by
      rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
    linear_combination -h2

/-- **Quadratic sums**: if `cᵢⱼ + cⱼᵢ = 1 + pᵢ + pⱼ` for `i ≠ j` and `∑ᵢ bᵢ = 0`, then
`∑ᵢⱼ cᵢⱼ bᵢ bⱼ = ∑_{i<j} bᵢ bⱼ + ∑ᵢ (cᵢᵢ + pᵢ) bᵢ` in `ℤ₂`. -/
theorem quadratic_sum (b p : ℕ → ZMod 2) (c : ℕ → ℕ → ZMod 2) (N : ℕ)
    (hc : ∀ i < N, ∀ j < N, i ≠ j → c i j + c j i = 1 + p i + p j)
    (hb : ∑ i ∈ range N, b i = 0) :
    ∑ i ∈ range N, ∑ j ∈ range N, c i j * (b i * b j) =
      ∑ j ∈ range N, b j * ∑ i ∈ range j, b i + ∑ i ∈ range N, (c i i + p i) * b i := by
  have key : ∀ M ≤ N, ∑ i ∈ range M, ∑ j ∈ range M, c i j * (b i * b j) =
      ∑ j ∈ range M, b j * ∑ i ∈ range j, b i + ∑ i ∈ range M, (c i i + p i) * b i +
        (∑ i ∈ range M, p i * b i) * ∑ i ∈ range M, b i := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      intro hM
      have h1 : ∑ i ∈ range M, c i M * (b i * b M) + ∑ j ∈ range M, c M j * (b M * b j) =
          b M * ∑ i ∈ range M, b i + b M * ∑ i ∈ range M, p i * b i +
            p M * b M * ∑ i ∈ range M, b i := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have h2 := hc i (by have := mem_range.1 hi; omega) M (by omega)
          (by have := mem_range.1 hi; omega)
        linear_combination (b i * b M) * h2
      have hsq : ∀ x : ZMod 2, x * x = x := by decide
      have h3 := hsq (b M)
      have h4 : (2 : ZMod 2) = 0 := rfl
      rw [sum_range_succ, sum_range_succ _ M, sum_congr rfl fun i _ => sum_range_succ _ M,
        sum_add_distrib, ih (by omega), sum_range_succ _ M, sum_range_succ _ M, sum_range_succ _ M,
        sum_range_succ _ M]
      linear_combination h1 + (c M M - p M) * h3 - (p M * b M) * h4
  rw [key N le_rfl, hb, mul_zero, add_zero]

/-! ### The coefficients of a natural operation -/

/-- The face map `t ↦ t` for `t < k` and `t ↦ t + 1` for `t ≥ k`. -/
def omitAt (k t : ℕ) : ℕ := if t < k then t else t + 1

/-- The face map `omitAt k` omits `k`. -/
theorem omitAt_ne (k t : ℕ) : omitAt k t ≠ k := by
  unfold omitAt
  split_ifs <;> omega

/-- The face maps are injective. -/
theorem omitAt_injective (k : ℕ) : Function.Injective (omitAt k) := fun s t h => by
  unfold omitAt at h
  split_ifs at h <;> omega

/-- The simplex `0, …, v - 1, v + 3, …` that omits the vertices `v`, `v + 1`, `v + 2`. -/
def omitThree (v t : ℕ) : ℕ := if t < v then t else t + 3

/-- The triple faces `∂ⱼ ∂ᵢ ∂ₖ` of the simplex `0, …, n + 2` that are equal to `omitThree v`. -/
theorem omitThree_iff {n v k i j : ℕ} (hv : v < n + 1) (hk : k < n + 3) (hi : i < n + 2)
    (hj : j < n + 1) : (∀ t < n, omitAt k (omitAt i (omitAt j t)) = omitThree v t) ↔
      (k = v ∨ k = v + 1 ∨ k = v + 2) ∧ (i = v ∨ i = v + 1) ∧ j = v := by
  constructor
  · intro h
    have omits : ∀ m < n + 3, (∀ t < n, omitAt k (omitAt i (omitAt j t)) ≠ m) →
        m = v ∨ m = v + 1 ∨ m = v + 2 := by
      intro m hm h0
      by_contra hT
      rcases Nat.lt_or_ge m v with h1 | h1
      · refine h0 m (by omega) ((h m (by omega)).trans ?_)
        rw [omitThree, ite_eq_left h1]
      · refine h0 (m - 3) (by omega) ((h _ (by omega)).trans ?_)
        rw [omitThree, ite_eq_right (by omega)]
        omega
    have h1 := omits k hk fun t _ => omitAt_ne _ _
    have h2 := omits (omitAt k i) (by unfold omitAt; split_ifs <;> omega)
      fun t _ e => omitAt_ne _ _ (omitAt_injective k e)
    have h3 := omits (omitAt k (omitAt i j)) (by unfold omitAt; split_ifs <;> omega)
      fun t _ e => omitAt_ne _ _ (omitAt_injective i (omitAt_injective k e))
    unfold omitAt at h2 h3
    split_ifs at h2 h3 <;> omega
  · intro h t _
    unfold omitAt omitThree
    split_ifs <;> omega

/-- **The coefficients of a natural operation**: for the cochain `x` that is one on the simplex
`omitThree v` and zero on the other simplices, the sum `∑ₖ ∑ᵢ lᵢ ∑ⱼ x(∂ⱼ ∂ᵢ ∂ₖ)` over the faces of
the simplex `0, …, n + 2` is `lᵥ + lᵥ₊₁`. -/
theorem sum_triple_faces (l : ℕ → ZMod 2) {n v : ℕ} (hv : v < n + 1) :
    ∑ k ∈ range (n + 3), ∑ i ∈ range (n + 2), l i * ∑ j ∈ range (n + 1),
      (if ∀ t < n, omitAt k (omitAt i (omitAt j t)) = omitThree v t then 1 else 0 : ZMod 2) =
        l v + l (v + 1) := by
  have h1 : ∀ k ∈ range (n + 3), ∑ i ∈ range (n + 2), l i * ∑ j ∈ range (n + 1),
      (if ∀ t < n, omitAt k (omitAt i (omitAt j t)) = omitThree v t then 1 else 0 : ZMod 2) =
        if k = v ∨ k = v + 1 ∨ k = v + 2 then l v + l (v + 1) else 0 := by
    intro k hk
    have h2 : ∀ i ∈ range (n + 2), l i * ∑ j ∈ range (n + 1),
        (if ∀ t < n, omitAt k (omitAt i (omitAt j t)) = omitThree v t then 1 else 0 : ZMod 2) =
          if (k = v ∨ k = v + 1 ∨ k = v + 2) ∧ (i = v ∨ i = v + 1) then l i else 0 := by
      intro i hi
      rw [sum_congr rfl fun j hj => if_congr (omitThree_iff hv (mem_range.1 hk) (mem_range.1 hi)
        (mem_range.1 hj)) rfl rfl]
      by_cases h : (k = v ∨ k = v + 1 ∨ k = v + 2) ∧ (i = v ∨ i = v + 1)
      · simp only [h.1, h.2, true_and]
        rw [sum_ite_eq' (range (n + 1)) v, ite_eq_left (mem_range.2 hv), ite_eq_left trivial,
          mul_one]
      · rw [ite_eq_right h, sum_eq_zero fun j _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩,
          mul_zero]
    rw [sum_congr rfl h2]
    by_cases h : k = v ∨ k = v + 1 ∨ k = v + 2
    · rw [ite_eq_left h, ← sum_filter, show (range (n + 2)).filter
        (fun i => (k = v ∨ k = v + 1 ∨ k = v + 2) ∧ (i = v ∨ i = v + 1)) = {v, v + 1} by
          ext i
          simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          omega, sum_pair (by omega)]
    · rw [ite_eq_right h]
      exact sum_eq_zero fun i _ => ite_eq_right fun h' => h h'.1
  rw [sum_congr rfl h1, ← sum_filter, show (range (n + 3)).filter
    (fun k => k = v ∨ k = v + 1 ∨ k = v + 2) = {v, v + 1, v + 2} by
      ext k
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      omega, sum_insert (by simp), sum_pair (by omega), CharTwo.add_self_eq_zero, add_zero]

end TopComb
