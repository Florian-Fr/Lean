module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Realization of set systems by points and hyperplanes

A family of `m` subsets of an `n`-element set, given by its incidence matrix, is realizable in `ℝ ^
d` if there are `n` points and `m` hyperplanes such that the `j`-th point is on the positive side of
the `i`-th hyperplane exactly if `j` is in the `i`-th set. Every family of `exp (δ n)` sets is
realizable in dimension `(1 / 2 + ε) n`, where `δ > 0` depends on `ε` only and `n` is large.

## Main results

* `IsHyperplaneRealizable`: the definition; `IsHyperplaneRealizable.strict` moves the points off the
  hyperplanes.
* `isHyperplaneRealizable_of_signChanges_le`: rows with at most `d` sign changes are realized by
  points of the moment curve.
* `sum_weight_mul_pow_signChanges_le`: the generating function of the number of sign changes of a
  random word.
* `card_perm_signChanges_le`: a random permutation of a word of length `n` has at most
  `(1 / 2 + ε) n` sign changes, up to a set of measure `(n + 1) exp (-2 ε ^ 2 n)`.
* `isHyperplaneRealizable_half_add`: the upper bound `(1 / 2 + ε) n` for the dimension.

## References

* N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set systems and probabilistic
  communication complexity*, 26th Annual Symposium on Foundations of Computer Science (1985),
  277–280.
-/

@[expose] public section

open Finset Real

namespace TopComb

section Definition

variable {μ ν : Type*}

/-- The rows of the Boolean matrix `M` are the partitions of points in `ℝ ^ d`, one for every
column, by hyperplanes: `M i j` holds if and only if the `j`-th point is on the open positive side
of the `i`-th hyperplane `a i ⬝ᵥ x + b i = 0`. The normal vectors may be zero, which gives constant
rows. -/
def IsHyperplaneRealizable (M : μ → ν → Bool) (d : ℕ) : Prop :=
  ∃ (P : ν → Fin d → ℝ) (a : μ → Fin d → ℝ) (b : μ → ℝ),
    ∀ i j, M i j = true ↔ 0 < a i ⬝ᵥ P j + b i

/-- The points of a realization can be taken off the hyperplanes. -/
theorem IsHyperplaneRealizable.strict [Finite ν] {M : μ → ν → Bool} {d : ℕ}
    (h : IsHyperplaneRealizable M d) :
    ∃ (P : ν → Fin d → ℝ) (a : μ → Fin d → ℝ) (b : μ → ℝ), ∀ i j,
      (M i j = true → 0 < a i ⬝ᵥ P j + b i) ∧ (M i j = false → a i ⬝ᵥ P j + b i < 0) := by
  classical
  have := Fintype.ofFinite ν
  obtain ⟨P, a, b, h⟩ := h
  have h1 : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ j, M i j = true → δ < a i ⬝ᵥ P j + b i := fun i => by
    rcases (univ.filter fun j => M i j = true).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun j hj => ?_⟩
      have : j ∈ univ.filter fun j => M i j = true := by simpa using hj
      simp [h0] at this
    · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image _ (fun j => a i ⬝ᵥ P j + b i) h0
      have h2 := (h i j₀).1 (mem_filter.1 hj₀).2
      exact ⟨(a i ⬝ᵥ P j₀ + b i) / 2, by linarith, fun j hj => by
        have := hmin j (by simpa using hj)
        linarith⟩
  choose δ hδ hδM using h1
  refine ⟨P, a, fun i => b i - δ i, fun i j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · linarith [hδM i j hj]
  · have h2 : ¬ 0 < a i ⬝ᵥ P j + b i := fun h0 => by simp [(h i j).2 h0] at hj
    linarith [hδ i]

/-- A realization stays a realization after a permutation of the columns. -/
theorem IsHyperplaneRealizable.of_comp_equiv {ν' : Type*} {M : μ → ν → Bool} {d : ℕ} (e : ν' ≃ ν)
    (h : IsHyperplaneRealizable (fun i j => M i (e j)) d) : IsHyperplaneRealizable M d := by
  obtain ⟨P, a, b, h⟩ := h
  exact ⟨fun j => P (e.symm j), a, b, fun i j => by simpa using h i (e.symm j)⟩

end Definition

/-- The positions of the sign changes of a word: the indices `i` with `u i ≠ u (i + 1)`. -/
def signChanges {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => ∃ h : i.1 + 1 < n, u i ≠ u ⟨i.1 + 1, h⟩

section MomentCurve

open Polynomial

/-- A word with at most `d` sign changes is the sign pattern of a polynomial of degree at most `d`
at the points `0, 1, …, n - 1`. -/
theorem exists_polynomial_of_signChanges {n : ℕ} (u : Fin n → Bool) :
    ∃ p : ℝ[X], p.natDegree ≤ (signChanges u).card ∧ ∀ j : Fin n,
      (u j = true → 0 < p.eval (j : ℝ)) ∧ (u j = false → p.eval (j : ℝ) < 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp, fun j => j.elim0⟩
  let s : ℝ := if u ⟨0, hn⟩ then 1 else -1
  let p : ℝ[X] := C s * ∏ i ∈ signChanges u, (C ((i : ℝ) + 1 / 2) - X)
  have hp : ∀ x : ℝ, p.eval x = s * ∏ i ∈ signChanges u, ((i : ℝ) + 1 / 2 - x) := fun x => by
    simp [p, eval_prod]
  refine ⟨p, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc ∑ i ∈ signChanges u, (C (((i : ℕ) : ℝ) + 1 / 2) - X : ℝ[X]).natDegree ≤
          ∑ _i ∈ signChanges u, 1 := sum_le_sum fun i _ => by
            refine (natDegree_sub_le _ _).trans ?_
            simp
      _ = _ := by simp
  -- the sign at `j` by induction
  have hstep : ∀ (k : ℕ) (h : k < n), 0 < (if u ⟨k, h⟩ then (1 : ℝ) else -1) * p.eval (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [hp]
      have h1 : 0 < ∏ i ∈ signChanges u, (((i : ℕ) : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ)) :=
        prod_pos fun i _ => by
          have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
          push_cast
          linarith
      have h2 : s * s = 1 := by
        simp only [s]
        split_ifs <;> norm_num
      calc (0 : ℝ) < s * s * ∏ i ∈ signChanges u, (((i : ℕ) : ℝ) + 1 / 2 - ((0 : ℕ) : ℝ)) := by
            rw [h2, one_mul]
            exact h1
        _ = _ := by rw [mul_assoc]
    | succ k ih =>
      intro h
      have hk : k < n := by omega
      have h1 := ih hk
      -- the quotient of the values at `k` and `k + 1`
      have hother : ∀ i ∈ signChanges u, i ≠ ⟨k, hk⟩ →
          0 < ((i : ℕ) + 1 / 2 - (k : ℝ)) * ((i : ℕ) + 1 / 2 - ((k + 1 : ℕ) : ℝ)) := by
        intro i _ hi
        have hi' : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        rcases lt_or_gt_of_ne hi' with h2 | h2
        · have h3 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h2
          push_cast
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have h3 : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h2
          push_cast
          exact mul_pos (by linarith) (by linarith)
      have hs2 : s * s = 1 := by
        simp only [s]
        split_ifs <;> norm_num
      have hprod : p.eval (k : ℝ) * p.eval ((k + 1 : ℕ) : ℝ) =
          ∏ i ∈ signChanges u,
            (((i : ℕ) + 1 / 2 - (k : ℝ)) * ((i : ℕ) + 1 / 2 - ((k + 1 : ℕ) : ℝ))) := by
        rw [hp, hp, prod_mul_distrib]
        linear_combination (∏ i ∈ signChanges u, (((i : ℕ) : ℝ) + 1 / 2 - (k : ℝ))) *
          (∏ i ∈ signChanges u, (((i : ℕ) : ℝ) + 1 / 2 - ((k + 1 : ℕ) : ℝ))) * hs2
      by_cases hc : u ⟨k, hk⟩ = u ⟨k + 1, h⟩
      · have h2 : 0 < p.eval (k : ℝ) * p.eval ((k + 1 : ℕ) : ℝ) := by
          rw [hprod]
          refine prod_pos fun i hi => hother i hi ?_
          rintro rfl
          obtain ⟨_, h3⟩ := (mem_filter.1 hi).2
          exact h3 hc
        rw [← hc]
        cases hu : u ⟨k, hk⟩ <;> simp only [hu, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢
        · nlinarith
        · nlinarith
      · have hmem : (⟨k, hk⟩ : Fin n) ∈ signChanges u := mem_filter.2 ⟨mem_univ _, h, hc⟩
        have h2 : p.eval (k : ℝ) * p.eval ((k + 1 : ℕ) : ℝ) < 0 := by
          rw [hprod, ← mul_prod_erase _ _ hmem]
          refine mul_neg_of_neg_of_pos ?_ (prod_pos fun i hi =>
            hother i (mem_of_mem_erase hi) (ne_of_mem_erase hi))
          push_cast
          linarith
        cases hu : u ⟨k, hk⟩ <;> cases hu' : u ⟨k + 1, h⟩
        · exact absurd (hu.trans hu'.symm) hc
        · simp only [hu, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢
          nlinarith
        · simp only [hu, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢
          nlinarith
        · exact absurd (hu.trans hu'.symm) hc
  intro j
  have h1 := hstep j j.2
  constructor <;> intro hj <;>
    simp only [Fin.eta, hj, Bool.false_eq_true, ite_true, ite_false] at h1
  · linarith
  · linarith

/-- **Points of the moment curve**: if every row of a Boolean matrix has at most `d` sign changes,
the matrix is realizable in `ℝ ^ d`. -/
theorem isHyperplaneRealizable_of_signChanges_le {μ : Type*} {n d : ℕ} {M : μ → Fin n → Bool}
    (h : ∀ i, (signChanges (M i)).card ≤ d) : IsHyperplaneRealizable M d := by
  choose p hp1 hp2 using fun i => exists_polynomial_of_signChanges (M i)
  refine ⟨fun j k => (j : ℝ) ^ (k.1 + 1), fun i k => (p i).coeff (k.1 + 1), fun i => (p i).coeff 0,
    fun i j => ?_⟩
  have h1 : (fun k : Fin d => (p i).coeff (k.1 + 1)) ⬝ᵥ (fun k : Fin d => (j : ℝ) ^ (k.1 + 1)) +
      (p i).coeff 0 = (p i).eval (j : ℝ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((hp1 i).trans (h i))), sum_range_succ', pow_zero,
      mul_one, dotProduct, ← Fin.sum_univ_eq_sum_range (fun k => (p i).coeff (k + 1) *
        (j : ℝ) ^ (k + 1))]
  rw [h1]
  refine ⟨(hp2 i j).1, fun h2 => ?_⟩
  by_contra h3
  exact lt_asymm h2 ((hp2 i j).2 (Bool.eq_false_iff.2 h3))

end MomentCurve

section RandomWords

/-- The number of sign changes of a word with a letter put in front. -/
theorem card_signChanges_cons {n : ℕ} (b : Bool) (v : Fin (n + 1) → Bool) :
    (signChanges (Fin.cons b v : Fin (n + 2) → Bool)).card =
      (signChanges v).card + if b ≠ v 0 then 1 else 0 := by
  have h0 : (∃ h : (0 : Fin (n + 2)).1 + 1 < n + 2, (Fin.cons b v : Fin (n + 2) → Bool) 0 ≠
      (Fin.cons b v : Fin (n + 2) → Bool) ⟨(0 : Fin (n + 2)).1 + 1, h⟩) ↔ b ≠ v 0 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
  have hs : ∀ i : Fin (n + 1), (∃ h : i.succ.1 + 1 < n + 2,
      (Fin.cons b v : Fin (n + 2) → Bool) i.succ ≠
        (Fin.cons b v : Fin (n + 2) → Bool) ⟨i.succ.1 + 1, h⟩) ↔
      ∃ h : i.1 + 1 < n + 1, v i ≠ v ⟨i.1 + 1, h⟩ := fun i =>
    ⟨fun ⟨h1, h⟩ => ⟨Nat.lt_of_succ_lt_succ h1, h⟩, fun ⟨h1, h⟩ => ⟨Nat.succ_lt_succ h1, h⟩⟩
  unfold signChanges
  rw [Fin.card_filter_univ_succ]
  simp only [h0, hs]
  split_ifs <;> rfl

/-- The weight of a word whose letters are chosen independently, `true` with probability `p`. -/
noncomputable def wordWeight (p : ℝ) {n : ℕ} (u : Fin n → Bool) : ℝ :=
  ∏ i, if u i then p else 1 - p

/-- Sums over words by the first letter. -/
theorem sum_words_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ u, f u =
      ∑ v : Fin n → Bool, f (Fin.cons true v) + ∑ v : Fin n → Bool, f (Fin.cons false v) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

theorem wordWeight_cons (p : ℝ) {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    wordWeight p (Fin.cons b v : Fin (n + 1) → Bool) =
      (if b then p else 1 - p) * wordWeight p v := by
  simp [wordWeight, Fin.prod_univ_succ]

/-- The inequality for one step of the recursion. -/
theorem quadratic_step_le {p z a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : 1 ≤ z) :
    p * (p * a + z * (1 - p) * b) ^ 2 + (1 - p) * (z * p * a + (1 - p) * b) ^ 2 ≤
      ((1 + z) / 2) ^ 2 * (p * a ^ 2 + (1 - p) * b ^ 2) := by
  set l := (1 + z) / 2 with hl
  set m := (z - 1) / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hml : m ≤ l := by rw [hm, hl]; linarith
  have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hpq4 : 4 * (p * (1 - p)) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hz' : z = l + m := by rw [hl, hm]; ring
  have h1 : (1 : ℝ) = l - m := by rw [hl, hm]; ring
  have key : l ^ 2 * (p * a ^ 2 + (1 - p) * b ^ 2) - (p * (p * a + z * (1 - p) * b) ^ 2 +
      (1 - p) * (z * p * a + (1 - p) * b) ^ 2) =
      p * (1 - p) * (l * (a - b) - 2 * m * (p * a - (1 - p) * b)) ^ 2 +
        (p * a - (1 - p) * b) ^ 2 * (2 * l * m - m ^ 2 - 4 * (p * (1 - p)) * m ^ 2) := by
    rw [hl, hm]
    ring
  have h2 : 0 ≤ 2 * l * m - m ^ 2 - 4 * (p * (1 - p)) * m ^ 2 := by
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 hml), mul_nonneg (sub_nonneg.2 hpq4) (sq_nonneg m)]
  have h3 := mul_nonneg hpq (sq_nonneg (l * (a - b) - 2 * m * (p * a - (1 - p) * b)))
  have h4 := mul_nonneg (sq_nonneg (p * a - (1 - p) * b)) h2
  linarith

/-- **The generating function of the number of sign changes** of a random word of length `n + 1` is
at most `((1 + z) / 2) ^ n` for `z ≥ 1`, for every probability of the letters. -/
theorem sum_weight_mul_pow_signChanges_le {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : 1 ≤ z)
    (n : ℕ) : ∑ u : Fin (n + 1) → Bool, wordWeight p u * z ^ (signChanges u).card ≤
      ((1 + z) / 2) ^ n := by
  let A : ℕ → Bool → ℝ := fun n b =>
    ∑ v : Fin n → Bool, wordWeight p v * z ^ (signChanges (Fin.cons b v : Fin (n + 1) → Bool)).card
  have hA0 : ∀ b, A 0 b = 1 := fun b => by
    have h1 : ∀ u : Fin 1 → Bool, signChanges u = ∅ := fun u => by
      refine filter_eq_empty_iff.2 fun i _ => ?_
      rintro ⟨h, -⟩
      omega
    simp [A, wordWeight, h1]
  have hA : ∀ n b, A (n + 1) b = p * z ^ (if b ≠ true then 1 else 0) * A n true +
      (1 - p) * z ^ (if b ≠ false then 1 else 0) * A n false := by
    intro n b
    simp only [A]
    rw [sum_words_succ, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun v _ => ?_
    · rw [wordWeight_cons, card_signChanges_cons, pow_add, Fin.cons_zero]
      simp only [ite_true]
      ring
    · rw [wordWeight_cons, card_signChanges_cons, pow_add, Fin.cons_zero]
      simp only [Bool.false_eq_true, ite_false]
      ring
  have hquad : ∀ n, p * A n true ^ 2 + (1 - p) * A n false ^ 2 ≤ (((1 + z) / 2) ^ n) ^ 2 := by
    intro n
    induction n with
    | zero => simp [hA0]
    | succ n ih =>
      have h1 : A (n + 1) true = p * A n true + z * (1 - p) * A n false := by
        rw [hA]
        simp only [ne_eq, not_true_eq_false, Bool.true_eq_false, not_false_eq_true, ite_true,
          ite_false, pow_zero, pow_one]
        ring
      have h2 : A (n + 1) false = z * p * A n true + (1 - p) * A n false := by
        rw [hA]
        simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, ite_true,
          ite_false, pow_zero, pow_one]
        ring
      rw [h1, h2]
      refine (quadratic_step_le hp0 hp1 hz).trans ?_
      rw [pow_succ' ((1 + z) / 2) n, mul_pow]
      exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
  have htotal : ∑ u : Fin (n + 1) → Bool, wordWeight p u * z ^ (signChanges u).card =
      p * A n true + (1 - p) * A n false := by
    rw [sum_words_succ, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun v _ => ?_
    · rw [wordWeight_cons]
      simp only [ite_true]
      ring
    · rw [wordWeight_cons]
      simp only [Bool.false_eq_true, ite_false]
      ring
  rw [htotal]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine le_trans ?_ (hquad n)
  have : 0 ≤ p * (1 - p) * (A n true - A n false) ^ 2 :=
    mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)
  nlinarith

/-- **A tail bound for the number of sign changes** of a random word of length `n`. -/
theorem sum_weight_signChanges_ge_le {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) {n : ℕ}
    (hn : 0 < n) :
    ∑ u : Fin n → Bool with (1 / 2 + ε) * n ≤ (signChanges u).card, wordWeight p u ≤
      exp (-(2 * ε ^ 2 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set z : ℝ := exp (4 * ε) with hz
  have hz1 : 1 ≤ z := one_le_exp (by positivity)
  have hw : ∀ u : Fin (m + 1) → Bool, 0 ≤ wordWeight p u := fun u => prod_nonneg fun i _ => by
    split_ifs
    exacts [hp0, by linarith]
  have h1 : (∑ u : Fin (m + 1) → Bool with (1 / 2 + ε) * (m + 1 : ℕ) ≤ (signChanges u).card,
      wordWeight p u) * exp (4 * ε * ((1 / 2 + ε) * (m + 1 : ℕ))) ≤ ((1 + z) / 2) ^ m := by
    refine le_trans ?_ (sum_weight_mul_pow_signChanges_le hp0 hp1 hz1 m)
    rw [sum_mul]
    refine (sum_le_sum fun u hu => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun u _ _ => mul_nonneg (hw u) (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ (hw u)
    rw [hz, ← exp_nat_mul]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (mem_filter.1 hu).2 (show 0 ≤ 4 * ε by positivity)
    linarith
  have h2 : (1 + z) / 2 ≤ exp (2 * ε + 2 * ε ^ 2) := by
    have h3 : (1 + z) / 2 = exp (2 * ε) * cosh (2 * ε) := by
      rw [cosh_eq, hz, mul_div_assoc', mul_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
        add_comm, show 2 * ε + 2 * ε = 4 * ε by ring]
    rw [h3, exp_add]
    refine mul_le_mul_of_nonneg_left ((cosh_le_exp_half_sq _).trans (le_of_eq ?_)) (exp_pos _).le
    congr 1
    ring
  have h3 : ((1 + z) / 2) ^ m ≤ exp ((2 * ε + 2 * ε ^ 2) * (m + 1 : ℕ)) := by
    calc ((1 + z) / 2) ^ m ≤ ((1 + z) / 2) ^ (m + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
      _ ≤ exp (2 * ε + 2 * ε ^ 2) ^ (m + 1) := pow_le_pow_left₀ (by positivity) h2 _
      _ = _ := by rw [← exp_nat_mul, mul_comm]
  have h4 := h1.trans h3
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub] at h4
  refine h4.trans (le_of_eq ?_)
  congr 1
  ring

/-- The largest term of the binomial expansion of `(k + (n - k)) ^ n` is the one with index `k`. -/
theorem pow_le_succ_mul_choose_mul {n k : ℕ} (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose k * (k ^ k * (n - k) ^ (n - k))) := by
  let T : ℕ → ℕ := fun j => n.choose j * (k ^ j * (n - k) ^ (n - j))
  have hstep : ∀ j < n, T (j + 1) * ((j + 1) * (n - k)) = T j * ((n - j) * k) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq n j
    have h2 : n - j = n - (j + 1) + 1 := by omega
    simp only [T]
    calc n.choose (j + 1) * (k ^ (j + 1) * (n - k) ^ (n - (j + 1))) * ((j + 1) * (n - k)) =
          n.choose (j + 1) * (j + 1) * (k ^ (j + 1) * (n - k) ^ (n - (j + 1) + 1)) := by ring
      _ = _ := by rw [h1, ← h2]; ring
  have hup : ∀ j, j < k → T j ≤ T (j + 1) := by
    intro j hj
    have h1 := hstep j (by omega)
    have h2 : (j + 1) * (n - k) ≤ (n - j) * k := by
      obtain ⟨a, rfl⟩ : ∃ a, k = j + 1 + a := ⟨k - (j + 1), by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = j + 1 + a + b := ⟨n - (j + 1 + a), by omega⟩
      rw [show j + 1 + a + b - (j + 1 + a) = b by omega,
        show j + 1 + a + b - j = 1 + a + b by omega]
      nlinarith
    have h3 : 0 < (n - j) * k := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_right (h1.symm.le.trans ?_) h3
    exact Nat.mul_le_mul_left _ h2
  have hdown : ∀ j, k ≤ j → j < n → T (j + 1) ≤ T j := by
    intro j hj hjn
    have h1 := hstep j hjn
    have h2 : (n - j) * k ≤ (j + 1) * (n - k) := by
      obtain ⟨a, rfl⟩ : ∃ a, j = k + a := ⟨j - k, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = k + a + 1 + b := ⟨n - (k + a + 1), by omega⟩
      rw [show k + a + 1 + b - (k + a) = 1 + b by omega,
        show k + a + 1 + b - k = a + 1 + b by omega]
      nlinarith
    have h3 : 0 < (j + 1) * (n - k) := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_right (h1.le.trans ?_) h3
    exact Nat.mul_le_mul_left _ h2
  have hmax : ∀ j ≤ n, T j ≤ T k := by
    intro j hj
    rcases le_total j k with h | h
    · exact Nat.decreasingInduction' (motive := fun i => T i ≤ T k)
        (fun i hi _ ih => (hup i hi).trans ih) h le_rfl
    · induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact (hdown i hi (by omega)).trans (ih (by omega))
  calc n ^ n = (k + (n - k)) ^ n := by rw [Nat.add_sub_cancel' hk]
    _ = ∑ j ∈ range (n + 1), T j := by
        rw [add_pow]
        exact sum_congr rfl fun j _ => by simp only [T, Nat.cast_id]; ring
    _ ≤ ∑ _j ∈ range (n + 1), T k := sum_le_sum fun j hj =>
        hmax j (Nat.lt_succ_iff.1 (mem_range.1 hj))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- The number of letters `true` of a word. -/
def ones {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => u i = true

theorem wordWeight_eq (p : ℝ) {n : ℕ} (u : Fin n → Bool) :
    wordWeight p u = p ^ (ones u).card * (1 - p) ^ (n - (ones u).card) := by
  classical
  rw [wordWeight, prod_ite, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => u i = true)
  rw [card_univ, Fintype.card_fin] at this
  simp only [ones]
  omega

/-- The words with `k` letters `true` and many sign changes are a small part of all words with `k`
letters `true`. -/
theorem card_words_signChanges_ge_le {ε : ℝ} (hε : 0 ≤ ε) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
      (1 / 2 + ε) * n ≤ (signChanges u).card).card : ℝ) ≤
        (n + 1) * exp (-(2 * ε ^ 2 * n)) * n.choose k := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set p : ℝ := k / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).2 (Nat.cast_le.2 hk)
  set W := p ^ k * (1 - p) ^ (n - k) with hW
  have hWn : W * n ^ n = (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) := by
    have h1 : 1 - p = ((n - k : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hk, hp]
      field_simp
    have h2 : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hW, h1, hp, div_pow, div_pow, h2]
    field_simp
  have h3 : (1 : ℝ) ≤ (n + 1) * n.choose k * W := by
    have h4 : (n : ℝ) ^ n ≤
        (n + 1) * (n.choose k * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
      exact_mod_cast pow_le_succ_mul_choose_mul hk
    rw [← hWn] at h4
    have h5 : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    refine le_of_mul_le_mul_right ?_ h5
    linarith
  have hw : ∀ u : Fin n → Bool, 0 ≤ wordWeight p u := fun u => prod_nonneg fun i _ => by
    split_ifs
    exacts [hp0, by linarith]
  have h6 : ((univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
      (1 / 2 + ε) * n ≤ (signChanges u).card).card : ℝ) * W ≤ exp (-(2 * ε ^ 2 * n)) := by
    refine le_trans ?_ (sum_weight_signChanges_ge_le hp0 hp1 hε hn)
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun u => wordWeight p u) fun u hu => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hw u)
    · rw [wordWeight_eq, (mem_filter.1 hu).2.1]
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩
  calc ((univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
        (1 / 2 + ε) * n ≤ (signChanges u).card).card : ℝ) ≤
        ((univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
          (1 / 2 + ε) * n ≤ (signChanges u).card).card : ℝ) * ((n + 1) * n.choose k * W) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h3
    _ = ((univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
          (1 / 2 + ε) * n ≤ (signChanges u).card).card : ℝ) * W * ((n + 1) * n.choose k) := by ring
    _ ≤ exp (-(2 * ε ^ 2 * n)) * ((n + 1) * n.choose k) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

end RandomWords

section Permutations

variable {n : ℕ}

/-- Words with the same number of letters `true` differ by a permutation. -/
theorem exists_perm_comp_eq {u w : Fin n → Bool} (h : (ones u).card = (ones w).card) :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ = u := by
  classical
  have h1 : Fintype.card {i // u i = true} = Fintype.card {i // w i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  have e := Fintype.equivOfCardEq h1
  refine ⟨e.extendSubtype, funext fun i => ?_⟩
  by_cases hi : u i = true
  · have h2 := (e.extendSubtype_mem i hi)
    exact h2.trans hi.symm
  · have h2 := (e.extendSubtype_not_mem i hi)
    rw [Function.comp_apply, Bool.eq_false_iff.2 h2, Bool.eq_false_iff.2 hi]

/-- **Random permutations of a word**: at most `(n + 1) exp (-2 ε ^ 2 n) n!` permutations of a word
of length `n` have at least `(1 / 2 + ε) n` sign changes. -/
theorem card_perm_signChanges_le {ε : ℝ} (hε : 0 ≤ ε) (hn : 0 < n) (w : Fin n → Bool) :
    ((univ.filter fun σ : Equiv.Perm (Fin n) =>
      (1 / 2 + ε) * n ≤ (signChanges (w ∘ σ)).card).card : ℝ) ≤
        (n + 1) * exp (-(2 * ε ^ 2 * n)) * n.factorial := by
  classical
  set k := (ones w).card with hk
  have hkn : k ≤ n := (card_filter_le _ _).trans (by simp)
  set S := (univ.filter fun σ : Equiv.Perm (Fin n) => w ∘ σ = w).card with hS
  have hones : ∀ σ : Equiv.Perm (Fin n), (ones (w ∘ σ)).card = k := fun σ => by
    refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h)
      fun j hj => ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
    · exact ⟨σ.symm j, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 hj).2⟩, by simp⟩
  -- all fibers have the same number of elements
  have hfib : ∀ u : Fin n → Bool, (ones u).card = k →
      (univ.filter fun σ : Equiv.Perm (Fin n) => w ∘ σ = u).card = S := fun u hu => by
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (u := u) (w := w) (hu.trans hk)
    refine card_bij (fun σ _ => τ.symm.trans σ) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_)
      fun σ hσ => ?_
    · refine mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩
      have h1 := congrFun ((mem_filter.1 hσ).2.trans hτ.symm) (τ.symm i)
      simpa using h1
    · ext i
      have := congrArg (fun ρ : Equiv.Perm (Fin n) => ρ (τ i)) h
      simpa using congrArg Fin.val this
    · refine ⟨τ.trans σ, mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩, by ext; simp⟩
      have h1 := congrFun (mem_filter.1 hσ).2 (τ i)
      have h2 := congrFun hτ i
      simp only [Function.comp_apply, Equiv.trans_apply] at h1 h2 ⊢
      rw [h1, h2]
  have hcount : ∀ Q : Finset (Fin n → Bool), (∀ u ∈ Q, (ones u).card = k) →
      (univ.filter fun σ : Equiv.Perm (Fin n) => w ∘ σ ∈ Q).card = Q.card * S := fun Q hQ => by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun σ : Equiv.Perm (Fin n) => w ∘ σ ∈ Q)
      (f := fun σ : Equiv.Perm (Fin n) => w ∘ σ) (t := Q)
      (fun σ hσ => (mem_filter.1 hσ).2), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun u hu => ?_
    rw [← hfib u (hQ u hu), filter_filter]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
  have hall : n.factorial = n.choose k * S := by
    have h1 := hcount (univ.filter fun u => (ones u).card = k) fun u hu => (mem_filter.1 hu).2
    have h2 : (univ.filter fun u : Fin n → Bool => (ones u).card = k).card = n.choose k := by
      have h3 : (powersetCard k (univ : Finset (Fin n))).card = n.choose k := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [← h3]
      refine card_bij (fun u _ => ones u) (fun u hu => ?_) (fun u _ v _ h => ?_) fun s hs => ?_
      · exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hu).2⟩
      · funext i
        have h4 : i ∈ ones u ↔ i ∈ ones v := by rw [h]
        simp only [ones, mem_filter, mem_univ, true_and] at h4
        exact Bool.eq_iff_iff.2 h4
      · have h4 : ones (fun i => decide (i ∈ s)) = s := by
          ext i
          simp [ones]
        exact ⟨fun i => decide (i ∈ s), mem_filter.2 ⟨mem_univ _, by
          rw [h4]
          exact (mem_powersetCard.1 hs).2⟩, h4⟩
    rw [h2] at h1
    have h5 : (univ.filter fun σ : Equiv.Perm (Fin n) =>
        w ∘ σ ∈ univ.filter fun u : Fin n → Bool => (ones u).card = k) = univ :=
      filter_true_of_mem fun σ _ => mem_filter.2 ⟨mem_univ _, hones σ⟩
    rw [← h1, h5, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hbad : (univ.filter fun σ : Equiv.Perm (Fin n) =>
      (1 / 2 + ε) * n ≤ (signChanges (w ∘ σ)).card).card =
      (univ.filter fun u : Fin n → Bool => (ones u).card = k ∧
        (1 / 2 + ε) * n ≤ (signChanges u).card).card * S := by
    rw [← hcount _ fun u hu => (mem_filter.1 hu).2.1]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, hones]
  rw [hbad, hall, Nat.cast_mul, Nat.cast_mul]
  calc _ ≤ (n + 1) * exp (-(2 * ε ^ 2 * n)) * n.choose k * (S : ℝ) :=
        mul_le_mul_of_nonneg_right (card_words_signChanges_ge_le hε hn hkn) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **An order of the columns with few sign changes** in every row, if the number of rows is less
than `exp (2 ε ^ 2 n) / (n + 1)`. -/
theorem exists_perm_signChanges_le {ε : ℝ} (hε : 0 ≤ ε) (hn : 0 < n) {m : ℕ}
    (hm : m * ((n + 1) * exp (-(2 * ε ^ 2 * n))) < 1) (M : Fin m → Fin n → Bool) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ((signChanges (M i ∘ σ)).card : ℝ) < (1 / 2 + ε) * n := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (univ : Finset (Equiv.Perm (Fin n))) ⊆ univ.biUnion fun i : Fin m =>
      univ.filter fun σ => (1 / 2 + ε) * n ≤ (signChanges (M i ∘ σ)).card := fun σ _ => by
    obtain ⟨i, hi⟩ := hcon σ
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have h2 : (n.factorial : ℝ) ≤ ∑ i : Fin m, ((univ.filter fun σ : Equiv.Perm (Fin n) =>
      (1 / 2 + ε) * n ≤ (signChanges (M i ∘ σ)).card).card : ℝ) := by
    have h3 := (card_le_card h1).trans card_biUnion_le
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h3
    exact_mod_cast h3
  have h3 := h2.trans (sum_le_sum fun i _ => card_perm_signChanges_le hε hn (M i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  have h5 := mul_lt_mul_of_pos_right hm h4
  linarith

/-- **Realization in half the dimension** (Theorem 1.1 (i) of N. Alon, P. Frankl and V. Rödl,
*Geometrical realization of set systems and probabilistic communication complexity*, 1985): for
`ε > 0` there is `δ > 0` such that for all large `n` every family of at most `exp (δ n)` subsets of
an `n`-element set is realizable by points and hyperplanes in dimension at most `(1 / 2 + ε) n`. -/
theorem isHyperplaneRealizable_half_add {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ exp (δ * n) →
      ∀ M : Fin m → Fin n → Bool, IsHyperplaneRealizable M ⌊(1 / 2 + ε) * n⌋₊ := by
  -- `(n + 1) exp (-ε ^ 2 n)` is small
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (n + 1 : ℝ) < exp (ε ^ 2 * n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 / (ε ^ 2) ^ 2))
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h2 : 1 < (n : ℝ) := ((le_max_left _ _).trans_lt hN).trans_le h1
    have h3 : 4 / (ε ^ 2) ^ 2 < n := ((le_max_right _ _).trans_lt hN).trans_le h1
    rw [div_lt_iff₀ (by positivity)] at h3
    have h4 := quadratic_le_exp_of_nonneg (show 0 ≤ ε ^ 2 * n by positivity)
    have h5 : 2 * (n : ℝ) < (ε ^ 2 * n) ^ 2 / 2 := by nlinarith
    have h6 : 0 ≤ ε ^ 2 * n := by positivity
    linarith
  refine ⟨ε ^ 2, by positivity, max N 1, fun n hn m hm M => ?_⟩
  have hn1 : 0 < n := (le_max_right N 1).trans hn
  obtain ⟨σ, hσ⟩ := exists_perm_signChanges_le hε.le hn1 (m := m) (by
    have h1 := hN n ((le_max_left N 1).trans hn)
    calc (m : ℝ) * ((n + 1) * exp (-(2 * ε ^ 2 * n))) ≤
          exp (ε ^ 2 * n) * ((n + 1) * exp (-(2 * ε ^ 2 * n))) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ < exp (ε ^ 2 * n) * (exp (ε ^ 2 * n) * exp (-(2 * ε ^ 2 * n))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 (exp_pos _)) (exp_pos _)
      _ = 1 := by
          rw [← exp_add, ← exp_add, exp_eq_one_iff]
          ring) M
  exact (isHyperplaneRealizable_of_signChanges_le fun i => Nat.le_floor (hσ i).le).of_comp_equiv σ

end Permutations

end TopComb
