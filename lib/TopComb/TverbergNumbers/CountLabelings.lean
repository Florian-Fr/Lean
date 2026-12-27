module

public import TopComb.Tverberg.HellCounting
public import TopComb.TverbergNumbers.DegreeTestMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# From labelings to Tverberg partitions

Let `p` be a prime, `n = (d + 1) (p - 1)` and let `f` be a continuous map from the simplex with the
vertices `0, …, n` to `ℝ^d`.

* `mul_card_rooted_le`: the number of Tverberg labelings of the vertices is at least `p` times the
  number of those with the label `0` at the vertex `0`;
* `mul_le_card_isGood`: a lower bound `B` for the number of nonzero values of all functions that
  have the same pairing with the label cycles as a nonzero multiple of `carryProduct` gives at least
  `p B` Tverberg labelings;
* `div_factorial_le_ncard`: `p B` Tverberg labelings give at least `B / (p - 1)!` unordered Tverberg
  partitions of all vertices;
* `factorial_pow_div_le`, `factorial_pow_mul_exp_le`: comparisons of the number
  `(p / 4) ^ n / (p - 1)!` with `((p - 1)!) ^ d`.

The count is the last step of the proof of the bound for an odd prime in Section 3 of A. Lopez, P.
Soberón, *Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686. For
a prime number of parts one choice of the labels suffices, so no average over the translations of
the single labels is needed.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset ManyTverberg Classical

variable {n d p : ℕ} [Fact p.Prime]

/-- The Tverberg labelings with the label `0` at the vertex `0` and their translates. -/
theorem mul_card_rooted_le (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) :
    p * (univ.filter fun c : Fin n → ZMod p =>
      IsGood f fun v : Fin (n + 1) => Multiplicative.ofAdd (rootedLabel c v)).card ≤
      (univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card := by
  have hp : p = (univ : Finset (Cp p)).card := by
    rw [card_univ, Fintype.card_multiplicative, ZMod.card]
  refine (congrArg (· * _) hp).trans_le ?_
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun q v => q.1 * Multiplicative.ofAdd (rootedLabel q.2 (v : ℕ))) ?_ ?_
  · rintro ⟨k, c⟩ hq
    have hc := (mem_filter.mp (mem_product.mp (mem_coe.mp hq)).2).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hc.mul k⟩)
  · rintro ⟨k, c⟩ - ⟨l, c'⟩ - h
    have hkl : k = l := by
      have h0 := congrFun h 0
      simpa [rootedLabel] using h0
    subst hkl
    refine Prod.ext rfl (funext fun i => ?_)
    have hi := mul_left_cancel (congrFun h i.succ)
    simpa [rootedLabel] using Multiplicative.ofAdd.injective hi

/-- A bound for the number of nonzero values of the functions with the pairing of a nonzero multiple
of `carryProduct` is a bound for the number of Tverberg labelings. -/
theorem mul_le_card_isGood (hp : p ≠ 2) (hn : n = (d + 1) * (p - 1))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) {B : ℝ}
    (hB : ∀ (h : (Fin n → ZMod p) → ZMod p) (η : ZMod p), η ≠ 0 →
      (∀ z, IsLabelCycle z → ∑ c, h c * z c = η * ∑ c, carryProduct c * z c) →
      B ≤ ((univ.filter fun c => h c ≠ 0).card : ℝ)) :
    p * B ≤ ((univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card : ℝ) := by
  obtain ⟨h, η, hη, hgood, hsum⟩ := exists_isGood_weights hp hn hf 0
  have h1 : (univ.filter fun c => h c ≠ 0).card ≤ (univ.filter fun c : Fin n → ZMod p =>
      IsGood f fun v : Fin (n + 1) => Multiplicative.ofAdd (rootedLabel c v)).card := by
    refine card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa using hgood c (mem_filter.mp hc).2
  calc (p : ℝ) * B ≤ p * ((univ.filter fun c => h c ≠ 0).card : ℝ) := by
        gcongr
        exact hB h η hη hsum
    _ ≤ _ := by exact_mod_cast (Nat.mul_le_mul_left p h1).trans (mul_card_rooted_le f)

/-- The number of unordered partitions of all vertices from the number of labelings. -/
theorem div_factorial_le_ncard {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} {B : ℝ}
    (h : p * B ≤ ((univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card : ℝ)) :
    B / ((p - 1).factorial : ℝ) ≤ (HellCounting.tverbergPartitions p n f).ncard := by
  have h2 : ((univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card : ℝ) ≤
      p * (p - 1).factorial * (HellCounting.tverbergPartitions p n f).ncard := by
    have hcard : Fintype.card (Cp p) = p := by rw [Fintype.card_multiplicative, ZMod.card]
    have h1 : (univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card ≤
        p.factorial * (HellCounting.tverbergPartitions p n f).ncard :=
      (Fintype.card_subtype _).symm.trans_le (HellCounting.card_good_le hcard f)
    rw [← Nat.mul_factorial_pred (NeZero.ne p)] at h1
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  refine le_of_mul_le_mul_left (h.trans (h2.trans_eq ?_)) hp0
  ring

omit [Fact p.Prime] in
theorem factorial_pred_le_pow (p : ℕ) : (p - 1).factorial ≤ p ^ (p - 1) :=
  (Nat.factorial_le_pow (p - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le p 1) _)

omit [Fact p.Prime] in
/-- The bound in terms of `((p - 1)!) ^ d`. -/
theorem factorial_pow_div_le (p d : ℕ) :
    ((p - 1).factorial : ℝ) ^ d / 4 ^ ((d + 1) * (p - 1)) ≤
      ((p : ℝ) / 4) ^ ((d + 1) * (p - 1)) / ((p - 1).factorial : ℝ) := by
  have hfac : (0 : ℝ) < (p - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h : ((p - 1).factorial : ℝ) ≤ (p : ℝ) ^ (p - 1) := by
    exact_mod_cast factorial_pred_le_pow p
  rw [div_pow, le_div_iff₀ hfac, div_mul_eq_mul_div, ← pow_succ, mul_comm (d + 1) (p - 1),
    pow_mul (p : ℝ)]
  gcongr

omit [Fact p.Prime] in
/-- The bound with an exponential factor. -/
theorem factorial_pow_mul_exp_le (p : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((p - 1).factorial : ℝ) ^ d * Real.exp (-(2 * Real.log 4) * (d * p)) ≤
      ((p - 1).factorial : ℝ) ^ d / 4 ^ ((d + 1) * (p - 1)) := by
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : (4 : ℝ) ^ ((d + 1) * (p - 1)) = Real.exp (((d + 1) * (p - 1) : ℕ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h4, ← Real.exp_neg, Real.exp_le_exp]
  have h1 : (d + 1) * (p - 1) ≤ 2 * (d * p) := by
    calc (d + 1) * (p - 1) ≤ (2 * d) * p := Nat.mul_le_mul (by omega) (Nat.sub_le p 1)
      _ = 2 * (d * p) := by ring
  have h2 : (((d + 1) * (p - 1) : ℕ) : ℝ) ≤ 2 * (d * p) := by exact_mod_cast h1
  have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

end TopComb.TverbergNumbers
