module

public import TopComb.TverbergNumbers.CountLabelings
public import TopComb.TverbergNumbers.RankBound

/-!
# The number of Tverberg partitions for a prime number of parts

Let `p` be a prime, `n = (d + 1) (p - 1)`, and let `f` be a continuous map from the simplex with
`n + 1` vertices to `ℝ^d`. The number of unordered partitions of the vertices into `p` parts such
that the images of the `p` faces have a common point is denoted by `t_p(f)`; it is the cardinality
of `HellCounting.tverbergPartitions p n f`.

* `div_pi_pow_div_factorial_le_ncard_tverbergPartitions`: `t_p(f) ≥ (p / π) ^ n / (p - 1)!`;
* `div_four_pow_div_factorial_le_ncard_tverbergPartitions`: `t_p(f) ≥ (p / 4) ^ n / (p - 1)!`;
* `factorial_pow_div_four_pow_le_ncard_tverbergPartitions`: `t_p(f) ≥ ((p - 1)!) ^ d / 4 ^ n`;
* `factorial_pow_mul_exp_le_ncard_tverbergPartitions`:
  `t_p(f) ≥ ((p - 1)!) ^ d exp (-(2 log 4) d p)`.

The number `((p - 1)!) ^ d` is the bound conjectured by Sierksma. The results are the case of a
prime of the bounds of A. Lopez, P. Soberón, *Asymptotically sharp bounds for the number of Tverberg
partitions*, arXiv:2612.22686.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset ManyTverberg Classical

variable {d p : ℕ}

/-- For an odd prime `p` there are at least `p (p / π) ^ n` Tverberg labelings of the `n + 1`
vertices, `n = (d + 1) (p - 1)`, by the residues modulo `p`. -/
theorem mul_div_pi_pow_le_card_isGood [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    (hn : n = (d + 1) * (p - 1)) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) :
    p * ((p : ℝ) / Real.pi) ^ n ≤
      ((univ.filter fun s : Fin (n + 1) → Cp p => IsGood f s).card : ℝ) := by
  have heven : Even n := by
    rw [hn]
    exact ((Fact.out : p.Prime).even_sub_one hp).mul_left _
  refine mul_le_card_isGood hp hn hf fun h η hη hh => ?_
  convert div_pi_pow_le_card_support hp heven hη hh

/-- **Many Tverberg partitions**, with the constant `π`: for a prime `p`, `n = (d + 1) (p - 1)` and
a continuous map from the `n`-simplex to `ℝ^d`, there are at least `(p / π) ^ n / (p - 1)!`
unordered Tverberg partitions of the vertices into `p` parts. For odd `p` this is the case `k = 1`
of Proposition 1 of arXiv:2612.22686, with `π` in place of `4`. -/
theorem div_pi_pow_div_factorial_le_ncard_tverbergPartitions (hp : p.Prime)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    ((p : ℝ) / Real.pi) ^ ((d + 1) * (p - 1)) / ((p - 1).factorial : ℝ) ≤
      (HellCounting.tverbergPartitions p ((d + 1) * (p - 1)) f).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · refine le_trans ?_
      (HellCounting.many_covering_tverberg_partitions hp one_pos (pow_one 2).symm rfl f hf)
    have h1 : ((2 : ℕ) : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      exact_mod_cast Real.two_le_pi
    have h2 : (((2 : ℕ) : ℝ) / Real.pi) ^ ((d + 1) * (2 - 1)) ≤ 1 :=
      pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) h1
    have h3 : ((2 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [h3, one_pow]
    simpa using h2
  · exact div_factorial_le_ncard (mul_div_pi_pow_le_card_isGood hp2 rfl hf)

/-- **Many Tverberg partitions.** For a prime `p`, `n = (d + 1) (p - 1)` and a continuous map from
the `n`-simplex to `ℝ^d`, there are at least `(p / 4) ^ n / (p - 1)!` unordered Tverberg partitions
of the vertices into `p` parts. For odd `p` this is the case `k = 1` of Proposition 1 of
arXiv:2612.22686. -/
theorem div_four_pow_div_factorial_le_ncard_tverbergPartitions (hp : p.Prime)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    ((p : ℝ) / 4) ^ ((d + 1) * (p - 1)) / ((p - 1).factorial : ℝ) ≤
      (HellCounting.tverbergPartitions p ((d + 1) * (p - 1)) f).ncard := by
  refine le_trans ?_ (div_pi_pow_div_factorial_le_ncard_tverbergPartitions hp f hf)
  have := Real.pi_le_four
  have := Real.pi_pos
  gcongr

/-- For a prime `p` and `n = (d + 1) (p - 1)`, a continuous map from the `n`-simplex to `ℝ^d` has at
least `((p - 1)!) ^ d / 4 ^ n` unordered Tverberg partitions of the vertices into `p` parts. This is
the case of a prime of Theorem 1 of arXiv:2612.22686, with an explicit constant. -/
theorem factorial_pow_div_four_pow_le_ncard_tverbergPartitions (hp : p.Prime)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    ((p - 1).factorial : ℝ) ^ d / 4 ^ ((d + 1) * (p - 1)) ≤
      (HellCounting.tverbergPartitions p ((d + 1) * (p - 1)) f).ncard :=
  (factorial_pow_div_le p d).trans (div_four_pow_div_factorial_le_ncard_tverbergPartitions hp f hf)

/-- For a prime `p`, `d ≥ 1` and `n = (d + 1) (p - 1)`, a continuous map from the `n`-simplex to
`ℝ^d` has at least `((p - 1)!) ^ d exp (-(2 log 4) d p)` unordered Tverberg partitions of the
vertices into `p` parts. This is the case of a prime of Theorem 1 of arXiv:2612.22686. -/
theorem factorial_pow_mul_exp_le_ncard_tverbergPartitions (hp : p.Prime) (hd : 1 ≤ d)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    ((p - 1).factorial : ℝ) ^ d * Real.exp (-(2 * Real.log 4) * (d * p)) ≤
      (HellCounting.tverbergPartitions p ((d + 1) * (p - 1)) f).ncard :=
  (factorial_pow_mul_exp_le p hd).trans
    (factorial_pow_div_four_pow_le_ncard_tverbergPartitions hp f hf)

end TopComb.TverbergNumbers
