module

public import TopComb.TverbergCounts.AveragedRates
public import TopComb.TverbergCounts.MatchingAverages

/-!
# The averaged bound and its exponential rate

The lower bound of Theorem 1.9 of arXiv:2610.32086 as a function of the parameters, and its
comparison with the bound of Theorem 1.4 and with the rates of Corollaries 1.6 and 1.10.

* `TopComb.TverbergCounts.averagedBound`: the lower bound of Theorem 1.9;
* `TopComb.TverbergCounts.blockBound_le_averagedBound`: it is at least the bound of Theorem 1.4;
* `TopComb.TverbergCounts.mul_blockRate_pow_le_averagedBound`: it is at least `(q / r!) β ^ (d +
  1)`;
* `TopComb.TverbergCounts.mul_averagedRateTerm_pow_le_averagedBound`: its growth in `d`;
* `TopComb.TverbergCounts.max_rate_le_liminf`: the exponential rate of the bounds;
* `TopComb.TverbergCounts.isBoundedUnder_minTverbergCount`: the numbers `Tv_r(d) ^ (1 / d)` are
  bounded.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb.TverbergCounts

variable {r d p α k s : ℕ}

/-- The lower bound of Theorem 1.9 of arXiv:2610.32086, where `N = (d + 1) (r - 1)`:
`(q k! s! / r!) binom(N + 1, s (d + 1))` divided by the coefficient of `u ^ (N + 1 - s (d + 1))` in
`(1 + u) ^ (N + 1 - 2 ⌊(N + 1) / 2⌋) (1 + 2 u + ((α + 1) / q) u ^ 2) ^ ⌊(N + 1) / 2⌋`. -/
def averagedBound (r d p α k s : ℕ) : ℝ :=
  (p : ℝ) ^ α * k.factorial * s.factorial / r.factorial *
    ((d + 1) * (r - 1) + 1).choose (s * (d + 1)) *
    ((pairPolynomial ((d + 1) * (r - 1) + 1) (((d + 1) * (r - 1) + 1) / 2)
      ((α + 1) / (p : ℝ) ^ α)).coeff ((d + 1) * (r - 1) + 1 - s * (d + 1)))⁻¹

namespace IsDecomposition

variable (h : IsDecomposition r p α k s)
include h

theorem mul_le : s * (d + 1) ≤ (d + 1) * (r - 1) := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by have := h.add_two_le; omega)

theorem pow_pos : (0 : ℝ) < (p : ℝ) ^ α := by
  have : (0 : ℝ) < p := by exact_mod_cast h.prime.pos
  positivity

theorem div_pos : (0 : ℝ) < (α + 1) / (p : ℝ) ^ α := _root_.div_pos (by positivity) h.pow_pos

theorem div_le_one : (α + 1) / (p : ℝ) ^ α ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h.exponent_add_one_le) h.pow_pos.le

theorem one_le_div : 1 ≤ (p : ℝ) ^ α / (α + 1) := by
  rw [_root_.one_le_div (by positivity)]
  exact_mod_cast h.exponent_add_one_le

theorem coeff_pos : 0 < (pairPolynomial ((d + 1) * (r - 1) + 1) (((d + 1) * (r - 1) + 1) / 2)
    ((α + 1) / (p : ℝ) ^ α)).coeff ((d + 1) * (r - 1) + 1 - s * (d + 1)) :=
  coeff_pairPolynomial_pos h.div_pos (Nat.mul_div_le _ _) (Nat.sub_le _ _)

end IsDecomposition

/-- **The bound of Theorem 1.9 is at least the bound of Theorem 1.4** of arXiv:2610.32086. The
exponent `⌈(r - 1 - 2 s) (d + 1) / 2⌉` can be negative. -/
theorem blockBound_le_averagedBound (h : IsDecomposition r p α k s) :
    (p : ℝ) ^ α / r.factorial *
        ((p : ℝ) ^ α / (α + 1)) ^ ⌈((r : ℝ) - 1 - 2 * s) * (d + 1) / 2⌉ ≤
      averagedBound r d p α k s := by
  set N := (d + 1) * (r - 1) with hN
  set m := (N + 1) / 2 with hm
  set t : ℝ := (α + 1) / (p : ℝ) ^ α with ht
  have hs : s * (d + 1) ≤ N := h.mul_le
  have hc := coeff_pairPolynomial_le (n := N) (m := m) h.div_pos.le h.div_le_one
    (Nat.mul_div_le _ _) (N + 1 - s * (d + 1))
  rw [← ht, Nat.choose_symm (by omega)] at hc
  set j := m + (N + 1 - s * (d + 1)) - (N + 1) with hj
  have hch : (0 : ℝ) < (N + 1).choose (s * (d + 1)) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos : 0 < (pairPolynomial (N + 1) m t).coeff (N + 1 - s * (d + 1)) := h.coeff_pos
  have ht0 : 0 < t := h.div_pos
  have hceil : ⌈((r : ℝ) - 1 - 2 * s) * (d + 1) / 2⌉ ≤ (j : ℤ) := by
    rw [Int.ceil_le, div_le_iff₀ two_pos]
    have h1 : N ≤ j * 2 + 2 * (s * (d + 1)) := by omega
    have h2 : (N : ℝ) ≤ j * 2 + 2 * (s * (d + 1)) := by exact_mod_cast h1
    have h3 : (N : ℝ) = (d + 1) * ((r : ℝ) - 1) := by
      rw [hN, Nat.cast_mul, Nat.cast_sub (by have := h.add_two_le; omega)]
      push_cast
      ring
    rw [h3] at h2
    push_cast
    linarith
  have hpow : ((p : ℝ) ^ α / (α + 1)) ^ ⌈((r : ℝ) - 1 - 2 * s) * (d + 1) / 2⌉ ≤ (t ^ j)⁻¹ := by
    refine (zpow_le_zpow_right₀ h.one_le_div hceil).trans_eq ?_
    rw [zpow_natCast, ht, ← inv_pow, inv_div]
  have hfac : (1 : ℝ) ≤ k.factorial * s.factorial := by
    exact_mod_cast Nat.mul_pos k.factorial_pos s.factorial_pos
  have hq := h.pow_pos
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  change _ ≤ (p : ℝ) ^ α * k.factorial * s.factorial / r.factorial *
    (N + 1).choose (s * (d + 1)) * ((pairPolynomial (N + 1) m t).coeff (N + 1 - s * (d + 1)))⁻¹
  calc _ ≤ (p : ℝ) ^ α / r.factorial * (t ^ j)⁻¹ := by gcongr
    _ ≤ (p : ℝ) ^ α / r.factorial * (t ^ j)⁻¹ * (k.factorial * s.factorial) :=
        le_mul_of_one_le_right (by positivity) hfac
    _ = (p : ℝ) ^ α * k.factorial * s.factorial / r.factorial * (N + 1).choose (s * (d + 1)) *
          ((N + 1).choose (s * (d + 1)) * t ^ j)⁻¹ := by
        field_simp
    _ ≤ _ := by gcongr

/-- The bound of Theorem 1.9 is at least `(q / r!) β ^ (d + 1)` with the number
`β = (q / (α + 1)) ^ ((r - 1 - 2 s) / 2)` that belongs to the decomposition. -/
theorem mul_blockRate_pow_le_averagedBound (h : IsDecomposition r p α k s) :
    (p : ℝ) ^ α / r.factorial *
        (((p : ℝ) ^ α / (α + 1)) ^ (((r : ℝ) - 1 - 2 * s) / 2)) ^ (d + 1) ≤
      averagedBound r d p α k s := by
  refine le_trans ?_ (blockBound_le_averagedBound h)
  have hq := h.pow_pos
  gcongr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le h.one_le_div (le_trans (le_of_eq ?_) (Int.le_ceil _))
  push_cast
  ring

/-- **The growth of the bound of Theorem 1.9**: for `s ≥ 1` and `u > 0` it is at least `C E ^ (d +
1) / d`, where `E` is the expression in the definition of `β'_r` and `C > 0` does not depend on `d`.
-/
theorem mul_averagedRateTerm_pow_le_averagedBound (h : IsDecomposition r p α k s) (hs : 1 ≤ s)
    {u : ℝ} (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      C * averagedRateTerm r s ((α + 1) / (p : ℝ) ^ α) u ^ (d + 1) / d ≤
        averagedBound r d p α k s := by
  have hsr := h.add_two_le
  set t : ℝ := (α + 1) / (p : ℝ) ^ α with ht
  have ht0 : 0 < t := h.div_pos
  set P : ℝ := 1 + 2 * u + t * u ^ 2 with hP
  have hP1 : 1 ≤ P := by
    have : 0 ≤ 2 * u + t * u ^ 2 := by positivity
    linarith
  have hP0 : 0 < P := by positivity
  have hq := h.pow_pos
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set A : ℝ := (p : ℝ) ^ α * k.factorial * s.factorial / r.factorial with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A * (1 / (2 * r)) * (u / ((1 + u) * P ^ (1 / 2 : ℝ))), by positivity, fun d hd => ?_⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 < b ∧ r - 1 = s + b := ⟨r - 1 - s, by omega, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set N := (d + 1) * (r - 1) with hN
  set m := (N + 1) / 2 with hm
  have hNe : N + 1 - s * (d + 1) = b * (d + 1) + 1 := by
    rw [hN, hb, mul_add, mul_comm (d + 1) s, mul_comm (d + 1) b]
    omega
  set c := (pairPolynomial (N + 1) m t).coeff (N + 1 - s * (d + 1)) with hc
  have hc0 : 0 < c := h.coeff_pos
  -- the coefficient
  set Q : ℝ := P ^ (((r : ℝ) - 1) / 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have hcoeff : c * u ^ (b * (d + 1) + 1) ≤ (1 + u) * P ^ (1 / 2 : ℝ) * Q ^ (d + 1) := by
    have h1 := coeff_pairPolynomial_mul_pow_le (n := N) (m := m) ht0.le hu.le
      (Nat.mul_div_le _ _) (N + 1 - s * (d + 1))
    rw [← hc] at h1
    rw [← hNe]
    refine h1.trans ?_
    have h2 : (1 + u) ^ (N + 1 - 2 * m) ≤ 1 + u :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_one _)
    have h3 : P ^ m ≤ P ^ (1 / 2 : ℝ) * Q ^ (d + 1) := by
      rw [hQ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le,
        ← Real.rpow_add hP0]
      refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
      have h4 : (m : ℝ) * 2 ≤ N + 1 := by exact_mod_cast Nat.div_mul_le_self (N + 1) 2
      have h5 : (N : ℝ) = (d + 1) * ((r : ℝ) - 1) := by
        rw [hN, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h5] at h4
      push_cast
      linarith
    calc _ ≤ (1 + u) * (P ^ (1 / 2 : ℝ) * Q ^ (d + 1)) := by gcongr
      _ = _ := by ring
  -- the binomial coefficient
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  set S : ℝ := (s : ℝ) ^ s * (b : ℝ) ^ b with hS
  have hS0 : 0 < S := by positivity
  set R : ℝ := ((r - 1 : ℕ) : ℝ) ^ (r - 1) with hR
  have hchoose : R ^ (d + 1) ≤ 2 * r * d * (N + 1).choose (s * (d + 1)) * S ^ (d + 1) := by
    have h1 := pow_le_mul_choose hs hb0 (d + 1)
    rw [← hb, mul_comm (r - 1) (d + 1), ← hN] at h1
    have h2 : (R ^ (d + 1) : ℝ) ≤ (N + 1) * N.choose (s * (d + 1)) * S ^ (d + 1) := by
      rw [hR, hS]
      exact_mod_cast h1
    have h3 : (N.choose (s * (d + 1)) : ℝ) ≤ (N + 1).choose (s * (d + 1)) := by
      exact_mod_cast Nat.choose_le_succ _ _
    have h4 : (N : ℝ) + 1 ≤ 2 * r * d := by
      have h5 : N + 1 ≤ 2 * r * d := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hN, Nat.add_sub_cancel]
        nlinarith
      exact_mod_cast h5
    exact h2.trans (by gcongr)
  have hterm : averagedRateTerm r s t u = R * u ^ b / (S * Q) := by
    rw [averagedRateTerm, show r - 1 - s = b by omega]
  change _ ≤ A * (N + 1).choose (s * (d + 1)) * c⁻¹
  rw [hterm, div_pow, mul_pow, mul_pow]
  have hX : 0 < u ^ b := by positivity
  calc A * (1 / (2 * r)) * (u / ((1 + u) * P ^ (1 / 2 : ℝ))) *
        (R ^ (d + 1) * (u ^ b) ^ (d + 1) / (S ^ (d + 1) * Q ^ (d + 1))) / d
      = A * (R ^ (d + 1) / (2 * r * d * S ^ (d + 1))) *
          (u ^ (b * (d + 1) + 1) / ((1 + u) * P ^ (1 / 2 : ℝ) * Q ^ (d + 1))) := by
        rw [pow_succ u, pow_mul]
        field_simp
    _ ≤ A * (N + 1).choose (s * (d + 1)) * c⁻¹ := by
        have e1 : R ^ (d + 1) / (2 * r * d * S ^ (d + 1)) ≤ (N + 1).choose (s * (d + 1)) := by
          rw [div_le_iff₀ (by positivity)]
          refine hchoose.trans_eq (by ring)
        have e2 : u ^ (b * (d + 1) + 1) / ((1 + u) * P ^ (1 / 2 : ℝ) * Q ^ (d + 1)) ≤ c⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
          exact hcoeff
        gcongr

/-- **The rate of sequences that satisfy the bounds of Theorem 1.9**: if `x_d` is at least the bound
for every decomposition `r = k q + s` and every `d ≥ 1`, and the `d`-th roots of `x_d` are bounded,
then `max {β_r, β'_r} ≤ liminf x_d ^ (1 / d)`. -/
theorem max_rate_le_liminf {x : ℕ → ℝ} (hr : 3 ≤ r)
    (hx : ∀ p α k s, IsDecomposition r p α k s → ∀ d, 1 ≤ d → averagedBound r d p α k s ≤ x d)
    (hb : IsBoundedUnder (· ≤ ·) atTop fun d : ℕ => x d ^ (1 / (d : ℝ))) :
    max (blockRate r) (averagedRate r) ≤ liminf (fun d : ℕ => x d ^ (1 / (d : ℝ))) atTop := by
  refine max_le ?_ ?_
  · obtain ⟨p, α, k, s, h, hβ⟩ := (isGreatest_blockRate (by omega : 2 ≤ r)).1
    have hq := h.pow_pos
    rw [hβ]
    refine le_liminf_rpow_one_div (C := (p : ℝ) ^ α / r.factorial) (by positivity) (by positivity)
      (fun d hd => ?_) hb
    refine le_trans (div_le_self (by positivity) (by exact_mod_cast hd)) ?_
    exact (mul_blockRate_pow_le_averagedBound h).trans (hx p α k s h d hd)
  · obtain ⟨p, α, k, s, h, hs, u, hu, hβ⟩ := (isGreatest_averagedRate hr).1
    obtain ⟨C, hC, hd⟩ := mul_averagedRateTerm_pow_le_averagedBound h hs hu
    rw [hβ]
    refine le_liminf_rpow_one_div hC ?_ (fun d h1 => (hd d h1).trans (hx p α k s h d h1)) hb
    exact averagedRateTerm_pos h.div_pos hs h.add_two_le hu

/-! ### An upper bound for the numbers of partitions -/

/-- The number of sets of `r` faces of `Δ_n` is an upper bound for the number of Tverberg
partitions. -/
theorem tverbergCount_le {n : ℕ} (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) :
    tverbergCount r f ≤ (2 ^ (n + 1)) ^ r := by
  have h1 : ManyTverberg.tverbergSets r n f ⊆
      (powersetCard r (univ : Finset (Finset (Fin (n + 1)))) : Set _) := fun T hT =>
    mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, hT.1⟩)
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_finset, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

/-- The numbers `Tv_r(d) ^ (1 / d)` are bounded for fixed `r`. -/
theorem isBoundedUnder_minTverbergCount (r : ℕ) : IsBoundedUnder (· ≤ ·) atTop
    fun d : ℕ => (minTverbergCount r d : ℝ) ^ (1 / (d : ℝ)) := by
  refine isBoundedUnder_of_eventually_le (a := (2 : ℝ) ^ ((2 * r + 1) * r)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h1 : minTverbergCount r d ≤ (2 ^ ((2 * r + 1) * r)) ^ d := by
    refine (ciInf_le (OrderBot.bddBelow _) (0 : _ →ᵃ[ℝ] _)).trans ((tverbergCount_le _).trans ?_)
    rw [← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have h2 : (d + 1) * (r - 1) + 1 ≤ (2 * r + 1) * d := by
      have : (d + 1) * (r - 1) ≤ (2 * d) * r := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    calc _ ≤ (2 * r + 1) * d * r := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have h2 : (minTverbergCount r d : ℝ) ≤ ((2 : ℝ) ^ ((2 * r + 1) * r)) ^ d := by exact_mod_cast h1
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans_eq ?_
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]

end TopComb.TverbergCounts
