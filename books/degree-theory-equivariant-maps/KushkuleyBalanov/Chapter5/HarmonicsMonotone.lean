module

public import KushkuleyBalanov.Chapter5.SphericalHarmonics

/-!
# Chapter 5, §5.2.4. Property 3) of the function `γ(n, l)`

For fixed `n = 2m + 1`, `m ≥ 1`, the number `γ(n, l)` of Theorem 5.3 does not decrease in `l`
(`gamma_monotone`), and the same holds for the rounded value `⌈γ(n, l)⌉` in the bound of the
theorem (`ceil_gamma_monotone`).

The proof compares three numbers. Put `p(l) = dim P(2m, l)`. For even `l` the closed formula gives
`dim H(n, l) - d(n, l) = p(l - 1)`. For odd `l` one has `p(l - 1) ≤ d(n, l) ≤ p(l)`, so that
`dim H(n, l) - d(n, l)` lies between `p(l - 1)` and `p(l)` as well.

The number `d(n, l)` is the largest dimension of a fixed space, as in the definition on p. 98. Its
closed formula for odd `l` is the one in `d_of_odd`; see the remarks at the beginning of
`KushkuleyBalanov.Chapter5.SphericalHarmonics`.
-/

@[expose] public section

noncomputable section

open Module TopComb Finset
open TopComb.Harmonic (maxFixedDim)

namespace KushkuleyBalanov.SphericalHarmonics

/-- `dim P(n + 2, l) = ∑ s ≤ l, (l - s + 1) dim P(n, s)`. -/
theorem multichoose_add_two (n l : ℕ) : Nat.multichoose (n + 2) l =
    ∑ s ∈ range (l + 1), (l - s + 1) * Nat.multichoose n s := by
  have h1 (l : ℕ) : Nat.multichoose (n + 1) l = ∑ s ∈ range (l + 1), Nat.multichoose n s := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ← ih, Nat.multichoose_succ_succ, add_comm]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.multichoose_succ_succ, ih, h1, sum_range_succ, sum_range_succ _ (l + 1), add_right_comm,
      ← sum_add_distrib, Nat.sub_self, zero_add, one_mul]
    refine congrArg (· + _) (sum_congr rfl fun s hs => ?_)
    rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hs)), Nat.succ_eq_add_one]
    ring

/-- For odd `l` the number `d(n, l)` lies between `dim P(2m, l - 1)` and `dim P(2m, l)`. -/
theorem d_bounds_of_odd {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : Odd l) :
    Nat.multichoose (2 * m) (l - 1) ≤ d (2 * m + 1) l ∧
      d (2 * m + 1) l ≤ Nat.multichoose (2 * m) l := by
  have h : d (2 * m + 1) l =
      ∑ s ∈ range (l + 1), (2 * ((l - s) / 2) + 1) * Nat.multichoose (2 * (m - 1)) s := by
    rw [d_eq hm, maxFixedDim, ite_eq_right (Nat.not_even_iff_odd.2 hl),
      ← Harmonic.halfTurnCount_of_odd ⟨0, hm⟩ hl, Harmonic.halfTurnCount_eq_sum]
    exact sum_congr rfl fun s _ => mul_comm _ _
  have h2 : 2 * m = 2 * (m - 1) + 2 := by omega
  obtain ⟨r, rfl⟩ := hl
  constructor
  · rw [h, h2, multichoose_add_two, Nat.add_sub_cancel, sum_range_succ _ (2 * r + 1)]
    refine (sum_le_sum fun s hs => Nat.mul_le_mul_right _ ?_).trans (Nat.le_add_right _ _)
    have := mem_range.1 hs
    omega
  · rw [h, h2, multichoose_add_two]
    exact sum_le_sum fun s _ => Nat.mul_le_mul_right _ (by omega)

/-- For fixed `n = 2m + 1` the difference `dim H(n, l) - d(n, l)` does not decrease in `l`. -/
theorem finrank_H_add_d_le {m : ℕ} (hm : 0 < m) (l : ℕ) :
    finrank ℝ (H (2 * m + 1) l) + d (2 * m + 1) (l + 1) ≤
      finrank ℝ (H (2 * m + 1) (l + 1)) + d (2 * m + 1) l := by
  have hev {k : ℕ} (hk : Even k) : d (2 * m + 1) k = Nat.multichoose (2 * m) k :=
    (d_eq hm k).trans (ite_eq_left hk)
  have hH {k : ℕ} (hk : 0 < k) : finrank ℝ (H (2 * m + 1) k) =
      Nat.multichoose (2 * m) k + Nat.multichoose (2 * m) (k - 1) := by
    rw [finrank_H_eq_card, Harmonic.card_exponents m hk]
  have hmono (k : ℕ) : Nat.multichoose (2 * m) k ≤ Nat.multichoose (2 * m) (k + 1) := by
    rw [show 2 * m = 2 * m - 1 + 1 by omega, Nat.multichoose_succ_succ]
    exact Nat.le_add_left _ _
  rw [hH (Nat.add_one_pos l), Nat.add_sub_cancel]
  rcases Nat.even_or_odd l with he | ho
  · have h1 := (d_bounds_of_odd hm he.add_one).2
    rw [hev he]
    rcases l.eq_zero_or_pos with rfl | hl
    · rw [finrank_H_eq_card, Harmonic.card_exponents_zero, Nat.multichoose_zero_right]
      omega
    · have h2 := hmono (l - 1)
      rw [Nat.sub_add_cancel hl] at h2
      rw [hH hl]
      omega
  · have h1 := (d_bounds_of_odd hm ho).1
    rw [hev ho.add_one, hH ho.pos]
    omega

/-- **Property 3) of `γ(n, l)`, p. 101**: for fixed `n = 2m + 1`, `m ≥ 1`, the number `γ(n, l)` of
Theorem 5.3 does not decrease in `l`. -/
theorem gamma_monotone {m : ℕ} (hm : 0 < m) : Monotone (gamma m) := by
  refine monotone_nat_of_le_succ fun l => ?_
  have h : (finrank ℝ (H (2 * m + 1) l) : ℚ) + d (2 * m + 1) (l + 1) ≤
      finrank ℝ (H (2 * m + 1) (l + 1)) + d (2 * m + 1) l := by
    exact_mod_cast finrank_H_add_d_le hm l
  rw [gamma, gamma]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- **Property 3) for the rounded values**: for fixed `n = 2m + 1`, `m ≥ 1`, the lower bound
`⌈γ(n, l)⌉` of Theorem 5.3 does not decrease in `l`. -/
theorem ceil_gamma_monotone {m : ℕ} (hm : 0 < m) : Monotone fun l => ⌈gamma m l⌉₊ :=
  fun _ _ h => Nat.ceil_mono (gamma_monotone hm h)

end KushkuleyBalanov.SphericalHarmonics
