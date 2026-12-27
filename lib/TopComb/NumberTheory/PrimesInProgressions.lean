module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat

@[expose] public section

/-!
# The number of primes in an arithmetic progression

For a natural number `n` let `primesModEq d a n` be the set of the primes `p ≤ n` with
`p ≡ a (mod d)`, where `a` and `d` are relatively prime.

* `TopComb.tendsto_card_primesModEq`, `TopComb.isEquivalent_card_primesModEq`: **the prime number
  theorem for arithmetic progressions**, `#(primesModEq d a n) = (1 + o(1)) n / (φ(d) ln n)`.
* `TopComb.eventually_le_card_primesModEq`: for `δ > 0` and all large `r` there are at least `r`
  primes `p ≤ r^(1 + δ)` with `p ≡ a (mod d)`.

The asymptotic formula is proved in TauCeti for prime ideals of `ℚ` counted by the norm.

## References

* W. Narkiewicz, *The Development of Prime Number Theory*, Springer, 2000.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 4.2.4.
-/

open Filter Asymptotics Topology

namespace TopComb

/-- The primes `p ≤ n` with `p ≡ a (mod d)`. -/
def primesModEq (d a n : ℕ) : Finset ℕ :=
  (Nat.primesLE n).filter fun p => p ≡ a [MOD d]

variable {d a : ℕ}

theorem mem_primesModEq {n p : ℕ} : p ∈ primesModEq d a n ↔ p.Prime ∧ p ≤ n ∧ p ≡ a [MOD d] := by
  rw [primesModEq, Finset.mem_filter, Nat.mem_primesLE, and_assoc, and_left_comm]

/-- **The prime number theorem for arithmetic progressions**, for real arguments. -/
theorem tendsto_card_primesModEq_floor (hd : d ≠ 0) (h : a.Coprime d) :
    Tendsto (fun x : ℝ => ((primesModEq d a ⌊x⌋₊).card : ℝ) / (x / Real.log x)) atTop
      (𝓝 (1 / (d.totient : ℝ))) := by
  have : NeZero d := ⟨hd⟩
  refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent d a
    ((ZMod.isUnit_iff_coprime a d).2 h)).congr fun x => ?_
  congr 1
  have h1 := TauCeti.primeSummatory_rat_eq_sum_primesLE
    (fun p : ℕ => if p ≡ a [MOD d] then (1 : ℝ) else 0) x
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    at h1
  rw [primesModEq, ← h1, TauCeti.primeCount_apply, TauCeti.primeSummatory_apply]
  classical
  exact Finset.sum_congr rfl fun v _ => Set.indicator_apply _ _ _

/-- **The prime number theorem for arithmetic progressions**: the number of primes `p ≤ n` with
`p ≡ a (mod d)`, divided by `n / ln n`, tends to `1 / φ(d)`. -/
theorem tendsto_card_primesModEq (hd : d ≠ 0) (h : a.Coprime d) :
    Tendsto (fun n : ℕ => ((primesModEq d a n).card : ℝ) / (n / Real.log n)) atTop
      (𝓝 (1 / (d.totient : ℝ))) :=
  ((tendsto_card_primesModEq_floor hd h).comp tendsto_natCast_atTop_atTop).congr fun n => by simp

private theorem tendsto_natCast_div_log :
    Tendsto (fun n : ℕ => (n : ℝ) / Real.log n) atTop atTop :=
  TauCeti.Real.tendsto_div_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **The prime number theorem for arithmetic progressions** as an asymptotic equivalence. -/
theorem isEquivalent_card_primesModEq (hd : d ≠ 0) (h : a.Coprime d) :
    (fun n : ℕ => ((primesModEq d a n).card : ℝ)) ~[atTop]
      fun n : ℕ => 1 / (d.totient : ℝ) * (n / Real.log n) := by
  have hφ : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)).ne'
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [tendsto_natCast_div_log.eventually_ne_atTop 0] with n hn
    exact mul_ne_zero (one_div_ne_zero hφ) hn
  · have h1 := (tendsto_card_primesModEq hd h).const_mul (d.totient : ℝ)
    rw [mul_one_div_cancel hφ] at h1
    refine h1.congr fun n => ?_
    simp only [Pi.div_apply]
    field_simp

/-- **Theorem 4.2.4 of J. Matoušek, *Lectures on Discrete Geometry***, the prime number theorem for
arithmetic progressions: if `a` and `d ≥ 1` are relatively prime, then the number of primes `p ≤ n`
of the form `a + k d`, `k = 0, 1, 2, …`, is `(1 + o(1)) n / (φ(d) ln n)`. -/
theorem isEquivalent_ncard_primes_add_mul (hd : d ≠ 0) (h : a.Coprime d) :
    (fun n : ℕ => ({p : ℕ | p.Prime ∧ p ≤ n ∧ ∃ k, p = a + k * d}.ncard : ℝ)) ~[atTop]
      fun n : ℕ => 1 / (d.totient : ℝ) * (n / Real.log n) := by
  have hφ : (0 : ℝ) < 1 / d.totient :=
    one_div_pos.2 (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)))
  have h1 (n : ℕ) : {p : ℕ | p.Prime ∧ p ≤ n ∧ ∃ k, p = a + k * d} =
      ((primesModEq d a n).filter (a ≤ ·) : Set ℕ) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_filter, mem_primesModEq]
    constructor
    · rintro ⟨h1, h2, k, rfl⟩
      exact ⟨⟨h1, h2, by simp [Nat.ModEq]⟩, Nat.le_add_right _ _⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h4).1 h3.symm
      exact ⟨h1, h2, k, by rw [mul_comm k d, ← hk]; omega⟩
  have h2 : (fun n : ℕ => (((primesModEq d a n).filter (¬ a ≤ ·)).card : ℝ)) =o[atTop]
      fun n : ℕ => 1 / (d.totient : ℝ) * (n / Real.log n) := by
    refine IsBigO.trans_isLittleO (g := fun _ => (1 : ℝ)) (IsBigO.of_bound a ?_)
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_natCast_div_log.const_mul_atTop hφ))))
    refine Eventually.of_forall fun n => ?_
    rw [norm_one, mul_one, Real.norm_natCast, Nat.cast_le]
    refine (Finset.card_le_card fun p hp => ?_).trans_eq (Finset.card_range a)
    exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hp).2)
  refine ((isEquivalent_card_primesModEq hd h).sub_isLittleO h2).congr_left
    (Eventually.of_forall fun n => ?_)
  simp only [Pi.sub_apply]
  rw [h1, Set.ncard_coe_finset, sub_eq_iff_eq_add]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (a ≤ ·)).symm

/-- **Primes of moderate size**: if `a` and `d ≥ 1` are relatively prime and `δ > 0`, then for all
large `r` there are at least `r` primes `p ≤ r^(1 + δ)` with `p ≡ a (mod d)`. -/
theorem eventually_le_card_primesModEq (hd : d ≠ 0) (h : a.Coprime d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, r ≤ (primesModEq d a ⌊(r : ℝ) ^ (1 + δ)⌋₊).card := by
  have hφ : (0 : ℝ) < 1 / d.totient :=
    one_div_pos.2 (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)))
  have h1 : Tendsto (fun r : ℕ => (r : ℝ) ^ (1 + δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_card_primesModEq_floor hd h).comp h1
  have h3 := h2.eventually (lt_mem_nhds (half_lt_self hφ))
  -- the logarithm is small
  have h4 : ∀ᶠ r : ℕ in atTop, Real.log r * (1 + δ) ≤ 1 / d.totient / 2 * (r : ℝ) ^ δ := by
    have h5 := ((isLittleO_log_rpow_atTop hδ).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (c := 1 / d.totient / 2 / (1 + δ)) (by positivity)
    filter_upwards [h5] with r hr
    simp only [Function.comp_apply, Real.norm_eq_abs] at hr
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ δ)] at hr
    calc Real.log r * (1 + δ) ≤ |Real.log r| * (1 + δ) := by gcongr; exact le_abs_self _
      _ ≤ 1 / d.totient / 2 / (1 + δ) * (r : ℝ) ^ δ * (1 + δ) := by gcongr
      _ = _ := by field_simp
  filter_upwards [h3, h4, eventually_ge_atTop 2] with r h5 h6 h7
  have hr : (1 : ℝ) < r := by exact_mod_cast h7
  have hlog : 0 < Real.log r := Real.log_pos hr
  simp only [Function.comp_apply] at h5
  rw [Real.log_rpow (by linarith), lt_div_iff₀ (by positivity)] at h5
  have h8 : (r : ℝ) ≤ 1 / d.totient / 2 * ((r : ℝ) ^ (1 + δ) / ((1 + δ) * Real.log r)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), Real.rpow_add (by linarith), Real.rpow_one]
    nlinarith
  exact_mod_cast (h8.trans h5.le)

end TopComb
