module

public import TopComb.NumberTheory.ThreePrimeWindows.Restriction
public import TopComb.NumberTheory.ThreePrimeWindows.Sieve
public import TopComb.NumberTheory.ThreePrimeWindows.SieveBounds
public import TopComb.NumberTheory.ThreePrimeWindows.SieveFourier

/-!
# The restriction estimate for the Selberg sieve majorant (wiring)

Specialisation of `Restriction.restrNorm_le_of_expansion` to the enveloping sieve
`β = sieveWeight W B R₀` at level `R₀ = ⌊M^{1/20}⌋`:

* `three_pow_mul_sieveH_le_rpow`: `3^{ω(q)} h_W(q) ≤ C₀ q^{1/100}/q`, uniformly in `W`;
* `sieveWeight_le_rpow`: `β_{R₀}(j) ≤ M^{1/20}` on `[1, M]` for `W ≤ M`, `B ≤ M²`, `M ≥ M₀`
  (divisor bound and `G_W(R) ≪ log(RW)`);
* `sieveG_div_sieveG_le`: `G_W(⌊M^ρ⌋)/G_W(R₀) ≤ A₀` uniformly in `W ≤ M`;
* `restrNorm_le_of_le_sieveWeight_of_fourier` and `restrNorm_primeWeight_le_of_fourier`: the two
  NT4 interface statements for any weight family with a Fourier expansion of the form of
  `sieveWeight_fourier` (Green–Tao, Prop. 7.1, with the Ramaré–Ruzsa bound);
* `restrNorm_le_of_le_sieveWeight` and `restrNorm_primeWeight_le`: the interface statements, from
  `sieveWeight_fourier` (`SieveFourier.lean`). The constant `K` does not depend on `W`, `B` (nor,
  in the first statement, on `A` and `f`).

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 4 and Appendix A.
* O. Ramaré, I. Z. Ruzsa, *Additive properties of dense subsets of sifted sequences*.
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- `3^{ω(q)} h_W(q) ≤ C₀ q^{1/100}/q` for all `W, q`. -/
theorem three_pow_mul_sieveH_le_rpow : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ W q : ℕ,
    (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q ≤
      C₀ * (q : ℝ) ^ (1 / 100 : ℝ) / q := by
  obtain ⟨C, hC, h6⟩ := pow_cardDistinctFactors_le_rpow 6 (ε := 1 / 100) (by norm_num)
  refine ⟨C, hC.le, fun W q => ?_⟩
  by_cases h : sieveH W q = 0
  · rw [h, mul_zero]; positivity
  obtain ⟨hsq, hcop⟩ := squarefree_coprime_of_sieveH_ne_zero h
  have hq0 : q ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hq0)
  rw [sieveH_of_squarefree hsq hcop]
  -- `q/φ(q) ≤ 2^{ω(q)}`
  have hdiv : (q : ℝ) / q.totient ≤ 2 ^ ArithmeticFunction.cardDistinctFactors q := by
    rw [div_totient_eq_prod hq0, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [div_le_iff₀ (by linarith)]; linarith
  have h6' := h6 q (Nat.pos_of_ne_zero hq0)
  rw [mul_one_div, div_le_div_iff₀ hφ hq]
  calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * q
      = (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * ((q : ℝ) / q.totient) * q.totient := by
        field_simp
    _ ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q *
        2 ^ ArithmeticFunction.cardDistinctFactors q * q.totient := by gcongr
    _ = ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * q.totient := by
        rw [← mul_pow]; norm_num
    _ ≤ C * (q : ℝ) ^ (1 / 100 : ℝ) * q.totient := by gcongr

/-- `⌊M^{1/20}⌋` is at least `1` for `M ≥ 1`. -/
theorem one_le_floor_rpow {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy : 0 ≤ y) : 1 ≤ ⌊(M : ℝ) ^ y⌋₊ := by
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast hM) hy

/-- `(⌊M^{1/20}⌋²)² ≤ M`. -/
theorem floor_rpow_sq_sq_le (M : ℕ) : (⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ ^ 2) ^ 2 ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) ^ (1 / 20 : ℝ) :=
    Nat.floor_le (by positivity)
  have h2 : (((⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ ^ 2) ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
    push_cast
    calc ((⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℝ) ^ 2) ^ 2 ≤ (((M : ℝ) ^ (1 / 20 : ℝ)) ^ 2) ^ 2 := by
          gcongr
      _ = (M : ℝ) ^ (1 / 5 : ℝ) := by
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMr (by norm_num)
      _ = M := Real.rpow_one _
  exact_mod_cast h2

/-- The pointwise bound `β_{R₀}(j) ≤ M^{1/20}` on `[1, M]`, `R₀ = ⌊M^{1/20}⌋`, for `W ≤ M` and
`B ≤ M²` (BLUEPRINT §NT4 (b)). -/
theorem sieveWeight_le_rpow : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W B : ℕ, 1 ≤ W → W ≤ M →
    B ≤ M ^ 2 → ∀ j ∈ Icc 1 M,
      sieveWeight W B ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ j ≤ (M : ℝ) ^ (1 / 20 : ℝ) := by
  obtain ⟨CG, hCG, hG⟩ := sieveG_le_log
  obtain ⟨Cd, hCd, hτ⟩ := card_divisors_le_rpow (ε := 1 / 400) (by norm_num)
  set C' : ℝ := 201 * CG * Cd ^ 2 with hC'
  refine ⟨max 2 (⌈C'⌉₊ ^ 40), fun M hM W B hW hWM hBM j hj => ?_⟩
  have hM2 : 2 ≤ M := le_of_max_le_left hM
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hM0 : (0 : ℝ) < M := by linarith
  set R₀ := ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ with hR₀
  have hR₀1 : 1 ≤ R₀ := one_le_floor_rpow (by omega) (by norm_num)
  have hR₀M : (R₀ : ℝ) ≤ M := by
    calc (R₀ : ℝ) ≤ (M : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = M := Real.rpow_one _
  have hj1 := (mem_Icc.1 hj).1
  have hjM := (mem_Icc.1 hj).2
  -- the factor `G_W(R₀)`
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hWφ : (1 : ℝ) ≤ W / W.totient := by
    rw [le_div_iff₀ hφW, one_mul]; exact_mod_cast Nat.totient_le W
  have hM100 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hGle : sieveG W R₀ ≤ 201 * CG * (M : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 := hG W R₀ hW hR₀1
    have h2 : sieveG W R₀ ≤ (W : ℝ) / W.totient * sieveG W R₀ :=
      le_mul_of_one_le_left (sieveG_nonneg W R₀) hWφ
    have h3 : Real.log ((R₀ : ℝ) * W) ≤ 200 * (M : ℝ) ^ (1 / 100 : ℝ) := by
      have hW' : (W : ℝ) ≤ M := by exact_mod_cast hWM
      have hpos : (0 : ℝ) < (R₀ : ℝ) * W := by
        have : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀1
        have : (1 : ℝ) ≤ W := by exact_mod_cast hW
        positivity
      calc Real.log ((R₀ : ℝ) * W) ≤ Real.log ((M : ℝ) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * Real.log M := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * ((M : ℝ) ^ (1 / 100 : ℝ) / (1 / 100)) := by
            gcongr; exact Real.log_le_rpow_div (by positivity) (by norm_num)
        _ = 200 * (M : ℝ) ^ (1 / 100 : ℝ) := by ring
    calc sieveG W R₀ ≤ CG * (1 + Real.log ((R₀ : ℝ) * W)) := h2.trans h1
      _ ≤ CG * (1 + 200 * (M : ℝ) ^ (1 / 100 : ℝ)) := by gcongr
      _ ≤ 201 * CG * (M : ℝ) ^ (1 / 100 : ℝ) := by nlinarith
  -- the divisor count
  set n := W * j + B with hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ W * j := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hnM : (n : ℝ) ≤ (M : ℝ) ^ 3 := by
    have h1 : n ≤ M * M + M ^ 2 := by
      have := Nat.mul_le_mul hWM hjM; omega
    have h2 : M * M + M ^ 2 ≤ M ^ 3 := by nlinarith
    exact_mod_cast h1.trans h2
  have hτ' : ((n.divisors.card : ℝ)) ^ 2 ≤ Cd ^ 2 * (M : ℝ) ^ (3 / 200 : ℝ) := by
    have h1 := hτ n hn1
    have h2 : (n : ℝ) ^ (1 / 400 : ℝ) ≤ ((M : ℝ) ^ 3) ^ (1 / 400 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hnM (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    have h3 : (n.divisors.card : ℝ) ≤ Cd * (M : ℝ) ^ (3 / 400 : ℝ) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq ?_) hCd.le); norm_num
    calc (n.divisors.card : ℝ) ^ 2 ≤ (Cd * (M : ℝ) ^ (3 / 400 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = Cd ^ 2 * (M : ℝ) ^ (3 / 200 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (3 / 400 : ℝ)),
            ← Real.rpow_mul (by positivity)]; norm_num
  -- `C' ≤ M^{1/40}`
  have hC'M : C' ≤ (M : ℝ) ^ (1 / 40 : ℝ) := by
    have h1 : ((⌈C'⌉₊ ^ 40 : ℕ) : ℝ) ≤ M := by exact_mod_cast le_of_max_le_right hM
    have h2 : C' ≤ (⌈C'⌉₊ : ℝ) := Nat.le_ceil _
    calc C' ≤ (⌈C'⌉₊ : ℝ) := h2
      _ = (((⌈C'⌉₊ : ℝ)) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (M : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1)
          (by norm_num)
  calc sieveWeight W B R₀ j ≤ sieveG W R₀ * (n.divisors.card : ℝ) ^ 2 :=
        sieveWeight_le W B R₀ j hR₀1
    _ ≤ (201 * CG * (M : ℝ) ^ (1 / 100 : ℝ)) * (Cd ^ 2 * (M : ℝ) ^ (3 / 200 : ℝ)) :=
        mul_le_mul hGle hτ' (by positivity) (by positivity)
    _ = C' * (M : ℝ) ^ (1 / 40 : ℝ) := by
        rw [hC', show (1 / 40 : ℝ) = 1 / 100 + 3 / 200 by norm_num, Real.rpow_add hM0]; ring
    _ ≤ (M : ℝ) ^ (1 / 40 : ℝ) * (M : ℝ) ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right hC'M (by positivity)
    _ = (M : ℝ) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hM0]; norm_num

/-- `G_W(⌊M^ρ⌋) ≤ A₀ G_W(⌊M^{1/20}⌋)` uniformly in `1 ≤ W ≤ M` (BLUEPRINT §NT4 (f)). -/
theorem sieveG_le_mul_sieveG {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W : ℕ, 1 ≤ W → W ≤ M →
      sieveG W ⌊(M : ℝ) ^ ρ⌋₊ ≤ A₀ * sieveG W ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ := by
  obtain ⟨CG, hCG, hG⟩ := sieveG_le_log
  refine ⟨120 * CG, by positivity, 2 ^ 40, fun M hM W hW hWM => ?_⟩
  have hMr : ((2 : ℕ) ^ 40 : ℝ) ≤ M := by exact_mod_cast hM
  push_cast at hMr
  have hM1 : (1 : ℝ) ≤ M := le_trans (by norm_num) hMr
  have hM0 : (0 : ℝ) < M := by linarith
  set R := ⌊(M : ℝ) ^ ρ⌋₊ with hR
  set R₀ := ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ with hR₀
  have hR1 : 1 ≤ R := one_le_floor_rpow (by exact_mod_cast hM1) hρ₀.le
  have hR₀1 : 1 ≤ R₀ := one_le_floor_rpow (by exact_mod_cast hM1) (by norm_num)
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  -- `log M ≥ 40 log 2 ≥ 1`
  have hlogM : 40 * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢
    linarith
  -- lower bound for `G_W(R₀)`
  have hR₀ge : (M : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ R₀ := by
    have h1 := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 20 : ℝ))
    have h2 : (4 : ℝ) ≤ (M : ℝ) ^ (1 / 20 : ℝ) := by
      calc (4 : ℝ) = ((2 : ℝ) ^ 40) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hMr (by norm_num)
    linarith
  have hlogR₀ : Real.log M / 40 ≤ Real.log R₀ := by
    have h1 : Real.log ((M : ℝ) ^ (1 / 20 : ℝ) / 2) ≤ Real.log R₀ :=
      Real.log_le_log (by positivity) hR₀ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hM0] at h1
    linarith
  have hlow : (W.totient : ℝ) / W * (Real.log M / 40) ≤ sieveG W R₀ :=
    le_trans (mul_le_mul_of_nonneg_left hlogR₀ (by positivity)) (sieveG_ge_log W R₀ hW hR₀1)
  -- upper bound for `G_W(R)`
  have hRM : (R : ℝ) ≤ M := by
    calc (R : ℝ) ≤ (M : ℝ) ^ ρ := Nat.floor_le (by positivity)
      _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hρ.le
      _ = M := Real.rpow_one _
  have hup : (W : ℝ) / W.totient * sieveG W R ≤ CG * (3 * Real.log M) := by
    refine (hG W R hW hR1).trans (mul_le_mul_of_nonneg_left ?_ hCG.le)
    have hW' : (W : ℝ) ≤ M := by exact_mod_cast hWM
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have : Real.log ((R : ℝ) * W) ≤ 2 * Real.log M := by
      rw [show 2 * Real.log M = Real.log ((M : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith)
    linarith
  have hupG : sieveG W R ≤ (W.totient : ℝ) / W * (CG * (3 * Real.log M)) := by
    have e : sieveG W R = (W.totient : ℝ) / W * ((W : ℝ) / W.totient * sieveG W R) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hup (by positivity)
  calc sieveG W R ≤ (W.totient : ℝ) / W * (CG * (3 * Real.log M)) := hupG
    _ = 120 * CG * ((W.totient : ℝ) / W * (Real.log M / 40)) := by ring
    _ ≤ 120 * CG * sieveG W R₀ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The NT4 interface statement `restrNorm_le_of_le_sieveWeight` (Green–Tao, Prop. 4.2, at the
exponent `5/2`, for the majorant `β_{R₀}`, `R₀ = ⌊M^{1/20}⌋`), with `K` independent of `W, B`, under
the Fourier expansion of the sieve weight in the form of NT2's interface `sieveWeight_fourier`. -/
theorem restrNorm_le_of_le_sieveWeight_of_fourier
    (hF : ∀ W B R : ℕ, 1 ≤ W → B.Coprime W → 1 ≤ R →
      ∃ c : ℕ → ℕ → ℂ, c 1 0 = 1 ∧
        (∀ q a, ‖c q a‖ ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q) ∧
        ∀ j : ℕ, 0 < W * j + B →
          (sieveWeight W B R j : ℂ) = ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (·.Coprime q),
            c q a * ePhase (-((a : ℝ) * j / q))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W B : ℕ, 1 ≤ W → W ≤ M → 1 ≤ B →
      B ≤ M ^ 2 → B.Coprime W → ∀ (A : ℝ) (f : ℕ → ℝ), 0 ≤ A →
      (∀ j ∈ Icc 1 M, |f j| ≤ A * sieveWeight W B ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ j) →
      restrNorm f M (5 / 2) ≤ (K * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hcoef⟩ := three_pow_mul_sieveH_le_rpow
  obtain ⟨K, hK, hR⟩ := Restriction.restrNorm_le_of_expansion hC₀
  obtain ⟨M₁, hM₁⟩ := sieveWeight_le_rpow
  refine ⟨K, hK, max M₁ 1, fun M hM W B hW hWM hB hBM hBW A f hA hf => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_right hM
  set R₀ := ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ with hR₀
  have hR₀1 : 1 ≤ R₀ := one_le_floor_rpow hM1 (by norm_num)
  obtain ⟨c, -, hcb, hexp⟩ := hF W B R₀ hW hBW hR₀1
  exact hR M (R₀ ^ 2) (sieveWeight W B R₀) c hM1 (floor_rpow_sq_sq_le M)
    (sieveWeight_nonneg W B R₀) (fun j => hexp j (by positivity))
    (fun q a => (hcb q a).trans (hcoef W q)) (hM₁ M (le_of_max_le_left hM) W B hW hWM hBM)
    A f hA hf

/-- The NT4 interface statement `restrNorm_primeWeight_le`: for `f = G_W(⌊M^ρ⌋) 1_{Wj+B prime}`,
`(1/4M) Σ_γ |f̂(γ/4M)|^{5/2} ≤ K^{5/2} M^{3/2}` with `K` independent of `W, B`, under the Fourier
expansion of the sieve weight in the form of NT2's interface `sieveWeight_fourier`. -/
theorem restrNorm_primeWeight_le_of_fourier
    (hF : ∀ W B R : ℕ, 1 ≤ W → B.Coprime W → 1 ≤ R →
      ∃ c : ℕ → ℕ → ℂ, c 1 0 = 1 ∧
        (∀ q a, ‖c q a‖ ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q) ∧
        ∀ j : ℕ, 0 < W * j + B →
          (sieveWeight W B R j : ℂ) = ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (·.Coprime q),
            c q a * ePhase (-((a : ℝ) * j / q)))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W B : ℕ, 1 ≤ W → W ≤ M → M ≤ B →
      B ≤ M ^ 2 → B.Coprime W →
      restrNorm (primeWeight W B ⌊(M : ℝ) ^ ρ⌋₊) M (5 / 2) ≤
        K ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨K₁, hK₁, M₁, hM₁⟩ := restrNorm_le_of_le_sieveWeight_of_fourier hF
  obtain ⟨A₀, hA₀, M₂, hM₂⟩ := sieveG_le_mul_sieveG hρ₀ hρ
  refine ⟨K₁ * (A₀ + 1), by nlinarith, max (max M₁ M₂) 2,
    fun M hM W B hW hWM hMB hBM hBW => ?_⟩
  have hM2 : 2 ≤ M := le_of_max_le_right hM
  have hMr : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  set R := ⌊(M : ℝ) ^ ρ⌋₊ with hR
  set R₀ := ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ with hR₀
  have hR1 : 1 ≤ R := one_le_floor_rpow (by omega) hρ₀.le
  have hR₀1 : 1 ≤ R₀ := one_le_floor_rpow (by omega) (by norm_num)
  have hG₀ : 0 < sieveG W R₀ := sieveG_pos W R₀ hR₀1
  set A := sieveG W R / sieveG W R₀ with hA
  have hA0 : 0 ≤ A := div_nonneg (sieveG_nonneg W R) hG₀.le
  have hAA₀ : A ≤ A₀ + 1 := by
    have := hM₂ M (le_trans (le_max_right _ _) (le_of_max_le_left hM)) W hW hWM
    rw [hA, div_le_iff₀ hG₀]; nlinarith [sieveG_nonneg W R₀]
  have hR₀B : R₀ < B := by
    have : (R₀ : ℝ) < M := lt_of_le_of_lt (Nat.floor_le (by positivity))
      (Real.rpow_lt_self_of_one_lt hMr (by norm_num))
    have : R₀ < M := by exact_mod_cast this
    omega
  have hf : ∀ j ∈ Icc 1 M, |primeWeight W B R j| ≤ A * sieveWeight W B R₀ j := by
    intro j _
    unfold primeWeight
    split_ifs with hp
    · rw [abs_of_nonneg (sieveG_nonneg W R), sieveWeight_of_prime hR₀1 hp (by
        have : B ≤ W * j + B := Nat.le_add_left _ _; omega), hA, div_mul_cancel₀ _ hG₀.ne']
    · rw [abs_zero]; exact mul_nonneg hA0 (sieveWeight_nonneg _ _ _ _)
  have h := hM₁ M (le_trans (le_max_left _ _) (le_of_max_le_left hM)) W B hW hWM (by omega) hBM
    hBW A _ hA0 hf
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)

/-- **Restriction estimate for the Selberg sieve majorant** (Green–Tao, Prop. 4.2, at the exponent
`5/2`, on `ℤ/4Mℤ`): if `|f| ≤ A β_{R₀}` on `[1, M]`, `R₀ = ⌊M^{1/20}⌋`, then
`(1/4M) Σ_{γ < 4M} |f̂(γ/4M)|^{5/2} ≤ (K A)^{5/2} M^{3/2}` with `K` independent of `W, B`. -/
theorem restrNorm_le_of_le_sieveWeight :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W B : ℕ, 1 ≤ W → W ≤ M → 1 ≤ B →
      B ≤ M ^ 2 → B.Coprime W → ∀ (A : ℝ) (f : ℕ → ℝ), 0 ≤ A →
      (∀ j ∈ Icc 1 M, |f j| ≤ A * sieveWeight W B ⌊(M : ℝ) ^ (1 / 20 : ℝ)⌋₊ j) →
      restrNorm f M (5 / 2) ≤ (K * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) :=
  restrNorm_le_of_le_sieveWeight_of_fourier fun W B R hW hB hR =>
    sieveWeight_fourier W B R hW hB hR

/-- **Restriction estimate for the primes in `W j + B`** (MMS condition (3)): for
`f = G_W(⌊M^ρ⌋) 1_{W j + B prime}` with `M ≤ B ≤ M²`, `W ≤ M`,
`(1/4M) Σ_{γ < 4M} |f̂(γ/4M)|^{5/2} ≤ K^{5/2} M^{3/2}` with `K` independent of `W, B`. -/
theorem restrNorm_primeWeight_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ W B : ℕ, 1 ≤ W → W ≤ M → M ≤ B →
      B ≤ M ^ 2 → B.Coprime W →
      restrNorm (primeWeight W B ⌊(M : ℝ) ^ ρ⌋₊) M (5 / 2) ≤
        K ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) :=
  restrNorm_primeWeight_le_of_fourier (fun W B R hW hB hR => sieveWeight_fourier W B R hW hB hR)
    hρ₀ hρ

end TopComb.NumberTheory.ThreePrimeWindows
