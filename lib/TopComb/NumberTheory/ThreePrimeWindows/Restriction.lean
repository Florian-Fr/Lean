module

public import TopComb.NumberTheory.ThreePrimeWindows.RestrictionSet

/-!
# The restriction estimate for a majorant with a finite Fourier expansion

`restrNorm_le_of_expansion`: if `|f| ≤ A β` on `[1, M]`, where `β ≥ 0` has a finite Fourier
expansion of level `Q` (`Q² ≤ M`) with coefficients `|c(q, a)| ≤ C₀ q^{1/100}/q` and `β ≤ M^{1/20}`
on `[1, M]`, then `(1/4M) Σ_{γ < 4M} |f̂(γ/4M)|^{5/2} ≤ (K A)^{5/2} M^{3/2}` with `K` depending only
on `C₀`. This is Green–Tao, Prop. 4.2 at the exponent `5/2`, on `ℤ/4Mℤ`.

The route differs from the duality argument of Green–Tao (and of the blueprint, §NT4 (d)–(e)): the
set version (`sum_normSq_mul_le_of_expansion`, `RestrictionSet.lean`) is applied to the unimodular
coefficients `conj f̂(γ)/|f̂(γ)|` on a large spectrum `{γ : |f̂(γ)| > t}`; with Cauchy–Schwarz
against `Σ_{j ≤ M} β(j) ≤ C₁ M` this bounds the large spectrum by `(C₁ A M/t)^{20/9}`, and a dyadic
layer-cake summation (`sum_rpow_le_of_card_le`) gives the `L^{5/2}` bound since `5/2 > 20/9`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 4.
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Section 4 (condition (3) of their transference principle).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows.Restriction

/-- Dyadic pointwise bound: `x^q ≤ (X/2^N)^q + Σ_{k<N} 1[X/2^{k+1} < x] (X/2^k)^q` for
`0 ≤ x ≤ X`. -/
theorem rpow_le_dyadic {x X q : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hq : 0 ≤ q) (N : ℕ) :
    x ^ q ≤ (X / 2 ^ N) ^ q +
      ∑ k ∈ range N, (if X / 2 ^ (k + 1) < x then (X / 2 ^ k) ^ q else 0) := by
  have hX : 0 ≤ X := hx.trans hxX
  have hsum0 : 0 ≤ ∑ k ∈ range N, (if X / 2 ^ (k + 1) < x then (X / 2 ^ k) ^ q else 0) :=
    sum_nonneg fun k _ => by split_ifs <;> positivity
  by_cases hN : x ≤ X / 2 ^ N
  · have := Real.rpow_le_rpow hx hN hq
    linarith
  · push Not at hN
    classical
    have hex : ∃ k, X / 2 ^ (k + 1) < x := by
      rcases N with _ | N
      · simp at hN; linarith
      · exact ⟨N, hN⟩
    set k := Nat.find hex with hk
    have hk1 : X / 2 ^ (k + 1) < x := Nat.find_spec hex
    have hkN : k < N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [h0] at hN; simp at hN; linarith
      · have := Nat.find_min' hex (show X / 2 ^ ((N - 1) + 1) < x by
          rwa [show N - 1 + 1 = N by omega])
        omega
    have hk2 : x ≤ X / 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]; simpa using hxX
      · have := Nat.find_min hex (show k - 1 < k by omega)
        push Not at this
        rwa [show k - 1 + 1 = k by omega] at this
    have hterm : x ^ q ≤ (if X / 2 ^ (k + 1) < x then (X / 2 ^ k) ^ q else 0) := by
      simp only [hk1, ↓reduceIte]; exact Real.rpow_le_rpow hx hk2 hq
    have hle := single_le_sum (f := fun k => if X / 2 ^ (k + 1) < x then (X / 2 ^ k) ^ q else 0)
      (fun k _ => by split_ifs <;> positivity) (mem_range.2 hkN)
    have : 0 ≤ (X / 2 ^ N) ^ q := by positivity
    linarith


/-- `Σ_{k<N} ρ^k ≤ 1/(1-ρ)` for `0 ≤ ρ < 1`. -/
theorem sum_range_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) :
    ∑ k ∈ range N, ρ ^ k ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq h1.ne, le_div_iff₀ (by linarith)]
  have : (ρ ^ N - 1) / (ρ - 1) * (1 - ρ) = 1 - ρ ^ N := by
    field_simp [show ρ - 1 ≠ 0 by linarith]; ring
  rw [this]; linarith [pow_nonneg h0 N]

/-- `(2^n)^y = (2^y)^n`. -/
theorem two_pow_rpow (n : ℕ) (y : ℝ) : ((2 : ℝ) ^ n) ^ y = ((2 : ℝ) ^ y) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- Layer-cake bound: if at most `(X/t)^{20/9}` of the values exceed `t` for every `t > 0`, and all
values lie in `[0, X]`, then the sum of their `5/2`-th powers is at most `60 X^{5/2}`. -/
theorem sum_rpow_le_of_card_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {X : ℝ} (hX : 0 < X)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hxX : ∀ i ∈ s, x i ≤ X)
    (hcount : ∀ t : ℝ, 0 < t → ((s.filter fun i => t < x i).card : ℝ) ≤ (X / t) ^ (20 / 9 : ℝ)) :
    ∑ i ∈ s, x i ^ (5 / 2 : ℝ) ≤ 60 * X ^ (5 / 2 : ℝ) := by
  classical
  set N := s.card
  set a : ℝ := (2 : ℝ) ^ (20 / 9 : ℝ) with ha
  set b : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  set ρ := a / b with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ18 : ρ ^ 18 = 1 / 32 := by
    rw [hρ, div_pow, ha, hb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hρ1 : ρ ≤ 17 / 20 := by
    by_contra h
    push Not at h
    have : (17 / 20 : ℝ) ^ 18 < ρ ^ 18 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hρ18] at this; norm_num at this
  have ha8 : a ≤ 8 := by
    rw [ha, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  -- pointwise dyadic decomposition
  have hpt : ∀ i ∈ s, x i ^ (5 / 2 : ℝ) ≤ (X / 2 ^ N) ^ (5 / 2 : ℝ) +
      ∑ k ∈ range N, (if X / 2 ^ (k + 1) < x i then (X / 2 ^ k) ^ (5 / 2 : ℝ) else 0) :=
    fun i hi => rpow_le_dyadic (hx0 i hi) (hxX i hi) (by norm_num) N
  have hXq : 0 < X ^ (5 / 2 : ℝ) := by positivity
  -- the tail
  have htail : (N : ℝ) * (X / 2 ^ N) ^ (5 / 2 : ℝ) ≤ X ^ (5 / 2 : ℝ) := by
    rw [Real.div_rpow hX.le (by positivity), two_pow_rpow, ← hb, mul_div_assoc', div_le_iff₀
      (by positivity)]
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ≤ b := by
      rw [hb]
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ N ≤ b ^ N := pow_le_pow_left₀ (by norm_num) h2 N
    nlinarith
  -- the dyadic levels
  have hlev : ∀ k : ℕ, ((s.filter fun i => X / 2 ^ (k + 1) < x i).card : ℝ) *
      (X / 2 ^ k) ^ (5 / 2 : ℝ) ≤ X ^ (5 / 2 : ℝ) * (a * ρ ^ k) := by
    intro k
    have hc := hcount (X / 2 ^ (k + 1)) (by positivity)
    rw [show X / (X / 2 ^ (k + 1)) = 2 ^ (k + 1) by field_simp, two_pow_rpow, ← ha] at hc
    rw [Real.div_rpow hX.le (by positivity), two_pow_rpow, ← hb]
    calc _ ≤ a ^ (k + 1) * (X ^ (5 / 2 : ℝ) / b ^ k) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = X ^ (5 / 2 : ℝ) * (a * ρ ^ k) := by rw [hρ, div_pow]; field_simp; ring
  calc ∑ i ∈ s, x i ^ (5 / 2 : ℝ)
      ≤ ∑ i ∈ s, ((X / 2 ^ N) ^ (5 / 2 : ℝ) +
        ∑ k ∈ range N, (if X / 2 ^ (k + 1) < x i then (X / 2 ^ k) ^ (5 / 2 : ℝ) else 0)) :=
        sum_le_sum hpt
    _ = N * (X / 2 ^ N) ^ (5 / 2 : ℝ) + ∑ k ∈ range N,
        ((s.filter fun i => X / 2 ^ (k + 1) < x i).card : ℝ) * (X / 2 ^ k) ^ (5 / 2 : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ X ^ (5 / 2 : ℝ) + ∑ k ∈ range N, X ^ (5 / 2 : ℝ) * (a * ρ ^ k) :=
        add_le_add htail (sum_le_sum fun k _ => hlev k)
    _ = X ^ (5 / 2 : ℝ) * (1 + a * ∑ k ∈ range N, ρ ^ k) := by
        rw [mul_add, mul_one, mul_sum, mul_sum]
    _ ≤ X ^ (5 / 2 : ℝ) * (1 + 8 * (1 / (1 - 17 / 20))) := by
        refine mul_le_mul_of_nonneg_left ?_ hXq.le
        have hg := sum_range_pow_le hρ0 (by linarith) N
        have : 1 / (1 - ρ) ≤ 1 / (1 - 17 / 20) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        have hg0 : 0 ≤ ∑ k ∈ range N, ρ ^ k := sum_nonneg fun k _ => pow_nonneg hρ0 k
        nlinarith
    _ ≤ 60 * X ^ (5 / 2 : ℝ) := by nlinarith


open scoped ComplexConjugate in
/-- The restriction estimate for functions dominated by a majorant with a finite Fourier
expansion (abstract form of Green–Tao, Prop. 4.2, at the exponent `5/2`). -/
theorem restrNorm_le_of_expansion {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (M Q : ℕ) (β : ℕ → ℝ) (cf : ℕ → ℕ → ℂ), 1 ≤ M → Q ^ 2 ≤ M →
      (∀ j, 0 ≤ β j) →
      (∀ j : ℕ, (β j : ℂ) = ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        cf q a * ePhase (-((a : ℝ) * j / q))) →
      (∀ q a, ‖cf q a‖ ≤ C₀ * (q : ℝ) ^ (1 / 100 : ℝ) / q) →
      (∀ j ∈ Icc 1 M, β j ≤ (M : ℝ) ^ (1 / 20 : ℝ)) →
      ∀ (A : ℝ) (f : ℕ → ℝ), 0 ≤ A → (∀ j ∈ Icc 1 M, |f j| ≤ A * β j) →
        restrNorm f M (5 / 2) ≤ (K * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hset⟩ := sum_normSq_mul_le_of_expansion hC₀
  refine ⟨4 * C₁ + 1, by linarith, ?_⟩
  intro M Q β cf hM hQM hβ0 hβexp hcf hβM A f hA hf
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hset' := fun S c hS hc => hset M Q β cf hM hQM hβ0 hβexp hcf hβM S c hS hc
  -- the mean of the majorant
  have hmean : ∑ j ∈ Icc 1 M, β j ≤ C₁ * M := by
    have := hset' {0} (fun _ => 1) (by simp; omega) (by simp)
    simpa using this
  set fh : ℕ → ℂ := fun γ => expSum f M ((γ : ℝ) / (4 * M)) with hfh
  set X : ℝ := C₁ * A * M with hXdef
  have hfhX : ∀ γ, ‖fh γ‖ ≤ X := by
    intro γ
    simp only [hfh, expSum]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Icc 1 M, A * β j := sum_le_sum fun j hj => by
          rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hf j hj
      _ = A * ∑ j ∈ Icc 1 M, β j := by rw [mul_sum]
      _ ≤ A * (C₁ * M) := mul_le_mul_of_nonneg_left hmean hA
      _ = X := by rw [hXdef]; ring
  rcases hA.lt_or_eq with hApos | hA0
  swap
  · -- `A = 0`: `f` vanishes on `[1, M]`
    have hf0 : ∀ γ, fh γ = 0 := by
      intro γ
      have := hfhX γ
      rw [hXdef, ← hA0] at this; simp at this; exact this
    simp only [restrNorm, ← hA0]
    have : ∀ γ ∈ range (4 * M), ‖expSum f M ((γ : ℝ) / (4 * M))‖ ^ (5 / 2 : ℝ) = 0 := by
      intro γ _
      have := hf0 γ; simp only [hfh] at this
      rw [this, norm_zero, Real.zero_rpow (by norm_num)]
    rw [sum_congr rfl this]; simp
  have hX0 : 0 < X := by positivity
  -- large spectrum
  have hcount : ∀ t : ℝ, 0 < t →
      (((range (4 * M)).filter fun γ => t < ‖fh γ‖).card : ℝ) ≤ (X / t) ^ (20 / 9 : ℝ) := by
    intro t ht
    set S := (range (4 * M)).filter fun γ => t < ‖fh γ‖ with hSdef
    set c : ℕ → ℂ := fun γ => conj (fh γ) / (‖fh γ‖ : ℂ) with hc
    have hc1 : ∀ γ ∈ S, ‖c γ‖ ≤ 1 := by
      intro γ hγ
      have : 0 < ‖fh γ‖ := ht.trans (mem_filter.1 hγ).2
      simp only [hc, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos this, div_self this.ne', le_refl]
    set T : ℕ → ℂ := fun j => ∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M))) with hT
    have hid : ∑ γ ∈ S, (‖fh γ‖ : ℂ) = ∑ j ∈ Icc 1 M, (f j : ℂ) * T j := by
      have h1 : ∀ γ ∈ S, (‖fh γ‖ : ℂ) = c γ * fh γ := by
        intro γ hγ
        have : 0 < ‖fh γ‖ := ht.trans (mem_filter.1 hγ).2
        simp only [hc]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', eq_div_iff (by exact_mod_cast
          this.ne')]
        ring
      rw [sum_congr rfl h1]
      simp only [hfh, expSum, hT, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun γ _ => ?_
      rw [mul_div_assoc]; ring
    have hS : S ⊆ range (4 * M) := filter_subset _ _
    have hT2 := hset' S c hS hc1
    have hcs : (∑ j ∈ Icc 1 M, β j * ‖T j‖) ^ 2 ≤
        (∑ j ∈ Icc 1 M, β j) * ∑ j ∈ Icc 1 M, ‖T j‖ ^ 2 * β j :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hβ0 j)
        (fun j _ => mul_nonneg (by positivity) (hβ0 j)) (fun j _ => le_of_eq (by ring))
    have hmain : t * S.card ≤ A * ∑ j ∈ Icc 1 M, β j * ‖T j‖ := by
      calc t * S.card = ∑ γ ∈ S, t := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ γ ∈ S, ‖fh γ‖ := sum_le_sum fun γ hγ => (mem_filter.1 hγ).2.le
        _ = ‖∑ γ ∈ S, (‖fh γ‖ : ℂ)‖ := by
            rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
        _ = ‖∑ j ∈ Icc 1 M, (f j : ℂ) * T j‖ := by rw [hid]
        _ ≤ ∑ j ∈ Icc 1 M, A * β j * ‖T j‖ := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hf j hj) (norm_nonneg _)
        _ = A * ∑ j ∈ Icc 1 M, β j * ‖T j‖ := by rw [mul_sum]; simp only [mul_assoc]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero]; positivity
    have hSr : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have hsq : (t * S.card) ^ 2 ≤ X ^ 2 * (S.card : ℝ) ^ (11 / 10 : ℝ) := by
      have h0 : 0 ≤ t * S.card := by positivity
      calc (t * S.card) ^ 2 ≤ (A * ∑ j ∈ Icc 1 M, β j * ‖T j‖) ^ 2 :=
            pow_le_pow_left₀ h0 hmain 2
        _ = A ^ 2 * (∑ j ∈ Icc 1 M, β j * ‖T j‖) ^ 2 := by ring
        _ ≤ A ^ 2 * ((C₁ * M) * (C₁ * M * (S.card : ℝ) ^ (11 / 10 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
            exact mul_le_mul hmean hT2 (sum_nonneg fun j _ => mul_nonneg (by positivity)
              (hβ0 j)) (by positivity)
        _ = X ^ 2 * (S.card : ℝ) ^ (11 / 10 : ℝ) := by rw [hXdef]; ring
    have h910 : (S.card : ℝ) ^ (9 / 10 : ℝ) ≤ (X / t) ^ (2 : ℝ) := by
      have e : (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ (9 / 10 : ℝ) * (S.card : ℝ) ^ (11 / 10 : ℝ) := by
        rw [← Real.rpow_add hSr, ← Real.rpow_natCast]; norm_num
      rw [Real.rpow_two, div_pow, le_div_iff₀ (by positivity)]
      have : 0 < (S.card : ℝ) ^ (11 / 10 : ℝ) := by positivity
      nlinarith
    calc (S.card : ℝ) = ((S.card : ℝ) ^ (9 / 10 : ℝ)) ^ (10 / 9 : ℝ) := by
          rw [← Real.rpow_mul hSr.le]; norm_num
      _ ≤ ((X / t) ^ (2 : ℝ)) ^ (10 / 9 : ℝ) := Real.rpow_le_rpow (by positivity) h910 (by norm_num)
      _ = (X / t) ^ (20 / 9 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  -- layer cake
  have hlc := sum_rpow_le_of_card_le (range (4 * M)) (fun γ => ‖fh γ‖) hX0
    (fun γ _ => norm_nonneg _) (fun γ _ => hfhX γ) hcount
  simp only [restrNorm]
  rw [div_le_iff₀ (by positivity)]
  have h32 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hM52 : (M : ℝ) ^ (5 / 2 : ℝ) = (M : ℝ) ^ (3 / 2 : ℝ) * M := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hMr, Real.rpow_one]
  have hK : (4 * C₁ * A) ^ (5 / 2 : ℝ) ≤ ((4 * C₁ + 1) * A) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  calc ∑ γ ∈ range (4 * M), ‖expSum f M ((γ : ℝ) / (4 * M))‖ ^ (5 / 2 : ℝ)
      ≤ 60 * X ^ (5 / 2 : ℝ) := hlc
    _ = 60 * ((C₁ * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (5 / 2 : ℝ)) := by
        rw [hXdef]; congr 1; exact Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 128 * ((C₁ * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (5 / 2 : ℝ)) := by
        have : 0 ≤ (C₁ * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (5 / 2 : ℝ) := by positivity
        linarith
    _ = (4 * C₁ * A) ^ (5 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) * (4 * M) := by
        have h4 : (4 * C₁ * A) ^ (5 / 2 : ℝ) = 32 * (C₁ * A) ^ (5 / 2 : ℝ) := by
          rw [show 4 * C₁ * A = 4 * (C₁ * A) by ring, Real.mul_rpow (by norm_num) (by positivity),
            h32]
        rw [h4, hM52]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
        (by positivity)

end TopComb.NumberTheory.ThreePrimeWindows.Restriction
