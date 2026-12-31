module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import TopComb.NumberTheory.ThreePrimeWindows.SieveBounds

/-!
# Primes in arithmetic progressions in short windows; averages of the prime weight

* `card_primes_modEq_window_ge`: for `c` coprime to `q`, `λx ≤ y ≤ Λx` and large `x`, the
  interval `(x, x + y]` contains at least `(1 - κ) y / (φ(q) log x)` primes `p ≡ c (mod q)`.
  This follows from the prime number theorem in arithmetic progressions of Mathlib
  (`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`) at `x` and `x + y`.
* `primeWeight_APAvgLower` (Step 4 of the W-trick, as in Matomäki–Maynard–Shao,
  arXiv:1610.02017, Section 4, and Green–Tao, arXiv:math/0405581): for `B` coprime to `W`
  with `B ≍ W M`, the weight `primeWeight W B ⌊M^ρ⌋₊` has average at least `ρ - κ` on every
  arithmetic progression in `[1, M]` with at least `η M` terms, provided every prime `p ≤ w`
  divides `W` and `2/η ≤ w`. The lower bound `G_W(R) ≥ (φ(W)/W) log R` is `sieveG_ge_log`.
-/

@[expose] public section

open Finset Filter

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The primes `≡ c (mod q)` in `(a, b]` are those up to `b` minus those up to `a`. -/
theorem card_primes_modEq_Ioc_add {q c a b : ℕ} (hab : a ≤ b) :
    ((Ioc 0 a).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card +
        ((Ioc a b).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card =
      ((Ioc 0 b).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)),
    ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]

/-- Eventual form of `card_primes_modEq_window_ge`. -/
theorem eventually_card_primes_modEq_window_ge {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, lam * x ≤ y → y ≤ Lam * x →
      (1 - κ) * y / ((q.totient : ℝ) * Real.log x) ≤
        (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  set φ : ℝ := (q.totient : ℝ) with hφdef
  have hφ : 0 < φ := by
    simp only [φ]; exact_mod_cast Nat.totient_pos.2 (by omega)
  set ε : ℝ := min (1 / 2) (κ * lam / (2 * lam + 3)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεκ : ε * (2 * lam + 3) ≤ κ * lam := by
    have := min_le_right (1 / 2 : ℝ) (κ * lam / (2 * lam + 3))
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  set π : ℝ → ℝ := fun x =>
    (((Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card : ℝ) with hπ
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc
  have hlo : ∀ᶠ x : ℝ in atTop, (1 - ε) / φ < π x * Real.log x / x :=
    (tendsto_order.1 h).1 _ (by
      show (1 - ε) / φ < φ⁻¹
      rw [div_lt_iff₀ hφ, inv_mul_cancel₀ hφ.ne']; linarith)
  have hhi : ∀ᶠ x : ℝ in atTop, π x * Real.log x / x < (1 + ε) / φ :=
    (tendsto_order.1 h).2 _ (by
      show φ⁻¹ < (1 + ε) / φ
      rw [lt_div_iff₀ hφ, inv_mul_cancel₀ hφ.ne']; linarith)
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log (1 + Lam) ≤ ε * Real.log x := by
    have := (Real.tendsto_log_atTop.const_mul_atTop hε).eventually_ge_atTop (Real.log (1 + Lam))
    exact this
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hlo
  filter_upwards [eventually_ge_atTop X₁, hhi, hlog, eventually_gt_atTop (1 : ℝ)]
    with x hxX hhix hlogx hx1
  intro y hy1 hy2
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hxy := hX₁ (x + y) (by linarith)
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hL' : Real.log (x + y) ≤ (1 + ε) * Real.log x := by
    have : Real.log (x + y) ≤ Real.log ((1 + Lam) * x) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith
  have hfl : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit := card_primes_modEq_Ioc_add (q := q) (c := c) hfl
  set A := π (x + y)
  set P := π x
  set C : ℝ := (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card : ℝ)
  have hAPC : A = P + C := by
    simp only [A, P, C, π]; exact_mod_cast hsplit.symm
  have h1 : (1 - ε) * (x + y) < φ * (A * Real.log (x + y)) := by
    rw [div_lt_div_iff₀ hφ (by linarith)] at hxy; linarith
  have h3 : φ * (P * Real.log x) < (1 + ε) * x := by
    rw [div_lt_div_iff₀ (by linarith) hφ] at hhix; linarith
  have hA0 : 0 ≤ A := by simp only [A, π]; positivity
  have h2 : (1 - ε) * (x + y) < (1 + ε) * (φ * A * Real.log x) := by
    have : φ * (A * Real.log (x + y)) ≤ φ * (A * ((1 + ε) * Real.log x)) := by
      gcongr
    nlinarith
  have h4 : (1 - 2 * ε) * (x + y) ≤ φ * A * Real.log x := by
    have key : (1 + ε) * ((1 - 2 * ε) * (x + y)) ≤ (1 - ε) * (x + y) := by
      have : 0 ≤ 2 * ε ^ 2 * (x + y) := by positivity
      nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left (key.trans_lt h2) (by linarith))
  have hxlam : lam * (3 * ε * x) ≤ 3 * ε * y := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hC : (1 - 2 * ε) * y - 3 * ε * x ≤ C * (φ * Real.log x) := by
    have : C * (φ * Real.log x) = φ * A * Real.log x - φ * (P * Real.log x) := by
      rw [hAPC]; ring
    rw [this]; nlinarith
  have hy3 : ε * (2 * lam + 3) * y ≤ κ * lam * y := mul_le_mul_of_nonneg_right hεκ hy.le
  have : (1 - κ) * y * lam ≤ (C * (φ * Real.log x)) * lam := by
    have := mul_le_mul_of_nonneg_left hC hlam.le
    nlinarith
  exact le_of_mul_le_mul_right this hlam

/-- **Primes in short intervals of an arithmetic progression** (from the prime number theorem in
arithmetic progressions): for `c` coprime to `q` and `λx ≤ y ≤ Λx`, the interval `(x, x + y]`
contains at least `(1 - κ) y / (φ(q) log x)` primes `≡ c (mod q)` once `x` is large. -/
theorem card_primes_modEq_window_ge {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) {lam Lam κ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hκ : 0 < κ) : ∃ X₀ : ℝ, ∀ x y : ℝ, X₀ ≤ x →
    lam * x ≤ y → y ≤ Lam * x →
    (1 - κ) * y / ((q.totient : ℝ) * Real.log x) ≤
      (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1
    (eventually_card_primes_modEq_window_ge hq hc hlam hLam hκ)
  exact ⟨X₀, fun x y hx => hX₀ x hx y⟩

/-- `φ(W d) = d φ(W)` when every prime factor of `d` divides `W`. -/
theorem totient_mul_eq_of_dvd {W d : ℕ} (hW : W ≠ 0) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ W) : (W * d).totient = d * W.totient := by
  have hpf : (W * d).primeFactors = W.primeFactors := by
    rw [Nat.primeFactors_mul hW hd]
    refine union_eq_left.2 fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.2 ⟨hp', h p hp' (Nat.dvd_of_mem_primeFactors hp), hW⟩
  have h1 := Nat.totient_mul_prod_primeFactors (W * d)
  have h2 := Nat.totient_mul_prod_primeFactors W
  rw [hpf] at h1
  have hP : 0 < ∏ p ∈ W.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc d, h2]
  ring

/-- The primes of a residue class `c + q i`, `i < k`, are at most the number of indices `i < k`
for which `c + q i` is prime. -/
theorem card_primes_modEq_Ioc_le {q c k : ℕ} (hq : 0 < q) (hc : 1 ≤ c) :
    ((Ioc (c - 1) (c - 1 + q * (k - 1))).filter fun p => p.Prime ∧ p ≡ c [MOD q]).card ≤
      ((range k).filter fun i => (c + q * i).Prime).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  refine (card_le_card ?_).trans (card_image_le (f := fun i => c + q * i))
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hp1, hp2⟩, hpp, hpc⟩ := hp
  have hcp : c ≤ p := by omega
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hcp).1 hpc.symm
  have hik : q * i ≤ q * (k - 1) := by omega
  have hik' : i ≤ k - 1 := Nat.le_of_mul_le_mul_left hik hq
  refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
  rw [show c + q * i = p by omega]
  exact hpp

/-- The sum of `primeWeight` along an arithmetic progression counts its primes. -/
theorem sum_primeWeight_ap (W B R a d k : ℕ) :
    ∑ i ∈ range k, primeWeight W B R (a + d * i) =
      sieveG W R * ((range k).filter fun i => (W * a + B + W * d * i).Prime).card := by
  simp only [primeWeight]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext i
  simp only [mem_filter]
  rw [show W * (a + d * i) + B = W * a + B + W * d * i by ring]

/-- `⌊t⌋₊ ≥ t / 2` for `t ≥ 1`. -/
theorem half_le_floor {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht)
  have h2 := Nat.lt_floor_add_one t
  linarith

/-- An elementary inequality used for `le_sieveG_mul_of_count`. -/
theorem aux_ineq {ρ κ : ℝ} (hρ : ρ < 1) (hκ : 0 ≤ κ) (hρκ : 0 < ρ - κ) :
    ρ - κ ≤ (ρ - κ / 4) * ((1 - κ / 4) * (1 - κ / 4)) := by
  nlinarith [mul_nonneg hκ hκ, mul_nonneg (mul_nonneg hκ hκ) hκ]

/-- The arithmetic of Step 4: a count of `(1 - κ/4) (k - 1) W / (φ(W) log x)` primes gives an
average `≥ ρ - κ` of the prime weight `G_W(R)` when `log R / log x ≥ ρ - κ/4`. -/
theorem le_sieveG_mul_of_count {ρ κ C₁ x cnt : ℝ} {W M d k : ℕ} (hρ : ρ < 1)
    (hκ : 0 < κ) (hρκ : 0 < ρ - κ) (hW : 1 ≤ W) (hd : 1 ≤ d) (hM4 : 1 ≤ M)
    (hMρ : (1 : ℝ) ≤ (M : ℝ) ^ ρ) (hx1 : 1 < x) (hLx1 : Real.log x ≤ C₁ + Real.log M)
    (hC₁0 : 0 ≤ C₁) (hT : Real.log 2 + C₁ ≤ κ * Real.log M / 4) (hkr : 4 / κ ≤ (k : ℝ))
    (hcnt2 : (1 - κ / 4) * (W * d * (k - 1)) / ((d * W.totient) * Real.log x) ≤ cnt) :
    (ρ - κ) * k ≤ sieveG W ⌊(M : ℝ) ^ ρ⌋₊ * cnt := by
  set R := ⌊(M : ℝ) ^ ρ⌋₊ with hRdef
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM4
  have hk4 : (4 : ℝ) < k := lt_of_lt_of_le (by rw [lt_div_iff₀ hκ]; linarith) hkr
  have hκ1 : κ < 1 := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast hMρ)
  have hRh := half_le_floor hMρ
  have hG := sieveG_ge_log W R hW hR1
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hLR0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR1)
  have hlogM : Real.log ((M : ℝ) ^ ρ / 2) = ρ * Real.log M - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hMpos]
  have hLR1 : ρ * Real.log M - Real.log 2 ≤ Real.log R := by
    rw [← hlogM]; exact Real.log_le_log (by positivity) hRh
  have hLR : (ρ - κ / 4) * Real.log x ≤ Real.log R := by
    have h1 : (ρ - κ / 4) * Real.log x ≤ (ρ - κ / 4) * (C₁ + Real.log M) :=
      mul_le_mul_of_nonneg_left hLx1 (by linarith)
    have h2 : (ρ - κ / 4) * C₁ ≤ 1 * C₁ := mul_le_mul_of_nonneg_right (by linarith) hC₁0
    have h3 : (ρ - κ / 4) * (C₁ + Real.log M) =
        (ρ - κ / 4) * C₁ + ρ * Real.log M - κ * Real.log M / 4 := by ring
    linarith
  -- combine
  have hA : (1 - κ / 4) * (W * d * (k - 1)) ≤ cnt * (d * W.totient * Real.log x) := by
    rw [← div_le_iff₀ (by positivity)]; exact hcnt2
  have hA' : (1 - κ / 4) * W * (k - 1) ≤ cnt * W.totient * Real.log x := by
    have hd0 : (0 : ℝ) < d := by linarith
    have : d * ((1 - κ / 4) * W * (k - 1)) ≤ d * (cnt * W.totient * Real.log x) := by
      linarith [show d * ((1 - κ / 4) * W * (k - 1)) = (1 - κ / 4) * (W * d * (k - 1)) by ring,
        show d * (cnt * W.totient * Real.log x) = cnt * (d * W.totient * Real.log x) by ring]
    exact le_of_mul_le_mul_left this hd0
  have hG' : W.totient * Real.log R ≤ sieveG W R * W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hG; exact hG
  have hcnt0 : 0 ≤ cnt := (div_nonneg (mul_nonneg (by linarith)
    (mul_nonneg (by positivity) (by linarith))) (by positivity)).trans hcnt2
  have hB1 : Real.log R * ((1 - κ / 4) * W * (k - 1)) ≤ sieveG W R * cnt * W * Real.log x := by
    calc Real.log R * ((1 - κ / 4) * W * (k - 1))
        ≤ Real.log R * (cnt * W.totient * Real.log x) := mul_le_mul_of_nonneg_left hA' hLR0
      _ = (W.totient * Real.log R) * (cnt * Real.log x) := by ring
      _ ≤ (sieveG W R * W) * (cnt * Real.log x) :=
          mul_le_mul_of_nonneg_right hG' (by positivity)
      _ = sieveG W R * cnt * W * Real.log x := by ring
  have hkk : (1 - κ / 4) * k ≤ (k : ℝ) - 1 := by
    rw [div_le_iff₀ hκ] at hkr
    have : (1 - κ / 4) * k = k - k * κ / 4 := by ring
    linarith
  have hB2 : (ρ - κ / 4) * Real.log x * ((1 - κ / 4) * W * (k - 1)) ≤
      sieveG W R * cnt * W * Real.log x :=
    (mul_le_mul_of_nonneg_right hLR
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith))).trans hB1
  have hB3 : (ρ - κ / 4) * ((1 - κ / 4) * (k - 1)) ≤ sieveG W R * cnt := by
    have hWL : (0 : ℝ) < W * Real.log x := by positivity
    refine le_of_mul_le_mul_right ?_ hWL
    linarith [show (ρ - κ / 4) * ((1 - κ / 4) * (k - 1)) * (W * Real.log x) =
      (ρ - κ / 4) * Real.log x * ((1 - κ / 4) * W * (k - 1)) by ring,
      show sieveG W R * cnt * (W * Real.log x) = sieveG W R * cnt * W * Real.log x by ring]
  have hB4 : (ρ - κ / 4) * ((1 - κ / 4) * ((1 - κ / 4) * k)) ≤
      (ρ - κ / 4) * ((1 - κ / 4) * (k - 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkk (by linarith)) (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB5 : (ρ - κ) * k ≤ (ρ - κ / 4) * ((1 - κ / 4) * ((1 - κ / 4) * k)) := by
    have := mul_le_mul_of_nonneg_right (aux_ineq hρ hκ.le hρκ) hk0
    linarith [show (ρ - κ / 4) * ((1 - κ / 4) * (1 - κ / 4)) * k =
      (ρ - κ / 4) * ((1 - κ / 4) * ((1 - κ / 4) * k)) by ring]
  linarith


/-- **Prime weights have large averages on long progressions** (Step 4 of the blueprint): for
`B` coprime to `W` of size `≍ W M`, on every arithmetic progression in `[1, M]` with at least
`η M` terms the average of `primeWeight W B ⌊M^ρ⌋₊` is at least `ρ - κ`. The difference `d`
of such a progression is at most `2/η ≤ w`, so the modulus `W d` has the prime factors of `W`,
and the prime number theorem in arithmetic progressions applies uniformly to the finitely many
pairs `(W d, c mod W d)`. -/
theorem primeWeight_APAvgLower {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) {w W : ℕ} (hW : 1 ≤ W)
    (hwW : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) {η : ℝ} (hη : 0 < η) (hηw : 2 / η ≤ w)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hκ : 0 < κ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ B : ℕ, B.Coprime W → lam * (W * M) ≤ B →
      (B : ℝ) ≤ Lam * (W * M) →
      APAvgLower (primeWeight W B ⌊(M : ℝ) ^ ρ⌋₊) M η (ρ - κ) := by
  by_cases hρκ : ρ - κ ≤ 0
  · refine ⟨0, fun M _ B _ _ _ a d k _ _ hk _ _ => ?_⟩
    have : 0 ≤ ∑ i ∈ range k, primeWeight W B ⌊(M : ℝ) ^ ρ⌋₊ (a + d * i) :=
      sum_nonneg fun i _ => by
        simp only [primeWeight]
        split_ifs
        · exact (zero_le_one.trans (one_le_sieveG _ _ (Nat.le_floor (by
            simp only [Nat.cast_one]; exact Real.one_le_rpow (by
              have : (1 : ℝ) ≤ k := by exact_mod_cast hk
              exact_mod_cast (show 1 ≤ M by omega)) hρ₀.le))))
        · exact le_rfl
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  rw [not_le] at hρκ
  have hκ1 : κ < 1 := by linarith
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  set lam' : ℝ := η / (2 * (Lam + 1)) with hlam'
  set Lam' : ℝ := max (1 / lam) lam' with hLam'
  have hlam'0 : 0 < lam' := by positivity
  set I := Icc 1 w ×ˢ range (W * w)
  have hev : ∀ᶠ x : ℝ in atTop, ∀ i ∈ I, i.2.Coprime (W * i.1) → ∀ y : ℝ, lam' * x ≤ y →
      y ≤ Lam' * x → (1 - κ / 4) * y / (((W * i.1).totient : ℝ) * Real.log x) ≤
        (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun p => p.Prime ∧ p ≡ i.2 [MOD W * i.1]).card : ℝ) := by
    refine (eventually_all_finset I).2 fun i hi => ?_
    by_cases hcop : i.2.Coprime (W * i.1)
    · have hi1 : 1 ≤ i.1 := (mem_Icc.1 (mem_product.1 hi).1).1
      filter_upwards [eventually_card_primes_modEq_window_ge (q := W * i.1) (c := i.2)
        (Nat.one_le_iff_ne_zero.2 (by positivity)) hcop hlam'0 (le_max_right _ _)
        (by positivity : 0 < κ / 4)] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h => absurd h hcop
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (1 : ℝ)))
  set C₁ : ℝ := Real.log ((Lam + 1) * W) with hC₁
  have hC₁0 : 0 ≤ C₁ := Real.log_nonneg (by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW
    nlinarith)
  have hMev : ∀ᶠ M : ℕ in atTop, 4 / (κ * η) ≤ (M : ℝ) ∧ X₀ / lam ≤ (M : ℝ) ∧
      4 * (Real.log 2 + C₁) / κ ≤ Real.log M ∧ 1 ≤ M :=
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
        (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _).and
          (eventually_ge_atTop 1))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hMev
  refine ⟨M₀, fun M hM B hB hB1 hB2 a d k ha hd hk hak hηk => ?_⟩
  obtain ⟨hM1, hM2, hM3, hM4⟩ := hM₀ M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM4
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hk1 : 1 ≤ k := hk
  have hkM : k ≤ M := by
    have : k - 1 ≤ d * (k - 1) := Nat.le_mul_of_pos_left _ hd
    omega
  have hkr : (4 : ℝ) / κ ≤ k := by
    have : 4 / κ = η * (4 / (κ * η)) := by field_simp
    rw [this]
    exact (mul_le_mul_of_nonneg_left hM1 hη.le).trans hηk
  have hk4 : (4 : ℝ) < k := lt_of_lt_of_le (by rw [lt_div_iff₀ hκ]; linarith) hkr
  -- the difference of the progression is at most `w`
  have hkm1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk1]; ring
  have hdk : (d : ℝ) * (k - 1) ≤ M := by
    have : d * (k - 1) ≤ M := by omega
    rw [← hkm1]; exact_mod_cast this
  have hηM2 : 2 ≤ η * M := by
    have : η * M ≥ η * (4 / (κ * η)) := mul_le_mul_of_nonneg_left hM1 hη.le
    have h2 : η * (4 / (κ * η)) = 4 / κ := by field_simp
    have h3 : (4 : ℝ) / κ ≥ 4 := by rw [ge_iff_le, le_div_iff₀ hκ]; linarith
    linarith
  have hdw : d ≤ w := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (d : ℝ) ≤ 2 / η := by
      rw [le_div_iff₀ hη]
      nlinarith
    exact_mod_cast this.trans hηw
  have hdW : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ W := fun p hp hpd =>
    hwW p hp ((Nat.le_of_dvd hd hpd).trans hdw)
  -- the progression `c + W d i`
  set c := W * a + B with hc
  set q := W * d with hq
  have hq0 : 0 < q := Nat.mul_pos hW hd
  have hcW : c.Coprime W := by
    rw [hc, add_comm, Nat.coprime_add_mul_left_left]; exact hB
  have hcq : c.Coprime q := by
    refine Nat.Coprime.mul_right hcW (Nat.coprime_of_dvd fun p hp hpc hpd => ?_)
    exact (Nat.Prime.coprime_iff_not_dvd hp).1
      (Nat.Coprime.coprime_dvd_left (dvd_refl p) ((hcW.symm.coprime_dvd_left (hdW p hp hpd)).symm
        |>.symm)) hpc
  have hc1 : 1 ≤ c := by
    have : 1 ≤ W * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  set x : ℝ := ((c - 1 : ℕ) : ℝ) with hx
  set y : ℝ := ((q * (k - 1) : ℕ) : ℝ) with hy
  have hxc : x = W * a + B - 1 := by
    rw [hx, Nat.cast_sub hc1, hc]; push_cast; ring
  have hyq : y = W * d * (k - 1) := by rw [hy, hq]; push_cast [Nat.cast_sub hk1]; ring
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haM : (a : ℝ) ≤ M := by exact_mod_cast (show a ≤ M by omega)
  have hWa : (1 : ℝ) ≤ W * a := one_le_mul_of_one_le_of_one_le hW1 ha1
  have hWaM : (W : ℝ) * a ≤ W * M := mul_le_mul_of_nonneg_left haM (by positivity)
  have hxB : (B : ℝ) ≤ x := by rw [hxc]; linarith
  have hxU : x ≤ (Lam + 1) * (W * M) := by rw [hxc]; linarith
  have hX : X₀ ≤ x := by
    have : X₀ ≤ lam * M := by rwa [div_le_iff₀' hlam] at hM2
    have h2 : lam * M ≤ lam * (W * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hMpos.le hW1) hlam.le
    linarith
  obtain ⟨hcount, hx1⟩ := hX₀ x hX
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk1' : η * M / 2 ≤ (k : ℝ) - 1 := by linarith
  have hy1 : lam' * x ≤ y := by
    have h1 : lam' * x ≤ η * (W * M) / 2 := by
      rw [hlam']
      calc η / (2 * (Lam + 1)) * x ≤ η / (2 * (Lam + 1)) * ((Lam + 1) * (W * M)) :=
            mul_le_mul_of_nonneg_left hxU (by positivity)
        _ = η * (W * M) / 2 := by field_simp
    rw [hyq]
    have h2 : 1 * (η * M / 2) ≤ (d : ℝ) * (k - 1) :=
      mul_le_mul hd1 hk1' (by positivity) (by positivity)
    have h3 : (W : ℝ) * (1 * (η * M / 2)) ≤ W * (d * (k - 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (W : ℝ) * (1 * (η * M / 2)) = η * (W * M) / 2 := by ring
    have h5 : (W : ℝ) * (d * (k - 1)) = W * d * (k - 1) := by ring
    linarith
  have hy2 : y ≤ Lam' * x := by
    have h1 : y ≤ W * M := by
      rw [hyq, mul_assoc]; exact mul_le_mul_of_nonneg_left hdk (by positivity)
    have h2 : (W : ℝ) * M ≤ 1 / lam * x := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlam, mul_comm]; linarith
    have h3 : 1 / lam * x ≤ Lam' * x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  have hmem : (d, c % q) ∈ I :=
    mem_product.2 ⟨mem_Icc.2 ⟨hd, hdw⟩, mem_range.2 ((Nat.mod_lt _ hq0).trans_le
      (Nat.mul_le_mul_left _ hdw))⟩
  have hcop' : (c % q).Coprime (W * d) := by
    rw [← hq, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcq
  have hcnt := hcount (d, c % q) hmem hcop' y hy1 hy2
  simp only at hcnt
  have hfl : ⌊x + y⌋₊ = c - 1 + q * (k - 1) := by
    rw [hx, hy, ← Nat.cast_add, Nat.floor_natCast]
  rw [hfl, hx, Nat.floor_natCast, ← hx] at hcnt
  have hmodeq : ∀ p : ℕ, (p ≡ c % (W * d) [MOD W * d]) ↔ p ≡ c [MOD q] := fun p => by
    rw [← hq]
    exact ⟨fun h => h.trans (Nat.mod_modEq c q), fun h => h.trans (Nat.mod_modEq c q).symm⟩
  have hle := card_primes_modEq_Ioc_le (q := q) (c := c) (k := k) hq0 hc1
  have hset : ((Ioc (c - 1) (c - 1 + q * (k - 1))).filter fun p => p.Prime ∧ p ≡ c % q [MOD q]) =
      (Ioc (c - 1) (c - 1 + q * (k - 1))).filter fun p => p.Prime ∧ p ≡ c [MOD q] :=
    filter_congr fun p _ => by rw [hmodeq p]
  rw [hset] at hcnt
  set cnt : ℝ := (((range k).filter fun i => (c + q * i).Prime).card : ℝ) with hcntdef
  have hcnt2 : (1 - κ / 4) * y / ((q.totient : ℝ) * Real.log x) ≤ cnt :=
    hcnt.trans (by rw [hcntdef]; exact_mod_cast hle)
  set R := ⌊(M : ℝ) ^ ρ⌋₊ with hRdef
  have hS : ∑ i ∈ range k, primeWeight W B R (a + d * i) = sieveG W R * cnt :=
    sum_primeWeight_ap W B R a d k
  rw [hS]
  have htot : ((q.totient : ℕ) : ℝ) = d * W.totient := by
    rw [hq, totient_mul_eq_of_dvd (by omega) (by omega) hdW]; push_cast; ring
  have hMρ : (1 : ℝ) ≤ (M : ℝ) ^ ρ := Real.one_le_rpow (by exact_mod_cast hM4) hρ₀.le
  have hLx1 : Real.log x ≤ C₁ + Real.log M := by
    rw [hC₁, ← Real.log_mul (by positivity) hMpos.ne']
    exact Real.log_le_log (by linarith) (by rw [mul_assoc]; exact hxU)
  have hT : Real.log 2 + C₁ ≤ κ * Real.log M / 4 := by
    rw [div_le_iff₀ hκ] at hM3; linarith
  rw [hyq, htot] at hcnt2
  exact le_sieveG_mul_of_count hρ hκ hρκ hW hd hM4 hMρ hx1 hLx1 hC₁0 hT hkr hcnt2

end TopComb.NumberTheory.ThreePrimeWindows
