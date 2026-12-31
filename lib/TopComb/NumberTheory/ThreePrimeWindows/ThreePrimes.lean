module

public import TopComb.NumberTheory.ThreePrimeWindows.TransferenceComplete
public import TopComb.NumberTheory.ThreePrimeWindows.RestrictionSieve
public import TopComb.NumberTheory.ThreePrimeWindows.FourierUniform
public import TopComb.NumberTheory.ThreePrimeWindows.PrimeCount
public import TopComb.NumberTheory.ThreePrimeWindows.Windows
public import Mathlib.NumberTheory.Primorial

/-!
# Three primes in proportional windows

Assembly (Step 9 of the plan) of the transference proof that every large odd `N` is a sum of
three primes lying in prescribed windows of proportional length.

* `three_primes_windows_core`: for `δ₀, c₀ > 0`, large odd `N` and window starts `ℓ_i ≥ c₀ N`
  with `ℓ₁ + ℓ₂ + ℓ₃ + ⌊3H/4⌋ = N`, `H = ⌊δ₀ N⌋`, there are primes `p_i ∈ (ℓ_i, ℓ_i + H)` with
  `p₁ + p₂ + p₃ = N`.
* `three_primes_proportional`: for `l_i > 0`, `l₁ + l₂ + l₃ = 1` and `δ > 0`, every large odd
  `N` is `p₁ + p₂ + p₃` with `|p_i - l_i N| ≤ δ N`.
* `three_primes_two_in_window` (Theorem T of the plan): every large odd `N` is `a + s + c` with
  primes `a, s, c` and `(1/5 - δ) N ≤ a, s < N/5`.

The W-trick: with `W = w#`, residues `b_i` (`exists_residues`) and `B_i = W ⌊ℓ_i/W⌋ + b_i`,
the functions `f_i = primeWeight W B_i ⌊M^{47/100}⌋₊` on `[1, M]`, `M = H/W - 2`, are majorised by
the enveloping sieve weights `ν_i`; their averages on long progressions exceed `0.469`
(`primeWeight_APAvgLower`), the `ν_i` are Fourier-uniform (`sieveWeight_fourier_uniform`), the
`f_i` satisfy a restriction estimate (`restrNorm_primeWeight_le`), and the transference principle
at density threshold `23/50` (`conv3_ge_transference`) gives `conv3 f₁ f₂ f₃ M J > 0`.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017.
* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060.
* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581.
* O. Ramaré, I. Z. Ruzsa, *Additive properties of dense subsets of sifted sequences*.
-/

@[expose] public section

open Finset

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- A positive `conv3` has a representation `J = j₁ + j₂ + j₃` with nonzero values. -/
theorem exists_of_conv3_pos {f₁ f₂ f₃ : ℕ → ℝ} {M J : ℕ} (h : 0 < conv3 f₁ f₂ f₃ M J) :
    ∃ j₁ j₂ j₃ : ℕ, j₁ ∈ Icc 1 M ∧ j₂ ∈ Icc 1 M ∧ j₃ ∈ Icc 1 M ∧ j₁ + j₂ + j₃ = J ∧
      f₁ j₁ ≠ 0 ∧ f₂ j₂ ≠ 0 ∧ f₃ j₃ ≠ 0 := by
  obtain ⟨j₁, h1, h1'⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨j₂, h2, h2'⟩ := exists_ne_zero_of_sum_ne_zero h1'
  obtain ⟨j₃, h3, h3'⟩ := exists_ne_zero_of_sum_ne_zero h2'
  split_ifs at h3' with hJ
  · simp only [mul_ne_zero_iff] at h3'
    exact ⟨j₁, j₂, j₃, h1, h2, h3, hJ, h3'.1.1, h3'.1.2, h3'.2⟩
  · exact absurd rfl h3'

/-- `0 ≤ primeWeight`. -/
theorem primeWeight_nonneg' {W B R j : ℕ} (hR : 1 ≤ R) : 0 ≤ primeWeight W B R j := by
  unfold primeWeight
  split_ifs
  · exact zero_le_one.trans (one_le_sieveG W R hR)
  · exact le_rfl

/-- The core theorem for windows of length `H ∈ [δN, c₀N]` (Step 9 of the blueprint):
three primes `p_i ∈ (ℓ_i, ℓ_i + H)` with `p₁ + p₂ + p₃ = N`, whenever `ℓ_i ≥ c₀ N` and
`ℓ₁ + ℓ₂ + ℓ₃ + ⌊3H/4⌋ = N`. -/
theorem three_primes_windows_of_le {δ c₀ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → ∀ H : ℕ, δ * N ≤ H → (H : ℝ) ≤ c₀ * N →
      ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ, c₀ * N ≤ ℓ₁ → c₀ * N ≤ ℓ₂ → c₀ * N ≤ ℓ₃ →
      ℓ₁ + ℓ₂ + ℓ₃ + 3 * H / 4 = N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N ∧
        ℓ₁ < p₁ ∧ p₁ < ℓ₁ + H ∧ ℓ₂ < p₂ ∧ p₂ < ℓ₂ + H ∧ ℓ₃ < p₃ ∧ p₃ < ℓ₃ + H := by
  set ρ : ℝ := 47 / 100 with hρ
  have hρ₀ : 0 < ρ := by norm_num
  have hρ1 : ρ < 1 := by norm_num
  -- restriction (NT4)
  obtain ⟨K, hK1, MK, hK⟩ := restrNorm_primeWeight_le hρ₀ hρ1
  -- transference (NT6, NT7)
  obtain ⟨η, c, hη, hc, MT, hT⟩ := conv3_ge_transference (q := 5 / 2) (K := K)
    (ε := 9 / 1000) (by norm_num) (by norm_num) hK1 (by norm_num)
  -- the W-trick
  set w : ℕ := ⌈8 / η⌉₊ + 5 with hw
  have hw8 : 8 / η ≤ (⌈8 / η⌉₊ : ℝ) := Nat.le_ceil _
  have hwr : (w : ℝ) = ⌈8 / η⌉₊ + 5 := by rw [hw]; push_cast; ring
  have hw5 : 5 ≤ w := by omega
  set W := primorial w with hWdef
  obtain ⟨hW1, hW2, hWsq, hwW⟩ := primorial_facts (w := w) (by omega)
  have hW2' : 2 ≤ W := Nat.le_of_dvd hW1 hW2
  have hηw : 2 / η ≤ w := by
    have : 2 / η ≤ 8 / η := div_le_div_of_nonneg_right (by norm_num) hη.le
    linarith
  have hw3 : 3 / ((w : ℝ) - 1) ≤ η / 2 := by
    have h8 : 8 / η + 4 ≤ (w : ℝ) - 1 := by linarith
    have h6 : 6 / η ≤ (w : ℝ) - 1 := by
      have : 6 / η ≤ 8 / η := div_le_div_of_nonneg_right (by norm_num) hη.le
      linarith
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hη] at h6
    nlinarith
  -- Fourier uniformity (NT3)
  obtain ⟨MF, hF⟩ := sieveWeight_fourier_uniform (ρ := ρ) hρ₀ (by norm_num) hw5 hW1 hwW
    (κ := η / 2) (by positivity)
  -- averages on progressions (NT5)
  obtain ⟨MA, hA⟩ := primeWeight_APAvgLower hρ₀ hρ1 hW1 hwW hη hηw (lam := 1 / 2)
    (Lam := 4 / δ + 1) (κ := 1 / 1000) (by norm_num) (by
      have : 0 < 4 / δ := by positivity
      linarith) (by norm_num)
  set M₁ : ℕ := max (max (max MK MT) (max MF MA)) (max W 1) with hM₁
  set T : ℝ := 6 * W / δ + W + 8 * W ^ 2 / δ ^ 2 + 2 * W * M₁ / δ + (24 * W + 4) / δ
  refine ⟨⌈T⌉₊, fun N hN hNodd H hH1 hH2 ℓ₁ ℓ₂ ℓ₃ hℓ₁ hℓ₂ hℓ₃ hsum => ?_⟩
  have hTN : T ≤ N := (Nat.ceil_le.1 hN)
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hM0' : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg M₁
  have t1 : 6 * W / δ ≤ T := by
    have : 0 ≤ 8 * (W : ℝ) ^ 2 / δ ^ 2 := by positivity
    have : 0 ≤ 2 * (W : ℝ) * M₁ / δ := by positivity
    have : 0 ≤ (24 * (W : ℝ) + 4) / δ := by positivity
    linarith
  have t2 : (W : ℝ) ≤ T := by
    have : 0 ≤ 6 * (W : ℝ) / δ := by positivity
    have : 0 ≤ 8 * (W : ℝ) ^ 2 / δ ^ 2 := by positivity
    have : 0 ≤ 2 * (W : ℝ) * M₁ / δ := by positivity
    have : 0 ≤ (24 * (W : ℝ) + 4) / δ := by positivity
    linarith
  have t3 : 8 * W ^ 2 / δ ^ 2 ≤ T := by
    have : 0 ≤ 6 * (W : ℝ) / δ := by positivity
    have : 0 ≤ 2 * (W : ℝ) * M₁ / δ := by positivity
    have : 0 ≤ (24 * (W : ℝ) + 4) / δ := by positivity
    linarith
  have t4 : 2 * W * M₁ / δ ≤ T := by
    have : 0 ≤ 6 * (W : ℝ) / δ := by positivity
    have : 0 ≤ 8 * (W : ℝ) ^ 2 / δ ^ 2 := by positivity
    have : 0 ≤ (24 * (W : ℝ) + 4) / δ := by positivity
    linarith
  have t5 : (24 * W + 4) / δ ≤ T := by
    have : 0 ≤ 6 * (W : ℝ) / δ := by positivity
    have : 0 ≤ 8 * (W : ℝ) ^ 2 / δ ^ 2 := by positivity
    have : 0 ≤ 2 * (W : ℝ) * M₁ / δ := by positivity
    linarith
  have hb' : 6 * (W : ℝ) ≤ δ * N := by
    have := t1.trans hTN; rwa [div_le_iff₀' hδ] at this
  have hcN : (W : ℝ) ≤ N := by linarith
  have hd : 8 * (W : ℝ) ^ 2 ≤ δ ^ 2 * N := by
    have := t3.trans hTN; rwa [div_le_iff₀' (by positivity)] at this
  have he : 2 * (W : ℝ) * M₁ ≤ δ * N := by
    have := t4.trans hTN; rwa [div_le_iff₀' hδ] at this
  have hH24 : 24 * W + 4 ≤ H := by
    have : (24 * W + 4 : ℝ) ≤ H := by
      have := t5.trans hTN; rw [div_le_iff₀' hδ] at this; linarith
    exact_mod_cast this
  -- residues and the target `J`
  obtain ⟨b₁, b₂, b₃, -, hb₁, -, hb₂, -, hb₃, hc₁, hc₂, hc₃, hbN⟩ := exists_residues hWsq hW2 hNodd
  obtain ⟨J, hJN, hJ1, hJ2⟩ := exists_target_window (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) hW1 hH24
    hsum hb₁ hb₂ hb₃ hbN
  set M := H / W - 2 with hM
  set B : Fin 3 → ℕ := ![W * (ℓ₁ / W) + b₁, W * (ℓ₂ / W) + b₂, W * (ℓ₃ / W) + b₃] with hB
  set ℓ : Fin 3 → ℕ := ![ℓ₁, ℓ₂, ℓ₃] with hℓ
  have hℓN : ∀ i, c₀ * N ≤ ℓ i ∧ ℓ i ≤ N := by
    intro i; fin_cases i
    · exact ⟨hℓ₁, by simp [hℓ]; omega⟩
    · exact ⟨hℓ₂, by simp [hℓ]; omega⟩
    · exact ⟨hℓ₃, by simp [hℓ]; omega⟩
  have hBb : ∀ i, ∃ b, b < W ∧ b.Coprime W ∧ B i = W * (ℓ i / W) + b := by
    intro i; fin_cases i
    · exact ⟨b₁, hb₁, hc₁, rfl⟩
    · exact ⟨b₂, hb₂, hc₂, rfl⟩
    · exact ⟨b₃, hb₃, hc₃, rfl⟩
  have hsz : ∀ i, M₁ ≤ M ∧ M ≤ B i ∧ B i ≤ M ^ 2 ∧ (1 / 2 : ℝ) * (W * M) ≤ B i ∧
      (B i : ℝ) ≤ (4 / δ + 1) * (W * M) ∧ (B i).Coprime W := by
    intro i
    obtain ⟨b, hb, hbc, hBi⟩ := hBb i
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      window_sizes hW2' hδ hH1 hH2 (hℓN i).1 (hℓN i).2 hb hb' hcN hd he rfl hBi
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    rw [hBi, Nat.coprime_mul_left_add_left]; exact hbc
  obtain ⟨hMM₁, -⟩ := hsz 0
  have hMK : MK ≤ M := by omega
  have hMT : MT ≤ M := by omega
  have hMF : MF ≤ M := by omega
  have hMA : MA ≤ M := by omega
  have hWM : W ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMρ : (1 : ℝ) ≤ (M : ℝ) ^ ρ := Real.one_le_rpow (by exact_mod_cast hM1) hρ₀.le
  have hR1 : 1 ≤ ⌊(M : ℝ) ^ ρ⌋₊ := Nat.le_floor (by exact_mod_cast hMρ)
  have hRM : ⌊(M : ℝ) ^ ρ⌋₊ ≤ M := by
    refine Nat.floor_le_of_le ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) hρ1.le
  set f : Fin 3 → ℕ → ℝ := fun i => primeWeight W (B i) ⌊(M : ℝ) ^ ρ⌋₊ with hf
  set ν : Fin 3 → ℕ → ℝ := fun i => sieveWeight W (B i) ⌊(M : ℝ) ^ ρ⌋₊ with hν
  have hconv := hT M hMT f ν (fun i j hj => ⟨primeWeight_nonneg' hR1,
      primeWeight_le_sieveWeight hR1 (by
        have := (hsz i).2.1
        have : 1 ≤ W * j := Nat.one_le_iff_ne_zero.2 (by
          have := (mem_Icc.1 hj).1; positivity)
        omega)⟩)
    (fun i => by
      have h := hA M hMA (B i) (hsz i).2.2.2.2.2 (hsz i).2.2.2.1 (hsz i).2.2.2.2.1
      convert h using 1; norm_num [hρ])
    (fun i γ _ => by
      have h := hF M hMF (B i) (by have := (hsz i).2.1; omega) (hsz i).2.2.2.2.2
        ((γ : ℝ) / (4 * M))
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      calc _ ≤ (3 / ((w : ℝ) - 1) + η / 2) * M := h
        _ ≤ (η / 2 + η / 2) * M := by gcongr
        _ = η * M := by ring)
    (fun i => by
      have h := hK M hMK W (B i) hW1 hWM (hsz i).2.1 (hsz i).2.2.1 (hsz i).2.2.2.2.2
      convert h using 2; norm_num)
    J hJ1 hJ2
  have hpos : 0 < conv3 (f 0) (f 1) (f 2) M J := by
    have : (0 : ℝ) < c * (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < M := by exact_mod_cast hM1
      positivity
    linarith
  obtain ⟨j₁, j₂, j₃, hj₁, hj₂, hj₃, hjJ, hf₁, hf₂, hf₃⟩ := exists_of_conv3_pos hpos
  have hprime : ∀ i j, f i j ≠ 0 → (W * j + B i).Prime := fun i j h => by
    by_contra hn
    exact h (by simp [hf, primeWeight, hn])
  have hwin : ∀ i, ∀ j ∈ Icc 1 M, ℓ i < W * j + B i ∧ W * j + B i < ℓ i + H := by
    intro i j hj
    obtain ⟨b, hb, -, hBi⟩ := hBb i
    rw [hBi]
    exact mem_window hb (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
  refine ⟨W * j₁ + B 0, W * j₂ + B 1, W * j₃ + B 2, hprime 0 j₁ hf₁, hprime 1 j₂ hf₂,
    hprime 2 j₃ hf₃, ?_, (hwin 0 j₁ hj₁).1, (hwin 0 j₁ hj₁).2, (hwin 1 j₂ hj₂).1,
    (hwin 1 j₂ hj₂).2, (hwin 2 j₃ hj₃).1, (hwin 2 j₃ hj₃).2⟩
  simp only [hB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← hJN, ← hjJ]
  ring

/-- **Three primes in windows, core theorem** (BLUEPRINT §NT8): for `δ₀, c₀ > 0` and every
large odd `N`, whenever `ℓ_i ≥ c₀ N` and `ℓ₁ + ℓ₂ + ℓ₃ + ⌊3H/4⌋ = N` with `H = ⌊δ₀ N⌋`, there
are primes `p_i ∈ (ℓ_i, ℓ_i + H)` with `p₁ + p₂ + p₃ = N`. Windows longer than `c₀ N` are first
shrunk to length `⌊min(δ₀, c₀) N⌋` (keeping the sum condition), then
`three_primes_windows_of_le` applies. -/
theorem three_primes_windows_core {δ₀ c₀ : ℝ} (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ,
      c₀ * N ≤ ℓ₁ → c₀ * N ≤ ℓ₂ → c₀ * N ≤ ℓ₃ → ℓ₁ + ℓ₂ + ℓ₃ + 3 * ⌊δ₀ * N⌋₊ / 4 = N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N ∧
        ℓ₁ < p₁ ∧ p₁ < ℓ₁ + ⌊δ₀ * N⌋₊ ∧ ℓ₂ < p₂ ∧ p₂ < ℓ₂ + ⌊δ₀ * N⌋₊ ∧
        ℓ₃ < p₃ ∧ p₃ < ℓ₃ + ⌊δ₀ * N⌋₊ := by
  set m := min δ₀ c₀ with hm
  have hm0 : 0 < m := lt_min hδ₀ hc₀
  obtain ⟨N₁, hN₁⟩ := three_primes_windows_of_le (δ := m / 2) (c₀ := c₀) (by positivity)
  refine ⟨max N₁ ⌈2 / m⌉₊, fun N hN hNodd ℓ₁ ℓ₂ ℓ₃ hℓ₁ hℓ₂ hℓ₃ hsum => ?_⟩
  have hmN : 2 ≤ m * N := by
    have := (Nat.ceil_le.1 (le_of_max_le_right hN))
    rwa [div_le_iff₀' hm0] at this
  set H₀ := ⌊δ₀ * N⌋₊ with hH₀
  set H₁ := ⌊c₀ * N⌋₊ with hH₁
  set H := min H₀ H₁ with hH
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH₀r : m / 2 * N ≤ H₀ := by
    have := Nat.lt_floor_add_one (δ₀ * N)
    have : m * N ≤ δ₀ * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hNn
    linarith
  have hH₁r : m / 2 * N ≤ H₁ := by
    have := Nat.lt_floor_add_one (c₀ * N)
    have : m * N ≤ c₀ * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hNn
    linarith
  have hHlow : m / 2 * N ≤ H := by
    rw [hH]; rcases min_choice H₀ H₁ with h | h <;> rw [h] <;> assumption
  have hHup : (H : ℝ) ≤ c₀ * N :=
    (Nat.cast_le.2 (min_le_right H₀ H₁)).trans (Nat.floor_le (by positivity))
  have hHH : H ≤ H₀ := min_le_left _ _
  set D := 3 * H₀ / 4 - 3 * H / 4 with hD
  have hsum' : (ℓ₁ + D / 3) + (ℓ₂ + D / 3) + (ℓ₃ + (D - 2 * (D / 3))) + 3 * H / 4 = N := by
    omega
  have hc : ∀ ℓ t : ℕ, c₀ * N ≤ ℓ → c₀ * N ≤ ((ℓ + t : ℕ) : ℝ) := fun ℓ t h => by
    push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hs, h1, h1', h2, h2', h3, h3'⟩ :=
    hN₁ N (le_of_max_le_left hN) hNodd H hHlow hHup _ _ _ (hc _ _ hℓ₁) (hc _ _ hℓ₂)
      (hc _ _ hℓ₃) hsum'
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hs, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- **Three primes in proportional windows** (two-sided general form): for `l_i > 0` with
`l₁ + l₂ + l₃ = 1` and `δ > 0`, every large odd `N` is `p₁ + p₂ + p₃` with primes
`|p_i - l_i N| ≤ δ N`. -/
theorem three_primes_proportional {l₁ l₂ l₃ δ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (hsum : l₁ + l₂ + l₃ = 1) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N ∧
        |(p₁ : ℝ) - l₁ * N| ≤ δ * N ∧ |(p₂ : ℝ) - l₂ * N| ≤ δ * N ∧
        |(p₃ : ℝ) - l₃ * N| ≤ δ * N := by
  set m := min l₁ (min l₂ l₃) with hm
  have hm0 : 0 < m := lt_min h₁ (lt_min h₂ h₃)
  have hm1 : m ≤ l₁ := min_le_left _ _
  have hm2 : m ≤ l₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ l₃ := (min_le_right _ _).trans (min_le_right _ _)
  set e := min δ m with he
  have he0 : 0 < e := lt_min hδ hm0
  have heδ : e ≤ δ := min_le_left _ _
  have hem : e ≤ m := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := three_primes_windows_core (δ₀ := e / 2) (c₀ := m / 4) (by positivity)
    (by positivity)
  refine ⟨max N₁ ⌈16 / e⌉₊, fun N hN hNodd => ?_⟩
  have heN : 16 ≤ e * N := by
    have := (Nat.ceil_le.1 (le_of_max_le_right hN))
    rwa [div_le_iff₀' he0] at this
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set H := ⌊e / 2 * N⌋₊ with hH
  set F₁ := ⌊l₁ * N⌋₊ with hF₁
  set F₂ := ⌊l₂ * N⌋₊ with hF₂
  have rH : (H : ℝ) ≤ e / 2 * N := Nat.floor_le (by positivity)
  have rF₁ : (F₁ : ℝ) ≤ l₁ * N := Nat.floor_le (by positivity)
  have rF₁' : l₁ * N < F₁ + 1 := Nat.lt_floor_add_one _
  have rF₂ : (F₂ : ℝ) ≤ l₂ * N := Nat.floor_le (by positivity)
  have rF₂' : l₂ * N < F₂ + 1 := Nat.lt_floor_add_one _
  have na1 : 4 * (H / 4) ≤ H := by omega
  have na2 : H < 4 * (H / 4) + 4 := by omega
  have nb1 : 4 * (3 * H / 4) ≤ 3 * H := by omega
  have nb2 : 3 * H < 4 * (3 * H / 4) + 4 := by omega
  have ra1 : 4 * ((H / 4 : ℕ) : ℝ) ≤ H := by exact_mod_cast na1
  have ra2 : (H : ℝ) < 4 * ((H / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast na2
  have rb1 : 4 * ((3 * H / 4 : ℕ) : ℝ) ≤ 3 * H := by exact_mod_cast nb1
  have rb2 : 3 * (H : ℝ) < 4 * ((3 * H / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast nb2
  have hl₁N : m * N ≤ l₁ * N := mul_le_mul_of_nonneg_right hm1 hNn
  have hl₂N : m * N ≤ l₂ * N := mul_le_mul_of_nonneg_right hm2 hNn
  have hl₃N : m * N ≤ l₃ * N := mul_le_mul_of_nonneg_right hm3 hNn
  have hemN : e * N ≤ m * N := mul_le_mul_of_nonneg_right hem hNn
  have heδN : e * N ≤ δ * N := mul_le_mul_of_nonneg_right heδ hNn
  have hl : l₁ * N + l₂ * N + l₃ * N = N := by rw [← add_mul, ← add_mul, hsum, one_mul]
  have haF₁ : H / 4 ≤ F₁ := by
    have : ((H / 4 : ℕ) : ℝ) ≤ F₁ := by linarith
    exact_mod_cast this
  have haF₂ : H / 4 ≤ F₂ := by
    have : ((H / 4 : ℕ) : ℝ) ≤ F₂ := by linarith
    exact_mod_cast this
  have hle : (F₁ - H / 4) + (F₂ - H / 4) + 3 * H / 4 ≤ N := by
    have : (((F₁ - H / 4) + (F₂ - H / 4) + 3 * H / 4 : ℕ) : ℝ) ≤ N := by
      push_cast [Nat.cast_sub haF₁, Nat.cast_sub haF₂]
      linarith
    exact_mod_cast this
  set ℓ₁ := F₁ - H / 4 with hℓ₁
  set ℓ₂ := F₂ - H / 4 with hℓ₂
  set ℓ₃ := N - ℓ₁ - ℓ₂ - 3 * H / 4 with hℓ₃
  have rℓ₁ : (ℓ₁ : ℝ) = F₁ - ((H / 4 : ℕ) : ℝ) := by rw [hℓ₁, Nat.cast_sub haF₁]
  have rℓ₂ : (ℓ₂ : ℝ) = F₂ - ((H / 4 : ℕ) : ℝ) := by rw [hℓ₂, Nat.cast_sub haF₂]
  have rℓ₃ : (ℓ₃ : ℝ) = N - ℓ₁ - ℓ₂ - ((3 * H / 4 : ℕ) : ℝ) := by
    rw [hℓ₃, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hs : ℓ₁ + ℓ₂ + ℓ₃ + 3 * ⌊e / 2 * N⌋₊ / 4 = N := by rw [← hH]; omega
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hps, a1, a1', a2, a2', a3, a3'⟩ :=
    hN₁ N (le_of_max_le_left hN) hNodd ℓ₁ ℓ₂ ℓ₃ (by rw [rℓ₁]; linarith) (by rw [rℓ₂]; linarith)
      (by rw [rℓ₃, rℓ₁, rℓ₂]; linarith) hs
  rw [← hH] at a1' a2' a3'
  have b1 : (ℓ₁ : ℝ) < p₁ := by exact_mod_cast a1
  have b1' : (p₁ : ℝ) < ℓ₁ + H := by exact_mod_cast a1'
  have b2 : (ℓ₂ : ℝ) < p₂ := by exact_mod_cast a2
  have b2' : (p₂ : ℝ) < ℓ₂ + H := by exact_mod_cast a2'
  have b3 : (ℓ₃ : ℝ) < p₃ := by exact_mod_cast a3
  have b3' : (p₃ : ℝ) < ℓ₃ + H := by exact_mod_cast a3'
  refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hps, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    abs_le.2 ⟨?_, ?_⟩⟩
  · rw [rℓ₁] at b1; linarith
  · rw [rℓ₁] at b1'; linarith
  · rw [rℓ₂] at b2; linarith
  · rw [rℓ₂] at b2'; linarith
  · rw [rℓ₃, rℓ₁, rℓ₂] at b3; linarith
  · rw [rℓ₃, rℓ₁, rℓ₂] at b3'; linarith

/-- **Theorem T** (three primes, two of them in a window just below `N/5`): for `δ > 0`, every
large odd `N` is `a + s + c` with primes `a, s, c`, where `(1/5 - δ) N ≤ a, s < N/5`. -/
theorem three_primes_two_in_window {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
    ∃ a s c : ℕ, a.Prime ∧ s.Prime ∧ c.Prime ∧ N = a + s + c ∧
      (1 / 5 - δ) * N ≤ a ∧ (1 / 5 - δ) * N ≤ s ∧ 5 * a < N ∧ 5 * s < N := by
  set e := min δ (1 / 5) with he
  have he0 : 0 < e := lt_min hδ (by norm_num)
  have heδ : e ≤ δ := min_le_left _ _
  have he5 : e ≤ 1 / 5 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := three_primes_proportional (l₁ := 1 / 5 - e / 2) (l₂ := 1 / 5 - e / 2)
    (l₃ := 3 / 5 + e) (δ := e / 3) (by linarith) (by linarith) (by linarith) (by ring)
    (by positivity)
  refine ⟨N₀, fun N hN hNodd => ?_⟩
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hs, h1, h2, -⟩ := hN₀ N hN hNodd
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNodd.pos
  have heN : e * N ≤ δ * N := mul_le_mul_of_nonneg_right heδ (by linarith)
  have heN0 : 0 < e * N := by positivity
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  obtain ⟨h2a, h2b⟩ := abs_le.1 h2
  refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hs.symm, by linarith, by linarith, ?_, ?_⟩
  · have : (5 * p₁ : ℝ) < N := by linarith
    exact_mod_cast this
  · have : (5 * p₂ : ℝ) < N := by linarith
    exact_mod_cast this

end TopComb.NumberTheory.ThreePrimeWindows
