module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Basic.Real.Basic

/-!
# Residues and windows for the W-trick

The integer bookkeeping of Step 1 of the proof that every large odd `N` is a sum of three primes
in prescribed windows (Matomäki–Maynard–Shao, arXiv:1610.02017, Section 4; the plan of this
folder): the primes are sought in the form `p_i = W j_i + B_i` with `j_i ∈ [1, M]`.

* `exists_residues`: for squarefree even `W` and odd `N` there are residues `b_i ∈ [1, W)`
  coprime to `W` with `b₁ + b₂ + b₃ ≡ N (mod W)` (Chinese remainder theorem).
* `mem_window`: with `B = W ⌊ℓ/W⌋ + b`, every `W j + B`, `1 ≤ j ≤ H/W - 2`, lies in `(ℓ, ℓ + H)`.
* `exists_target_window`: if `ℓ₁ + ℓ₂ + ℓ₃ + ⌊3H/4⌋ = N` and `H ≥ 24 W + 4`, then
  `N = B₁ + B₂ + B₃ + W J` with `M/2 ≤ J ≤ M`, `M = H/W - 2`.
* `window_sizes`: for `δN ≤ H ≤ c₀N ≤ ℓ ≤ N` and large `N`, `M ≤ B ≤ M²` and `B ≍ W M`.
* `primorial_facts`: `W = w#` is even, squarefree and divisible by every prime `p ≤ w`.
-/

@[expose] public section

open Finset

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- **Admissible residues** (the local condition at the primes dividing `W`): for even `W` and
odd `N` there are residues `b₁, b₂, b₃ ∈ [1, W)` coprime to `W` with `b₁ + b₂ + b₃ ≡ N (mod W)`.
One takes `b₁ = 1`, `b₂ ≢ 0, N - 1` modulo every prime factor of `W` (Chinese remainder theorem;
at `p = 2` this uses that `N` is odd) and `b₃ ≡ N - 1 - b₂`. -/
theorem exists_residues {W N : ℕ} (hW : Squarefree W) (h2 : 2 ∣ W) (hN : Odd N) :
    ∃ b₁ b₂ b₃ : ℕ, 1 ≤ b₁ ∧ b₁ < W ∧ 1 ≤ b₂ ∧ b₂ < W ∧ 1 ≤ b₃ ∧ b₃ < W ∧
      b₁.Coprime W ∧ b₂.Coprime W ∧ b₃.Coprime W ∧ (b₁ + b₂ + b₃) % W = N % W := by
  have hW0 : 0 < W := Nat.pos_of_ne_zero hW.ne_zero
  have hW2 : 2 ≤ W := Nat.le_of_dvd hW0 h2
  have hN1 : 1 ≤ N := hN.pos
  set t := W.primeFactors
  set a : ℕ → ℕ := fun p => if (N - 1) % p = 1 then 2 else 1 with ha
  have hs : ∀ p ∈ t, (id p) ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id t hs hpp
  -- key facts at each prime `p ∣ W`
  have hkey : ∀ p : ℕ, p.Prime → p ∣ W → k % p ≠ 0 ∧ k % p ≠ (N - 1) % p := by
    intro p hp hpW
    have hkp : k % p = a p % p := hk p (Nat.mem_primeFactors.2 ⟨hp, hpW, hW0.ne'⟩)
    rw [hkp]
    have hp2 := hp.two_le
    by_cases h1 : (N - 1) % p = 1
    · have : a p = 2 := by simp [ha, h1]
      rw [this, h1]
      constructor
      · intro h0
        have : p ∣ 2 := Nat.dvd_of_mod_eq_zero h0
        have hp2' : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
        subst hp2'
        obtain ⟨m, hm⟩ := hN
        omega
      · intro h; rcases Nat.lt_or_ge p 3 with h3 | h3
        · have : p = 2 := by omega
          subst this; obtain ⟨m, hm⟩ := hN; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · have : a p = 1 := by simp [ha, h1]
      rw [this, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, fun h => h1 h.symm⟩
  set b₂ := k % W
  have hb₂W : b₂ < W := Nat.mod_lt _ hW0
  have hb₂p : ∀ p : ℕ, p ∣ W → b₂ % p = k % p := fun p hpW => Nat.mod_mod_of_dvd k hpW
  set b₃ := (N + W - 1 - b₂) % W
  have hcop2 : b₂.Coprime W := Nat.coprime_of_dvd fun p hp hpb hpW =>
    (hkey p hp hpW).1 (by rw [← hb₂p p hpW]; exact Nat.mod_eq_zero_of_dvd hpb)
  have hcop3 : b₃.Coprime W := Nat.coprime_of_dvd fun p hp hpb hpW => by
    have h1 : p ∣ N + W - 1 - b₂ := (Nat.dvd_mod_iff hpW).1 hpb
    apply (hkey p hp hpW).2
    rw [← hb₂p p hpW]
    have h3 : (N + W - 1 - b₂ + b₂) % p = (N - 1 + W) % p := by congr 1; omega
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h1, zero_add, Nat.mod_mod,
      Nat.add_mod (N - 1), Nat.mod_eq_zero_of_dvd hpW, add_zero, Nat.mod_mod] at h3
    exact h3
  have hne : ∀ b : ℕ, b.Coprime W → 1 ≤ b := fun b hb => by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [Nat.coprime_zero_left] at hb; omega
    · exact h
  refine ⟨1, b₂, b₃, le_rfl, by omega, hne _ hcop2, hb₂W, hne _ hcop3, Nat.mod_lt _ hW0,
    Nat.coprime_one_left W, hcop2, hcop3, ?_⟩
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [show 1 + b₂ + (N + W - 1 - b₂) = N + W * 1 by omega, Nat.add_mul_mod_self_left]

/-- **Window bookkeeping** (Step 1): for `j ∈ [1, H/W - 2]` the value `W j + B` with
`B = W ⌊ℓ/W⌋ + b`, `b < W`, lies in the window `(ℓ, ℓ + H)`. -/
theorem mem_window {W H ℓ b j : ℕ} (hb : b < W) (hj1 : 1 ≤ j) (hjM : j ≤ H / W - 2) :
    ℓ < W * j + (W * (ℓ / W) + b) ∧ W * j + (W * (ℓ / W) + b) < ℓ + H := by
  have h1 := Nat.div_add_mod ℓ W
  have h2 := Nat.mod_lt ℓ (show 0 < W by omega)
  have h3 := Nat.div_add_mod H W
  have h4 : W * j ≤ W * (H / W - 2) := Nat.mul_le_mul_left W hjM
  have h5 : W * (H / W - 2) = W * (H / W) - W * 2 := Nat.mul_sub W (H / W) 2
  have h6 : W * 1 ≤ W * j := Nat.mul_le_mul_left W hj1
  have h7 : W * 1 ≤ W * (H / W - 2) := h6.trans h4
  omega

/-- **Window bookkeeping** (Step 1): with `M = H/W - 2`, `B_i = W ⌊ℓ_i/W⌋ + b_i`,
`b_i < W`, `b₁ + b₂ + b₃ ≡ N (mod W)` and `ℓ₁ + ℓ₂ + ℓ₃ + ⌊3H/4⌋ = N`, `H ≥ 24 W + 4`, the
target `N = B₁ + B₂ + B₃ + W J` has a solution `J ∈ [M/2, M]`. -/
theorem exists_target_window {W N H ℓ₁ ℓ₂ ℓ₃ b₁ b₂ b₃ : ℕ} (hW : 1 ≤ W)
    (hH : 24 * W + 4 ≤ H) (hsum : ℓ₁ + ℓ₂ + ℓ₃ + 3 * H / 4 = N) (hb₁ : b₁ < W)
    (hb₂ : b₂ < W) (hb₃ : b₃ < W) (hbN : (b₁ + b₂ + b₃) % W = N % W) :
    ∃ J : ℕ, (W * (ℓ₁ / W) + b₁) + (W * (ℓ₂ / W) + b₂) + (W * (ℓ₃ / W) + b₃) + W * J = N ∧
      H / W - 2 ≤ 2 * J ∧ J ≤ H / W - 2 := by
  have e1 := Nat.div_add_mod ℓ₁ W
  have e2 := Nat.div_add_mod ℓ₂ W
  have e3 := Nat.div_add_mod ℓ₃ W
  have f1 := Nat.mod_lt ℓ₁ (show 0 < W by omega)
  have f2 := Nat.mod_lt ℓ₂ (show 0 < W by omega)
  have f3 := Nat.mod_lt ℓ₃ (show 0 < W by omega)
  have eH := Nat.div_add_mod H W
  have fH := Nat.mod_lt H (show 0 < W by omega)
  set S := (W * (ℓ₁ / W) + b₁) + (W * (ℓ₂ / W) + b₂) + (W * (ℓ₃ / W) + b₃) with hS
  have hSN : S ≤ N := by omega
  have hdvd : W ∣ N - S := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [← hbN, hS]
    simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  obtain ⟨J, hJ⟩ := hdvd
  have hM5 : W * (H / W - 2) = W * (H / W) - W * 2 := Nat.mul_sub W (H / W) 2
  refine ⟨J, by omega, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < W by omega)
    rw [show W * (2 * J) = 2 * (W * J) by ring]
    omega
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < W by omega)
    omega

/-- The primorial `w#` (`w ≥ 2`) is positive, even, squarefree and divisible by all primes
`p ≤ w`. -/
theorem primorial_facts {w : ℕ} (hw : 2 ≤ w) :
    1 ≤ primorial w ∧ 2 ∣ primorial w ∧ Squarefree (primorial w) ∧
      ∀ p : ℕ, p.Prime → p ≤ w → p ∣ primorial w :=
  ⟨primorial_pos w, (Nat.prime_two.dvd_primorial_iff).2 hw, squarefree_primorial w,
    fun _ hp hpw => hp.dvd_primorial_iff.2 hpw⟩

/-- Size facts of Step 1: for `M = H/W - 2` and `B = W ⌊ℓ/W⌋ + b` with `δN ≤ H ≤ c₀N ≤ ℓ ≤ N`
and `N` large, `M ≥ M₁`, `M ≤ B ≤ M²` and `W M / 2 ≤ B ≤ (4/δ + 1) W M`. -/
theorem window_sizes {W N H ℓ b M₁ M B : ℕ} {δ c₀ : ℝ} (hW : 2 ≤ W) (hδ : 0 < δ)
    (hH1 : δ * N ≤ H) (hH2 : (H : ℝ) ≤ c₀ * N) (hℓ1 : c₀ * N ≤ ℓ) (hℓ2 : ℓ ≤ N) (hb : b < W)
    (hb' : 6 * W ≤ δ * N) (hc : (W : ℝ) ≤ N) (hd : 8 * W ^ 2 ≤ δ ^ 2 * N)
    (he : 2 * W * M₁ ≤ δ * N) (hM : M = H / W - 2) (hB : B = W * (ℓ / W) + b) :
    M₁ ≤ M ∧ M ≤ B ∧ B ≤ M ^ 2 ∧ (1 / 2 : ℝ) * (W * M) ≤ B ∧
      (B : ℝ) ≤ (4 / δ + 1) * (W * M) := by
  have hW' : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hH6 : 6 * W ≤ H := by
    have : (6 * W : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have eH := Nat.div_add_mod H W
  have fH := Nat.mod_lt H (show 0 < W by omega)
  have e1 := Nat.div_add_mod ℓ W
  have f1 := Nat.mod_lt ℓ (show 0 < W by omega)
  have hM5 : W * (H / W - 2) = W * (H / W) - W * 2 := Nat.mul_sub W (H / W) 2
  have n1 : W * M ≤ H := by rw [hM]; omega
  have n2 : H < W * M + 3 * W := by
    rw [hM]
    have : 2 ≤ H / W := by
      by_contra h
      have : W * (H / W) ≤ W * 1 := Nat.mul_le_mul_left W (by omega)
      omega
    omega
  have n3 : ℓ < B + W := by rw [hB]; omega
  have n4 : B < ℓ + W := by rw [hB]; omega
  have r1 : (W : ℝ) * M ≤ H := by exact_mod_cast n1
  have r2 : (H : ℝ) < W * M + 3 * W := by exact_mod_cast n2
  have r3 : (ℓ : ℝ) < B + W := by exact_mod_cast n3
  have r4 : (B : ℝ) < ℓ + W := by exact_mod_cast n4
  have hNpos : (0 : ℝ) < N := by linarith
  have hℓN : (ℓ : ℝ) ≤ N := by exact_mod_cast hℓ2
  have hWM : δ * N / 2 ≤ W * M := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMWM : 2 * (M : ℝ) ≤ W * M := mul_le_mul_of_nonneg_right hW' hM0
  refine ⟨?_, ?_, ?_, by linarith, ?_⟩
  · have h1 : (W : ℝ) * (2 * M₁) ≤ W * (2 * M) := by nlinarith
    have h2 : (2 * M₁ : ℝ) ≤ 2 * M := le_of_mul_le_mul_left h1 (by linarith)
    exact_mod_cast (show (M₁ : ℝ) ≤ M by linarith)
  · exact_mod_cast (show (M : ℝ) ≤ B by linarith)
  · have h1 : δ * N ≤ 2 * (W * M) := by linarith
    have h2 : (δ * N) ^ 2 ≤ (2 * (W * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 8 * (W : ℝ) ^ 2 * N ≤ 4 * W ^ 2 * M ^ 2 := by
      have : 8 * (W : ℝ) ^ 2 * N ≤ δ ^ 2 * N * N := by nlinarith
      nlinarith
    have h4 : 2 * (N : ℝ) ≤ M ^ 2 := by
      have hW2 : (0 : ℝ) < 4 * W ^ 2 := by positivity
      nlinarith
    exact_mod_cast (show (B : ℝ) ≤ (M : ℝ) ^ 2 by linarith)
  · have h1 : (B : ℝ) ≤ 2 * N := by linarith
    have h2 : 2 * (N : ℝ) ≤ 4 / δ * (W * M) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    have h3 : (0 : ℝ) ≤ W * M := by positivity
    linarith

end TopComb.NumberTheory.ThreePrimeWindows
