module

public import TopComb.NumberTheory.ThreePrimeWindows.EPhase

/-!
# Finite Fourier analysis for the restriction estimate

Tools for the restriction estimate of Green–Tao (arXiv:math/0405581, Section 4) on `ℤ/4Mℤ`, with a
finite Fejér-type smoothing on `ℤ/L'ℤ` in place of a bump function and Poisson summation:

* `conj_ePhase`, `re_ePhase`, `normSq_sum_eq`: elementary facts on `e(x) = exp(2πix)`;
* `norm_sum_ePhase_ge`: `|Σ_{u<T} e(ux)| ≥ T/2` when `T ‖x‖ ≤ 1/6`;
* `norm_sum_range_trig_le`: for trigonometric polynomials with frequencies in `L'⁻¹ℤ`, the sum over
  `j < L'` of `|V(j)|² β(j)` sees only the frequency combinations divisible by `L'`;
* `sum_range_norm_sq_eq`: Parseval on `ℤ/Lℤ`;
* `NearInt x δ` (`x` within `δ` of an integer), `sum_sum_ite_dvd_le` (the Fejér kernel on `ℤ/L'ℤ`
  is supported near `0`) and `eq_of_nearInt_of_nearInt` (spacing of reduced fractions with
  denominators at most `Q`), `ite_nearInt_le` (`1[‖x‖ < 1/(6M)] ≤ (4/M²)|Σ_{u<M} e(ux)|²`);
* `sHat L S n = Σ_{γ ∈ S} e(nγ/L)`, the identity `sum_sum_sum_normSq_eq` (summing a Fejér sum over
  the residues `a mod q` detects `q ∣ u' - u`) and the Parseval bound `sum_sum_normSq_sHat_le`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 4.
-/

@[expose] public section

open Finset Real
open scoped ComplexConjugate

namespace TopComb.NumberTheory.ThreePrimeWindows.Restriction


private theorem two_pi_I_mul_eq (x : ℝ) :
    2 * π * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

/-- `conj e(x) = e(-x)`. -/
theorem conj_ePhase (x : ℝ) : conj (ePhase x) = ePhase (-x) := by
  unfold ePhase; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]

/-- `Re e(x) = cos(2πx)`. -/
theorem re_ePhase (x : ℝ) : (ePhase x).re = Real.cos (2 * π * x) := by
  unfold ePhase; rw [two_pi_I_mul_eq, Complex.exp_ofReal_mul_I_re]

/-- `|Σ_{u<T} e(ux)| ≥ T/2` when `x` lies within `1/(6T)` of an integer. -/
theorem norm_sum_ePhase_ge (T : ℕ) (x : ℝ) (k : ℤ) (h : T * |x - k| ≤ 1 / 6) :
    (T : ℝ) / 2 ≤ ‖∑ u ∈ range T, ePhase (u * x)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have hterm : ∀ u ∈ range T, (1 : ℝ) / 2 ≤ (ePhase (u * x)).re := by
    intro u hu
    have hu' : (u : ℝ) ≤ T := by exact_mod_cast (mem_range.1 hu).le
    have he : ePhase (u * x) = ePhase (u * (x - k)) := by
      rw [← ePhase_add_intCast (u * (x - k)) (u * k)]; congr 1; push_cast; ring
    rw [he, re_ePhase, ← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, Nat.abs_cast]
    have h1 : (u : ℝ) * |x - k| ≤ 1 / 6 :=
      le_trans (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)) h
    nlinarith [Real.pi_pos]
  calc (T : ℝ) / 2 = ∑ u ∈ range T, (1 : ℝ) / 2 := by simp; ring
    _ ≤ _ := sum_le_sum hterm

/-- `‖Σ z_i‖²` as a double sum. -/
theorem normSq_sum_eq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ((‖∑ i ∈ s, z i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ i' ∈ s, z i * conj (z i') := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]


/-- The norm of `L • 1_P` in `ℂ`. -/
theorem norm_ite_natCast (L : ℕ) (P : Prop) [Decidable P] :
    ‖(if P then (L : ℂ) else 0)‖ = L * (if P then 1 else 0) := by
  split_ifs <;> simp

/-- Bound for the sum over `j < L'` of a product of trigonometric polynomials with frequencies in
`L'⁻¹ ℤ`: only the frequency combinations divisible by `L'` survive. -/
theorem norm_sum_range_trig_le {ι κ : Type*} (L' : ℕ) (hL' : 0 < L') (P : Finset ι) (v : ι → ℂ)
    (n : ι → ℤ) (R : Finset κ) (w : κ → ℂ) (m : κ → ℤ) :
    ‖∑ j ∈ range L', (∑ p ∈ P, v p * ePhase ((j : ℝ) * n p / L')) *
        conj (∑ p ∈ P, v p * ePhase ((j : ℝ) * n p / L')) *
        (∑ s ∈ R, w s * ePhase ((j : ℝ) * m s / L'))‖ ≤
      L' * ∑ p ∈ P, ∑ p' ∈ P, ∑ s ∈ R, ‖v p‖ * ‖v p'‖ * ‖w s‖ *
        (if (L' : ℤ) ∣ n p - n p' + m s then 1 else 0) := by
  have hexp : ∀ j : ℕ, (∑ p ∈ P, v p * ePhase ((j : ℝ) * n p / L')) *
        conj (∑ p ∈ P, v p * ePhase ((j : ℝ) * n p / L')) *
        (∑ s ∈ R, w s * ePhase ((j : ℝ) * m s / L')) =
      ∑ p ∈ P, ∑ p' ∈ P, ∑ s ∈ R, v p * conj (v p') * w s *
        ePhase ((j : ℝ) * ((n p - n p' + m s : ℤ) : ℝ) / L') := by
    intro j
    rw [map_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, conj_ePhase]
    have : ((j : ℝ) * ((n p - n p' + m s : ℤ) : ℝ) / L') =
        (j : ℝ) * n p / L' + (-((j : ℝ) * n p' / L')) + (j : ℝ) * m s / L' := by
      push_cast; ring
    rw [this, ePhase_add, ePhase_add]; ring
  simp_rw [hexp]
  rw [sum_comm]
  refine le_trans (norm_sum_le _ _) ?_
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine le_trans (norm_sum_le _ _) ?_
  rw [mul_sum]
  refine sum_le_sum fun p' _ => ?_
  rw [sum_comm]
  refine le_trans (norm_sum_le _ _) ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum, sum_range_ePhase L' hL', norm_mul, norm_ite_natCast, norm_mul, norm_mul,
    Complex.norm_conj]
  have : 0 ≤ ‖v p‖ * ‖v p'‖ * ‖w s‖ := by positivity
  nlinarith [show (0 : ℝ) ≤ if (L' : ℤ) ∣ n p - n p' + m s then 1 else 0 by split_ifs <;> norm_num]

/-- Parseval on `ℤ/Lℤ` for frequencies in `[0, L)`. -/
theorem sum_range_norm_sq_eq (L : ℕ) (hL : 0 < L) (U : Finset ℕ) (hU : U ⊆ range L)
    (c : ℕ → ℂ) :
    ∑ j ∈ range L, ‖∑ u ∈ U, c u * ePhase (-((j : ℝ) * u / L))‖ ^ 2 =
      L * ∑ u ∈ U, ‖c u‖ ^ 2 := by
  have h1 : ∀ j : ℕ, ((‖∑ u ∈ U, c u * ePhase (-((j : ℝ) * u / L))‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ U, ∑ u' ∈ U, c u * conj (c u') * ePhase ((j : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / L) := by
    intro j
    rw [normSq_sum_eq]
    refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_
    rw [map_mul, conj_ePhase]
    have : (j : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / L =
        -((j : ℝ) * u / L) + -(-((j : ℝ) * u' / L)) := by
      push_cast; ring
    rw [this, ePhase_add]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, sum_congr rfl fun j _ => h1 j, sum_comm, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_natCast, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl fun u' _ => by rw [sum_range_ePhase L hL ((u' : ℤ) - u)]]
  have hdvd : ∀ u' ∈ U, ((L : ℤ) ∣ (u' : ℤ) - u ↔ u' = u) := by
    intro u' hu'
    have a := mem_range.1 (hU hu); have b := mem_range.1 (hU hu')
    constructor
    · intro h
      have := Int.emod_emod_of_dvd (u' : ℤ) (dvd_refl (L : ℤ))
      have h2 : (u' : ℤ) % L = (u : ℤ) % L := Int.emod_eq_emod_iff_emod_sub_eq_zero.2
        (Int.emod_eq_zero_of_dvd h)
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a)] at h2
      exact_mod_cast h2
    · rintro rfl; simp
  rw [sum_congr rfl fun u' hu' => by rw [if_congr (hdvd u' hu') rfl rfl]]
  simp only [mul_ite, mul_zero, sum_ite_eq', hu, ite_true]
  rw [Complex.mul_conj', Complex.ofReal_pow]; ring


/-- `x` lies within distance `< δ` of an integer. -/
def NearInt (x δ : ℝ) : Prop := ∃ k : ℤ, |x - k| < δ

open Classical in
/-- Pairs `u, u' < J₁` with `L' ∣ u - u' + n`: at most `J₁` of them, and none unless `n/L'` is
within `J₁/L'` of an integer. -/
theorem sum_sum_ite_dvd_le (L' J₁ : ℕ) (hL' : 0 < L') (hJ : J₁ ≤ L') (n : ℤ) :
    ∑ u ∈ range J₁, ∑ u' ∈ range J₁, (if (L' : ℤ) ∣ (u : ℤ) - u' + n then (1 : ℝ) else 0) ≤
      J₁ * (if NearInt ((n : ℝ) / L') ((J₁ : ℝ) / L') then 1 else 0) := by
  have hL'r : (0 : ℝ) < L' := by exact_mod_cast hL'
  by_cases hN : NearInt ((n : ℝ) / L') ((J₁ : ℝ) / L')
  · simp only [hN, ↓reduceIte, mul_one]
    have : ∀ u ∈ range J₁, ∑ u' ∈ range J₁,
        (if (L' : ℤ) ∣ (u : ℤ) - u' + n then (1 : ℝ) else 0) ≤ 1 := by
      intro u _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hc : ((range J₁).filter (fun u' : ℕ => (L' : ℤ) ∣ (u : ℤ) - u' + n)).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        rw [mem_filter, mem_range] at ha hb
        have hd : (L' : ℤ) ∣ (b : ℤ) - a := by
          have e : (b : ℤ) - a = ((u : ℤ) - a + n) - ((u : ℤ) - b + n) := by ring
          rw [e]; exact dvd_sub ha.2 hb.2
        have h2 : (b : ℤ) % L' = (a : ℤ) % L' := Int.emod_eq_emod_iff_emod_sub_eq_zero.2
          (Int.emod_eq_zero_of_dvd hd)
        rw [Int.emod_eq_of_lt (by positivity) (by omega),
          Int.emod_eq_of_lt (by positivity) (by omega)] at h2
        exact_mod_cast h2.symm
      exact_mod_cast hc
    calc _ ≤ ∑ u ∈ range J₁, (1 : ℝ) := sum_le_sum this
      _ = J₁ := by simp
  · simp only [hN, ↓reduceIte, mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun u hu => sum_eq_zero fun u' hu' => ?_
    rw [ite_eq_right_iff]
    rintro ⟨t, ht⟩
    exfalso; apply hN
    refine ⟨t, ?_⟩
    have hu1 := mem_range.1 hu; have hu2 := mem_range.1 hu'
    have he : (n : ℝ) / L' - t = -(((u : ℝ) - u') / L') := by
      have : ((u : ℤ) - u' + n : ℤ) = (L' : ℤ) * t := ht
      have : (n : ℝ) = L' * t - u + u' := by
        have := congrArg (fun z : ℤ => (z : ℝ)) this; push_cast at this; linarith
      rw [this]; field_simp; ring
    rw [he, abs_neg, abs_div, abs_of_pos hL'r, div_lt_div_iff_of_pos_right hL'r, abs_lt]
    constructor <;> [skip; skip] <;>
      · have : (u : ℝ) < J₁ := by exact_mod_cast hu1
        have : (u' : ℝ) < J₁ := by exact_mod_cast hu2
        have : (0 : ℝ) ≤ u := by positivity
        have : (0 : ℝ) ≤ u' := by positivity
        linarith

/-- Spacing of reduced fractions with denominators at most `Q`: no two distinct ones are within
`2δ` of each other modulo `1` when `2 δ Q² ≤ 1`. -/
theorem eq_of_nearInt_of_nearInt {Q : ℕ} {δ : ℝ} (hδ : 2 * δ * (Q : ℝ) ^ 2 ≤ 1) (x : ℝ)
    {q q' a a' : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hq' : 1 ≤ q') (hqQ' : q' ≤ Q)
    (ha : a.Coprime q) (ha' : a'.Coprime q') (haq : a < q) (haq' : a' < q')
    (h₁ : NearInt (x - a / q) δ) (h₂ : NearInt (x - a' / q') δ) : q = q' ∧ a = a' := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  set D : ℤ := (a' : ℤ) * q - a * q' - (k₁ - k₂) * q * q' with hD
  have hDr : (D : ℝ) = (q : ℝ) * q' * ((a' : ℝ) / q' - a / q - (k₁ - k₂)) := by
    rw [hD]; push_cast; field_simp
  have hlt : |(D : ℝ)| < 1 := by
    rw [hDr, abs_mul, abs_of_pos (by positivity)]
    have h3 : |(a' : ℝ) / q' - a / q - (k₁ - k₂)| < 2 * δ := by
      have : (a' : ℝ) / q' - a / q - (k₁ - k₂) = (x - a / q - k₁) - (x - a' / q' - k₂) := by ring
      rw [this]; exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have hqq : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
      have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
      have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
      nlinarith
    have hδ0 : 0 < δ := by
      have := abs_nonneg ((a' : ℝ) / q' - a / q - (k₁ - k₂)); linarith
    calc (q : ℝ) * q' * |(a' : ℝ) / q' - a / q - (k₁ - k₂)| < (q : ℝ) * q' * (2 * δ) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
      _ ≤ (Q : ℝ) ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_right hqq (by positivity)
      _ ≤ 1 := by linarith
  have hD0 : D = 0 := by
    have : |D| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.1 this
  have hrel : (a : ℤ) * q' = q * (a' - (k₁ - k₂) * q') := by
    have := hD0; rw [hD] at this; linear_combination -this
  have hrel' : (a' : ℤ) * q = q' * (a + (k₁ - k₂) * q) := by
    have := hD0; rw [hD] at this; linear_combination this
  have hqq' : q ∣ q' := by
    have h1 : (q : ℤ) ∣ ((q' * a : ℕ) : ℤ) := ⟨_, by push_cast; rw [mul_comm]; exact hrel⟩
    exact ha.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 h1)
  have hq'q : q' ∣ q := by
    have h1 : (q' : ℤ) ∣ ((q * a' : ℕ) : ℤ) := ⟨_, by push_cast; rw [mul_comm]; exact hrel'⟩
    exact ha'.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 h1)
  have hqe : q = q' := Nat.dvd_antisymm hqq' hq'q
  refine ⟨hqe, ?_⟩
  subst hqe
  have hk : ((a' : ℤ) - a) = (k₁ - k₂) * q := by
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    apply mul_right_cancel₀ hq0
    have := hD0; rw [hD] at this; linear_combination this
  have ha1 : (a : ℤ) < q := by exact_mod_cast haq
  have ha2 : (a' : ℤ) < q := by exact_mod_cast haq'
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  rcases lt_trichotomy (k₁ - k₂) 0 with h | h | h
  · have : (k₁ - k₂) * q ≤ -q := by nlinarith
    omega
  · rw [h, zero_mul] at hk; omega
  · have : (k₁ - k₂) * q ≥ q := by nlinarith
    omega

/-- Exchange of two pairs of nested sums. -/
theorem sum4_comm {α β γ δ E : Type*} [AddCommMonoid E] (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → E) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d
      = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, f a b c d := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := sum_congr rfl fun _ _ => sum_comm

/-- `Ŝ(n) = Σ_{γ ∈ S} e(nγ/L)`. -/
noncomputable def sHat (L : ℕ) (S : Finset ℕ) (n : ℤ) : ℂ := ∑ γ ∈ S, ePhase ((n : ℝ) * γ / L)

theorem sum_sum_sum_normSq_eq (L M q : ℕ) (hq : 0 < q) (S : Finset ℕ) :
    ∑ γ ∈ S, ∑ γ' ∈ S, ∑ a ∈ range q,
        ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / L - a / q))‖ ^ 2 =
      q * ∑ u ∈ range M, ∑ u' ∈ range M,
        (if (q : ℤ) ∣ (u' : ℤ) - u then (1 : ℝ) else 0) * ‖sHat L S ((u' : ℤ) - u)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, normSq_sum_eq,
    sHat]
  have hterm : ∀ γ γ' a u u' : ℕ,
      ePhase (u * (((γ' : ℝ) - γ) / L - a / q)) *
          conj (ePhase (u' * (((γ' : ℝ) - γ) / L - a / q))) =
        ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ / L) *
            conj (ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ' / L)) *
          ePhase ((a : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / q) := by
    intro γ γ' a u u'
    rw [conj_ePhase, conj_ePhase, ← ePhase_add, ← ePhase_add, ← ePhase_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  -- move the sum over `a` innermost
  have h1 : ∀ γ γ' : ℕ, ∑ a ∈ range q, ∑ u ∈ range M, ∑ u' ∈ range M,
      ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ / L) *
            conj (ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ' / L)) *
          ePhase ((a : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / q) =
      ∑ u ∈ range M, ∑ u' ∈ range M,
        ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ / L) *
            conj (ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ' / L)) *
          (if (q : ℤ) ∣ (u' : ℤ) - u then (q : ℂ) else 0) := by
    intro γ γ'
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    rw [← mul_sum, sum_range_ePhase q hq]
  simp_rw [h1]
  rw [sum4_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u' _ => ?_
  split_ifs <;> simp [mul_sum, mul_comm]

/-- `Σ_{u, u' < M} ‖Ŝ(u' - u)‖² ≤ L M |S|` for `S ⊆ [0, L)` and `M ≤ L` (Parseval). -/
theorem sum_sum_normSq_sHat_le (L M : ℕ) (hL : 0 < L) (hML : M ≤ L) (S : Finset ℕ)
    (hS : S ⊆ range L) :
    ∑ u ∈ range M, ∑ u' ∈ range M, ‖sHat L S ((u' : ℤ) - u)‖ ^ 2 ≤ L * M * S.card := by
  have hid : ∑ u ∈ range M, ∑ u' ∈ range M, ‖sHat L S ((u' : ℤ) - u)‖ ^ 2 =
      ∑ γ ∈ S, ∑ γ' ∈ S, ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / L))‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, normSq_sum_eq, sHat]
    rw [sum4_comm]
    refine sum_congr rfl fun γ _ => sum_congr rfl fun γ' _ => sum_congr rfl fun u _ =>
      sum_congr rfl fun u' _ => ?_
    rw [conj_ePhase, conj_ePhase, ← ePhase_add, ← ePhase_add]
    congr 1; push_cast; ring
  rw [hid]
  have hγ : ∀ γ ∈ S, ∑ γ' ∈ S, ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / L))‖ ^ 2 ≤
      L * M := by
    intro γ _
    have hrw : ∀ γ' : ℕ, ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / L))‖ =
        ‖∑ u ∈ range M, ePhase ((u : ℝ) * γ / L) * ePhase (-((γ' : ℝ) * u / L))‖ := by
      intro γ'
      rw [← Complex.norm_conj, map_sum]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [conj_ePhase, ← ePhase_add]; congr 1; ring
    simp_rw [hrw]
    calc _ ≤ ∑ γ' ∈ range L,
          ‖∑ u ∈ range M, ePhase ((u : ℝ) * γ / L) * ePhase (-((γ' : ℝ) * u / L))‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
      _ = L * ∑ u ∈ range M, ‖ePhase ((u : ℝ) * γ / L)‖ ^ 2 :=
          sum_range_norm_sq_eq L hL (range M) (range_subset_range.2 hML) _
      _ = L * M := by simp [norm_ePhase]
  calc _ ≤ ∑ γ ∈ S, (L : ℝ) * M := sum_le_sum hγ
    _ = L * M * S.card := by rw [sum_const, nsmul_eq_mul]; ring

open Classical in
/-- `1[x is within 1/(6M) of ℤ] ≤ (4/M²) ‖Σ_{u<M} e(ux)‖²`. -/
theorem ite_nearInt_le (M : ℕ) (hM : 1 ≤ M) (x : ℝ) :
    (if NearInt x (1 / (6 * M)) then (1 : ℝ) else 0) ≤
      4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * x)‖ ^ 2 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : (M : ℝ) * |x - k| ≤ 1 / 6 := by
      rw [lt_div_iff₀ (by positivity)] at hk; linarith
    have h2 := norm_sum_ePhase_ge M x k h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · positivity

end TopComb.NumberTheory.ThreePrimeWindows.Restriction
