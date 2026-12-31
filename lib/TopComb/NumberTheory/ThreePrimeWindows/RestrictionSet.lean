module

public import TopComb.NumberTheory.ThreePrimeWindows.RestrictionFourier
public import TopComb.NumberTheory.ThreePrimeWindows.RestrictionDivisor

/-!
# The set version of the restriction estimate

For a nonnegative weight `β` on `ℕ` with a finite Fourier expansion
`β(j) = Σ_{q ≤ Q} Σ_{a ∈ (ℤ/q)^*} c(q, a) e(-aj/q)` (valid for every `j`), with `Q² ≤ M`,
`|c(q, a)| ≤ C₀ q^{1/100}/q` and `β ≤ M^{1/20}` on `[1, M]`,
`sum_normSq_mul_le_of_expansion` proves, for `S ⊆ [0, 4M)` and `|c_γ| ≤ 1` on `S`,
`Σ_{j ≤ M} |Σ_{γ ∈ S} c_γ e(-jγ/4M)|² β(j) ≤ C₁ M |S|^{11/10}` with `C₁` depending only on `C₀`.

This is the core of Green–Tao, Prop. 4.2 (arXiv:math/0405581, Section 4), in the finite form chosen
in the blueprint of this project: for `|S|² > M` Parseval and the pointwise bound suffice; for
`|S|² ≤ M` the sum over `j ≤ M` is smoothed by the finite Fejér kernel
`|Σ_{u < J₁} e(uj/L')|²` on `ℤ/L'ℤ`, `L' = 24 M Q!`, `J₁ = 4 Q!`
(`sum_normSq_mul_le_smoothing`), which reduces the problem to counting pairs `γ, γ'` with
`(γ' - γ)/(4M)` within `1/(6M)` of a fraction `a/q`; large `q` are handled by the spacing of
fractions, small `q` by a second Fejér kernel, the moments of `d_K(n) = #{q ≤ K : q ∣ n}` and
Parseval (`sum_nearInt_le`).

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 4.
-/

@[expose] public section

open Finset Real
open scoped ComplexConjugate

namespace TopComb.NumberTheory.ThreePrimeWindows.Restriction

open Classical in
/-- The finite Fejér smoothing (BLUEPRINT §NT4 (c), small `S`): the weighted `ℓ²` mass of an
exponential sum against a nonnegative weight with a finite Fourier expansion of level `Q` is
controlled by the pairs `γ, γ'` with `(γ' - γ)/(4M)` within `1/(6M)` of a fraction `a/q`. -/
theorem sum_normSq_mul_le_smoothing (M Q : ℕ) (hM : 1 ≤ M) (β : ℕ → ℝ)
    (cf : ℕ → ℕ → ℂ) (hβ0 : ∀ j, 0 ≤ β j)
    (hβexp : ∀ j : ℕ, (β j : ℂ) = ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
      cf q a * ePhase (-((a : ℝ) * j / q)))
    (S : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ γ ∈ S, ‖c γ‖ ≤ 1) :
    ∑ j ∈ Icc 1 M, ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 * β j ≤
      24 * M * ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        ‖cf q a‖ * (if NearInt (((γ' : ℝ) - γ) / (4 * M) - a / q) (1 / (6 * M)) then 1 else 0) := by
  set F := Q.factorial with hF
  have hF0 : 0 < F := Nat.factorial_pos Q
  set L' := 24 * M * F with hL'
  set J₁ := 4 * F with hJ₁
  have hL'0 : 0 < L' := by positivity
  have hJL : J₁ ≤ L' := by rw [hL', hJ₁]; nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF0
  have hL'r : (L' : ℝ) = 24 * M * F := by rw [hL']; push_cast; ring
  have hJ₁r : (J₁ : ℝ) = 4 * F := by rw [hJ₁]; push_cast; ring
  set R := (Icc 1 Q).sigma fun q => (range q).filter (·.Coprime q) with hR
  have hRdvd : ∀ s ∈ R, s.1 ∣ L' := by
    intro s hs
    rw [hR, mem_sigma, mem_Icc] at hs
    exact Dvd.dvd.mul_left (Nat.dvd_factorial hs.1.1 hs.1.2) _
  have hRpos : ∀ s ∈ R, 0 < s.1 := by
    intro s hs; rw [hR, mem_sigma, mem_Icc] at hs; omega
  -- the trigonometric polynomials
  let n : ℕ × ℕ → ℤ := fun p => (p.2 : ℤ) - p.1 * (6 * F)
  let m : (Σ _ : ℕ, ℕ) → ℤ := fun s => -((s.2 : ℤ) * ((L' / s.1 : ℕ) : ℤ))
  let T : ℕ → ℂ := fun j => ∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))
  let Fe : ℕ → ℂ := fun j => ∑ u ∈ range J₁, ePhase (u * ((j : ℝ) / L'))
  have hV : ∀ j : ℕ, Fe j * T j =
      ∑ p ∈ S ×ˢ range J₁, c p.1 * ePhase ((j : ℝ) * n p / L') := by
    intro j
    simp only [Fe, T, sum_mul_sum, sum_product, n]
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => sum_congr rfl fun u _ => ?_
    rw [mul_left_comm, ← ePhase_add]
    congr 2
    push_cast
    rw [hL'r]; field_simp; ring
  have hB : ∀ j : ℕ, (β j : ℂ) = ∑ s ∈ R, cf s.1 s.2 * ePhase ((j : ℝ) * m s / L') := by
    intro j
    rw [hβexp j, hR, sum_sigma]
    refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
    have hqd : q ∣ L' := hRdvd ⟨q, a⟩ (by rw [hR, mem_sigma]; exact ⟨hq, by assumption⟩)
    have hq0 : (0 : ℝ) < q := by have := (mem_Icc.1 hq).1; exact_mod_cast this
    have hc' : (((L' / q : ℕ) : ℤ) : ℝ) = (L' : ℝ) / q := by
      rw [Int.cast_natCast, Nat.cast_div hqd (by positivity)]
    congr 2
    simp only [m]
    rw [Int.cast_neg, Int.cast_mul, hc', Int.cast_natCast]
    field_simp
  -- (i) the smoothing weight is at least `J₁²/4` on `[1, M]`
  have hFe : ∀ j ∈ Icc 1 M, (J₁ : ℝ) / 2 ≤ ‖Fe j‖ := by
    intro j hj
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast (mem_Icc.1 hj).2
    apply norm_sum_ePhase_ge J₁ ((j : ℝ) / L') 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity), hJ₁r, hL'r]
    rw [show (4 : ℝ) * F * (j / (24 * M * F)) = j / (6 * M) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hJ₁0 : (0 : ℝ) < J₁ := by rw [hJ₁r]; positivity
  have h1 : ∀ j ∈ Icc 1 M, ‖T j‖ ^ 2 * β j ≤ 4 / (J₁ : ℝ) ^ 2 * (‖Fe j * T j‖ ^ 2 * β j) := by
    intro j hj
    have := hFe j hj
    rw [norm_mul, mul_pow, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hβ0 j)
    have h2 : (J₁ : ℝ) ^ 2 / 4 ≤ ‖Fe j‖ ^ 2 := by nlinarith
    rw [show 4 / (J₁ : ℝ) ^ 2 * ‖Fe j‖ ^ 2 * ‖T j‖ ^ 2 =
      (4 / (J₁ : ℝ) ^ 2 * ‖Fe j‖ ^ 2) * ‖T j‖ ^ 2 by ring]
    have h3 : 1 ≤ 4 / (J₁ : ℝ) ^ 2 * ‖Fe j‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg ‖T j‖]
  -- (ii), (iii) extend to a full period and expand
  have hsub : Icc 1 M ⊆ range L' := by
    intro j hj; rw [mem_range]; have := (mem_Icc.1 hj).2
    rw [hL']; nlinarith
  have h2 : ∑ j ∈ Icc 1 M, ‖Fe j * T j‖ ^ 2 * β j ≤
      ∑ j ∈ range L', ‖Fe j * T j‖ ^ 2 * β j :=
    sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => mul_nonneg (by positivity) (hβ0 j)
  have h3 : ∑ j ∈ range L', ‖Fe j * T j‖ ^ 2 * β j =
      ‖∑ j ∈ range L', (∑ p ∈ S ×ˢ range J₁, c p.1 * ePhase ((j : ℝ) * n p / L')) *
        conj (∑ p ∈ S ×ˢ range J₁, c p.1 * ePhase ((j : ℝ) * n p / L')) *
        (∑ s ∈ R, cf s.1 s.2 * ePhase ((j : ℝ) * m s / L'))‖ := by
    have hnn : 0 ≤ ∑ j ∈ range L', ‖Fe j * T j‖ ^ 2 * β j :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (hβ0 j)
    conv_lhs => rw [← Complex.norm_of_nonneg hnn]
    congr 1
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hV j, hB j]
  -- (iv), (v)
  have h4 := norm_sum_range_trig_le L' hL'0 (S ×ˢ range J₁) (fun p => c p.1) n R
    (fun s => cf s.1 s.2) m
  set N : ℕ → ℕ → (Σ _ : ℕ, ℕ) → ℤ := fun γ γ' s => (γ' : ℤ) * (6 * F) - γ * (6 * F) + m s
    with hN
  have hNI : ∀ γ γ' : ℕ, ∀ s ∈ R,
      NearInt ((N γ γ' s : ℝ) / L') ((J₁ : ℝ) / L') ↔
        NearInt (((γ' : ℝ) - γ) / (4 * M) - s.2 / s.1) (1 / (6 * M)) := by
    intro γ γ' s hs
    have hqd := hRdvd s hs
    have hq0 : (0 : ℝ) < s.1 := by exact_mod_cast hRpos s hs
    have e1 : (N γ γ' s : ℝ) / L' = ((γ' : ℝ) - γ) / (4 * M) - s.2 / s.1 := by
      simp only [hN, m, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
        Int.cast_natCast, Int.cast_ofNat]
      rw [Nat.cast_div hqd (by positivity), hL'r]; field_simp; ring
    have e2 : (J₁ : ℝ) / L' = 1 / (6 * M) := by
      rw [hJ₁r, hL'r]; field_simp; ring
    rw [e1, e2]
  have h5 : ∑ p ∈ S ×ˢ range J₁, ∑ p' ∈ S ×ˢ range J₁, ∑ s ∈ R,
      ‖c p.1‖ * ‖c p'.1‖ * ‖cf s.1 s.2‖ * (if (L' : ℤ) ∣ n p - n p' + m s then 1 else 0) ≤
      ∑ γ ∈ S, ∑ γ' ∈ S, ∑ s ∈ R, ‖cf s.1 s.2‖ *
        (J₁ * (if NearInt (((γ' : ℝ) - γ) / (4 * M) - s.2 / s.1) (1 / (6 * M)) then 1 else 0)) := by
    calc _ ≤ ∑ p ∈ S ×ˢ range J₁, ∑ p' ∈ S ×ˢ range J₁, ∑ s ∈ R,
          ‖cf s.1 s.2‖ * (if (L' : ℤ) ∣ n p - n p' + m s then (1 : ℝ) else 0) := by
          refine sum_le_sum fun p hp => sum_le_sum fun p' hp' => sum_le_sum fun s _ => ?_
          have := hc p.1 (mem_product.1 hp).1
          have := hc p'.1 (mem_product.1 hp').1
          have h0 : (0 : ℝ) ≤ if (L' : ℤ) ∣ n p - n p' + m s then 1 else 0 := by
            split_ifs <;> norm_num
          have : ‖c p.1‖ * ‖c p'.1‖ ≤ 1 := by
            nlinarith [norm_nonneg (c p.1), norm_nonneg (c p'.1)]
          calc ‖c p.1‖ * ‖c p'.1‖ * ‖cf s.1 s.2‖ *
                (if (L' : ℤ) ∣ n p - n p' + m s then (1 : ℝ) else 0) =
              (‖c p.1‖ * ‖c p'.1‖) * (‖cf s.1 s.2‖ *
                (if (L' : ℤ) ∣ n p - n p' + m s then (1 : ℝ) else 0)) := by ring
            _ ≤ 1 * (‖cf s.1 s.2‖ * (if (L' : ℤ) ∣ n p - n p' + m s then (1 : ℝ) else 0)) :=
              mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg _) h0)
            _ = _ := one_mul _
      _ = ∑ γ ∈ S, ∑ γ' ∈ S, ∑ s ∈ R, ‖cf s.1 s.2‖ * ∑ u ∈ range J₁, ∑ u' ∈ range J₁,
          (if (L' : ℤ) ∣ (u : ℤ) - u' + N γ γ' s then (1 : ℝ) else 0) := by
          rw [sum_product]
          refine sum_congr rfl fun γ _ => ?_
          simp_rw [sum_product]
          rw [sum_comm]
          refine sum_congr rfl fun γ' _ => ?_
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          refine sum_congr rfl fun s _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u' _ => ?_
          congr 3
          simp only [n, hN]; ring
      _ ≤ _ := by
          refine sum_le_sum fun γ _ => sum_le_sum fun γ' _ => sum_le_sum fun s hs => ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (sum_sum_ite_dvd_le L' J₁ hL'0 hJL (N γ γ' s)).trans (le_of_eq ?_)
          rw [if_congr (hNI γ γ' s hs) rfl rfl]
  have h6 : ∑ γ ∈ S, ∑ γ' ∈ S, ∑ s ∈ R, ‖cf s.1 s.2‖ *
        (J₁ * (if NearInt (((γ' : ℝ) - γ) / (4 * M) - s.2 / s.1) (1 / (6 * M)) then 1 else 0)) =
      J₁ * ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        ‖cf q a‖ * (if NearInt (((γ' : ℝ) - γ) / (4 * M) - a / q) (1 / (6 * M)) then 1 else 0) := by
    simp only [mul_sum, hR, sum_sigma]
    refine sum_congr rfl fun γ _ => sum_congr rfl fun γ' _ => sum_congr rfl fun q _ =>
      sum_congr rfl fun a _ => by ring
  calc ∑ j ∈ Icc 1 M, ‖T j‖ ^ 2 * β j
      ≤ ∑ j ∈ Icc 1 M, 4 / (J₁ : ℝ) ^ 2 * (‖Fe j * T j‖ ^ 2 * β j) := sum_le_sum h1
    _ = 4 / (J₁ : ℝ) ^ 2 * ∑ j ∈ Icc 1 M, ‖Fe j * T j‖ ^ 2 * β j := by rw [mul_sum]
    _ ≤ 4 / (J₁ : ℝ) ^ 2 * (L' * (J₁ * ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 Q,
        ∑ a ∈ (range q).filter (·.Coprime q), ‖cf q a‖ *
          (if NearInt (((γ' : ℝ) - γ) / (4 * M) - a / q) (1 / (6 * M)) then 1 else 0))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← h6]
        refine h2.trans (h3 ▸ h4.trans ?_)
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by
        rw [hL'r, hJ₁r]; field_simp

open Classical in
/-- At most one reduced fraction `a/q`, `q ≤ Q`, lies within `1/(6M)` of `y` modulo `1` when
`Q² ≤ M`. -/
theorem sum_sum_ite_nearInt_le_one (M Q : ℕ) (hM : 1 ≤ M) (hQM : Q ^ 2 ≤ M) (y : ℝ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
      (if NearInt (y - a / q) (1 / (6 * M)) then (1 : ℝ) else 0) ≤ 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hδ : 2 * (1 / (6 * (M : ℝ))) * (Q : ℝ) ^ 2 ≤ 1 := by
    have : ((Q ^ 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast hQM
    push_cast at this
    rw [show 2 * (1 / (6 * (M : ℝ))) * (Q : ℝ) ^ 2 = (Q : ℝ) ^ 2 / (3 * M) by field_simp; ring,
      div_le_one (by positivity)]
    linarith
  rw [← sum_sigma (f := fun s : (Σ _ : ℕ, ℕ) =>
    if NearInt (y - s.2 / s.1) (1 / (6 * M)) then (1 : ℝ) else 0), ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
  have : (((Icc 1 Q).sigma fun q => (range q).filter (·.Coprime q)).filter
      fun s : (Σ _ : ℕ, ℕ) => NearInt (y - s.2 / s.1) (1 / (6 * M))).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨q, a⟩ h1 ⟨q', a'⟩ h2
    simp only [mem_filter, mem_sigma, mem_Icc, mem_range] at h1 h2
    obtain ⟨hqq, haa⟩ := eq_of_nearInt_of_nearInt hδ y h1.1.1.1 h1.1.1.2 h2.1.1.1 h2.1.1.2
      h1.1.2.2 h2.1.2.2 h1.1.2.1 h2.1.2.1 h1.2 h2.2
    subst hqq; subst haa; rfl
  exact_mod_cast this

/-- `q^{1/100}/q` is decreasing. -/
theorem rpow_div_le_rpow_div {K q : ℝ} (hK : 0 < K) (hKq : K ≤ q) :
    q ^ (1 / 100 : ℝ) / q ≤ K ^ (1 / 100 : ℝ) / K := by
  have hq : 0 < q := hK.trans_le hKq
  have e : ∀ x : ℝ, 0 < x → x = x ^ (1 / 100 : ℝ) * x ^ (99 / 100 : ℝ) := by
    intro x hx; rw [← Real.rpow_add hx]; norm_num
  rw [div_le_div_iff₀ hq hK]
  have h99 : K ^ (99 / 100 : ℝ) ≤ q ^ (99 / 100 : ℝ) :=
    Real.rpow_le_rpow hK.le hKq (by norm_num)
  conv_lhs => rw [e K hK]
  conv_rhs => rw [e q hq]
  have : 0 ≤ q ^ (1 / 100 : ℝ) * K ^ (1 / 100 : ℝ) := by positivity
  nlinarith


open Classical in
/-- Split of the near-coincidence count for one pair `γ, γ'` into small moduli `q ≤ K` (bounded
by a Fejér sum) and large moduli `q > K` (at most one fraction, by spacing). -/
theorem sum_ite_nearInt_split (C₀ σ : ℝ) (hC₀ : 0 ≤ C₀) (hσ : 0 ≤ σ) (M Q K : ℕ) (hM : 1 ≤ M)
    (hQM : Q ^ 2 ≤ M) (hK : 1 ≤ K) (cf : ℕ → ℕ → ℂ)
    (hsmall : ∀ q ∈ Icc 1 K, ∀ a, ‖cf q a‖ ≤ C₀ * σ / q)
    (hlarge : ∀ q a, K < q → ‖cf q a‖ ≤ C₀ * σ / K) (y : ℝ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
      ‖cf q a‖ * (if NearInt (y - a / q) (1 / (6 * M)) then 1 else 0) ≤
      C₀ * σ / K + ∑ q ∈ Icc 1 K, ∑ a ∈ range q,
        C₀ * σ / q * (4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * (y - a / q))‖ ^ 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set X : ℕ → ℕ → ℝ := fun q a =>
    C₀ * σ / q * (4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * (y - a / q))‖ ^ 2) with hX
  set I : ℕ → ℕ → ℝ := fun q a =>
    if NearInt (y - a / q) (1 / (6 * M)) then 1 else 0 with hI
  have hI0 : ∀ q a, 0 ≤ I q a := fun q a => by simp only [hI]; split_ifs <;> norm_num
  have hX0 : ∀ q a, 0 ≤ X q a := fun q a => by simp only [hX]; positivity
  have hterm : ∀ q ∈ Icc 1 Q, ∀ a, ‖cf q a‖ * I q a ≤
      (if q ≤ K then X q a else 0) + (if q ≤ K then 0 else C₀ * σ / K * I q a) := by
    intro q hq a
    have hq1 := (mem_Icc.1 hq).1
    split_ifs with hqK
    · rw [add_zero]
      have h1 := hsmall q (mem_Icc.2 ⟨hq1, hqK⟩) a
      have h2 : I q a ≤ 4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * (y - a / q))‖ ^ 2 :=
        ite_nearInt_le M hM (y - a / q)
      exact mul_le_mul h1 h2 (hI0 q a) (by positivity)
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (hlarge q a (by omega)) (hI0 q a)
  have hB : ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
      (if q ≤ K then 0 else C₀ * σ / K * I q a) ≤ C₀ * σ / K := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), C₀ * σ / K * I q a :=
          sum_le_sum fun q _ => sum_le_sum fun a _ => by
            split_ifs
            · exact mul_nonneg (by positivity) (hI0 q a)
            · exact le_rfl
      _ = C₀ * σ / K * ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), I q a := by
          simp only [mul_sum]
      _ ≤ C₀ * σ / K * 1 :=
          mul_le_mul_of_nonneg_left (sum_sum_ite_nearInt_le_one M Q hM hQM y) (by positivity)
      _ = C₀ * σ / K := mul_one _
  have hA : ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
      (if q ≤ K then X q a else 0) ≤ ∑ q ∈ Icc 1 K, ∑ a ∈ range q, X q a := by
    calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (· ≤ K), ∑ a ∈ range q, X q a := by
          rw [sum_filter]
          refine sum_le_sum fun q _ => ?_
          split_ifs
          · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hX0 q a
          · simp
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
            sum_nonneg fun a _ => hX0 q a
          intro q hq
          simp only [mem_filter, mem_Icc] at hq ⊢
          omega
  calc _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        ((if q ≤ K then X q a else 0) + (if q ≤ K then 0 else C₀ * σ / K * I q a)) :=
        sum_le_sum fun q hq => sum_le_sum fun a _ => hterm q hq a
    _ = (∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
          (if q ≤ K then X q a else 0)) + ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
          (if q ≤ K then 0 else C₀ * σ / K * I q a) := by simp only [sum_add_distrib]
    _ ≤ _ := by linarith

/-- The small-moduli part of the near-coincidence count, summed over `γ, γ' ∈ S`: Fejér
expansion, the divisor-moment bound and Parseval (BLUEPRINT §NT4 (c)). -/
theorem sum_small_le (C₀ σ Cm : ℝ) (hC₀ : 0 ≤ C₀) (hσ1 : 1 ≤ σ)
    (hmom : ∀ M K : ℕ, 1 ≤ K →
      ∑ n ∈ Ioc 0 M, (((Icc 1 K).filter (· ∣ n)).card : ℝ) ^ 21 ≤ Cm * M * (K : ℝ) ^ (1 / 100 : ℝ))
    (M K : ℕ) (hM : 1 ≤ M) (S : Finset ℕ) (hS : S ⊆ range (4 * M)) (hKdef : K = S.card)
    (hK : 1 ≤ K) (hσK : σ ^ 100 = K) (hσdef : σ = (K : ℝ) ^ (1 / 100 : ℝ)) :
    ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 K, ∑ a ∈ range q, C₀ * σ / q *
      (4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2) ≤
      4 * C₀ * σ / (M : ℝ) ^ 2 *
        (σ ^ 5 * (4 * M * M * K) + K * (2 * M * (Cm * M * σ)) + M * (K : ℝ) ^ 3) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set Z : ℕ → ℕ → ℝ := fun u u' => ‖sHat (4 * M) S ((u' : ℤ) - u)‖ ^ 2 with hZ
  set D : ℕ → ℕ → ℝ := fun u u' =>
    (((Icc 1 K).filter (· ∣ ((u' : ℤ) - u).natAbs)).card : ℝ) with hD
  have hs1 : ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 K, ∑ a ∈ range q, C₀ * σ / q *
      (4 / (M : ℝ) ^ 2 * ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2) =
      4 * C₀ * σ / (M : ℝ) ^ 2 * ∑ u ∈ range M, ∑ u' ∈ range M, D u u' * Z u u' := by
    have hid : ∀ q ∈ Icc 1 K, ∑ γ ∈ S, ∑ γ' ∈ S, ∑ a ∈ range q,
        ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2 =
        q * ∑ u ∈ range M, ∑ u' ∈ range M,
          (if (q : ℤ) ∣ (u' : ℤ) - u then (1 : ℝ) else 0) * Z u u' := by
      intro q hq
      have := sum_sum_sum_normSq_eq (4 * M) M q (by have := (mem_Icc.1 hq).1; omega) S
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      exact this
    calc _ = ∑ q ∈ Icc 1 K, C₀ * σ / q * (4 / (M : ℝ) ^ 2) * ∑ γ ∈ S, ∑ γ' ∈ S, ∑ a ∈ range q,
          ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2 := by
          rw [sum_congr rfl fun γ _ => sum_comm, sum_comm]
          refine sum_congr rfl fun q _ => ?_
          simp only [mul_sum]
          refine sum_congr rfl fun γ _ => sum_congr rfl fun γ' _ => sum_congr rfl fun a _ => ?_
          ring
      _ = ∑ q ∈ Icc 1 K, 4 * C₀ * σ / (M : ℝ) ^ 2 * ∑ u ∈ range M, ∑ u' ∈ range M,
          (if (q : ℤ) ∣ (u' : ℤ) - u then (1 : ℝ) else 0) * Z u u' := by
          refine sum_congr rfl fun q hq => ?_
          rw [hid q hq]
          have : (q : ℝ) ≠ 0 := by have := (mem_Icc.1 hq).1; positivity
          field_simp
      _ = _ := by
          rw [← mul_sum]
          refine congrArg (fun x => 4 * C₀ * σ / (M : ℝ) ^ 2 * x) ?_
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun u' _ => ?_
          rw [← sum_mul]
          refine congrArg (fun x => x * Z u u') ?_
          simp only [hD]
          rw [card_filter]
          push_cast
          refine sum_congr rfl fun q _ => ?_
          simp only [Int.natCast_dvd]
  have hZ0 : ∀ u u', 0 ≤ Z u u' := fun u u' => by simp only [hZ]; positivity
  have hZK : ∀ u u', Z u u' ≤ (K : ℝ) ^ 2 := by
    intro u u'
    simp only [hZ, sHat]
    have : ‖∑ γ ∈ S, ePhase ((((u' : ℤ) - u : ℤ) : ℝ) * γ / ((4 * M : ℕ) : ℝ))‖ ≤ K := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_ePhase, hKdef]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hDK : ∀ u u', D u u' ≤ K := by
    intro u u'
    simp only [hD]
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hs2 : ∀ u u', D u u' * Z u u' ≤ σ ^ 5 * Z u u' +
      ((if u ≠ u' then (K : ℝ) * D u u' ^ 21 else 0) + (if u = u' then (K : ℝ) ^ 3 else 0)) := by
    intro u u'
    by_cases h : u = u'
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have h1 := mul_le_mul (hDK u' u') (hZK u' u') (hZ0 u' u') (by positivity)
      have h2 : 0 ≤ σ ^ 5 * Z u' u' := mul_nonneg (by positivity) (hZ0 u' u')
      have h3 : (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 := by ring
      linarith
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, add_zero]
      exact mul_le_of_pow (by simp only [hD]; positivity) (hZ0 u u') (hZK u u')
        (by positivity) hσK
  have hs3 : ∑ u ∈ range M, ∑ u' ∈ range M, Z u u' ≤ 4 * M * M * K := by
    have := sum_sum_normSq_sHat_le (4 * M) M (by omega) (by omega) S hS
    rw [← hKdef] at this
    simp only [hZ]; push_cast at this; exact this
  have hs4 : ∑ u ∈ range M, ∑ u' ∈ range M, (if u ≠ u' then D u u' ^ 21 else 0) ≤
      2 * M * (Cm * M * σ) := by
    have := sum_sum_ne_le M (fun n => (((Icc 1 K).filter (· ∣ n)).card : ℝ) ^ 21)
      (fun n => by positivity)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hσdef ▸ hmom M K hK) (by positivity)
  have hs5 : ∑ u ∈ range M, ∑ u' ∈ range M, (if u = u' then (K : ℝ) ^ 3 else 0) =
      M * (K : ℝ) ^ 3 := by
    have : ∀ u ∈ range M, ∑ u' ∈ range M, (if u = u' then (K : ℝ) ^ 3 else 0) = (K : ℝ) ^ 3 :=
      fun u hu => by rw [sum_ite_eq]; simp [hu]
    rw [sum_congr rfl this]; simp
  have hsum : ∑ u ∈ range M, ∑ u' ∈ range M, D u u' * Z u u' ≤
      σ ^ 5 * (4 * M * M * K) + K * (2 * M * (Cm * M * σ)) + M * (K : ℝ) ^ 3 := by
    calc _ ≤ ∑ u ∈ range M, ∑ u' ∈ range M, (σ ^ 5 * Z u u' +
          ((if u ≠ u' then (K : ℝ) * D u u' ^ 21 else 0) +
            (if u = u' then (K : ℝ) ^ 3 else 0))) :=
          sum_le_sum fun u _ => sum_le_sum fun u' _ => hs2 u u'
      _ = σ ^ 5 * ∑ u ∈ range M, ∑ u' ∈ range M, Z u u' +
          (K * ∑ u ∈ range M, ∑ u' ∈ range M, (if u ≠ u' then D u u' ^ 21 else 0) +
            ∑ u ∈ range M, ∑ u' ∈ range M, (if u = u' then (K : ℝ) ^ 3 else 0)) := by
          simp only [sum_add_distrib, mul_sum, mul_ite, mul_zero]
      _ ≤ _ := by
          rw [hs5]
          have := mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ σ ^ 5)
          have := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ K)
          linarith
  rw [hs1]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

open Classical in
/-- The count of near-coincidences `(γ' - γ)/(4M) ≈ a/q`, weighted by the Fourier coefficients
of the majorant (BLUEPRINT §NT4 (c), large and small `q`). -/
theorem sum_nearInt_le (C₀ Cm : ℝ) (hC₀ : 0 ≤ C₀) (hCm : 0 ≤ Cm)
    (hmom : ∀ M K : ℕ, 1 ≤ K →
      ∑ n ∈ Ioc 0 M, (((Icc 1 K).filter (· ∣ n)).card : ℝ) ^ 21 ≤ Cm * M * (K : ℝ) ^ (1 / 100 : ℝ))
    (M Q : ℕ) (hM : 1 ≤ M) (hQM : Q ^ 2 ≤ M) (cf : ℕ → ℕ → ℂ)
    (hcf : ∀ q a, ‖cf q a‖ ≤ C₀ * (q : ℝ) ^ (1 / 100 : ℝ) / q)
    (S : Finset ℕ) (hS : S ⊆ range (4 * M)) (hK : 1 ≤ S.card) (hKM : S.card ^ 2 ≤ M) :
    ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        ‖cf q a‖ * (if NearInt (((γ' : ℝ) - γ) / (4 * M) - a / q) (1 / (6 * M)) then 1 else 0) ≤
      C₀ * (21 + 8 * Cm) * S.card * ((S.card : ℝ) ^ (1 / 100 : ℝ)) ^ 6 := by
  set K := S.card with hKdef
  set σ : ℝ := (K : ℝ) ^ (1 / 100 : ℝ) with hσ
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hσ1 : 1 ≤ σ := Real.one_le_rpow hKr (by norm_num)
  have hσK : σ ^ 100 = K := by
    rw [hσ, ← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hKMr : (K : ℝ) ^ 2 ≤ M := by exact_mod_cast hKM
  -- coefficient bounds
  have hsmall : ∀ q ∈ Icc 1 K, ∀ a, ‖cf q a‖ ≤ C₀ * σ / q := by
    intro q hq a
    refine (hcf q a).trans ?_
    have hq := mem_Icc.1 hq
    have : (q : ℝ) ^ (1 / 100 : ℝ) ≤ σ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq.2) (by norm_num)
    gcongr
  have hlarge : ∀ q a, K < q → ‖cf q a‖ ≤ C₀ * σ / K := by
    intro q a hq
    refine (hcf q a).trans ?_
    have := rpow_div_le_rpow_div (by positivity : (0 : ℝ) < K)
      (by exact_mod_cast hq.le : (K : ℝ) ≤ q)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this hC₀
  have hsplit := sum_ite_nearInt_split C₀ σ hC₀ (by positivity) M Q K hM hQM hK cf hsmall hlarge
  have hsm := sum_small_le C₀ σ Cm hC₀ hσ1 hmom M K hM S hS hKdef hK hσK hσ
  have hσ6 : σ ≤ σ ^ 6 := by
    calc σ = σ ^ 1 := (pow_one σ).symm
      _ ≤ σ ^ 6 := pow_le_pow_right₀ hσ1 (by norm_num)
  have hσ26 : σ ^ 2 ≤ σ ^ 6 := pow_le_pow_right₀ hσ1 (by norm_num)
  have hK0 : (0 : ℝ) < K := by linarith
  have hK3 : (K : ℝ) ^ 3 / M ≤ K := by
    rw [div_le_iff₀ hMr]
    calc (K : ℝ) ^ 3 = (K : ℝ) * (K : ℝ) ^ 2 := by ring
      _ ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_left hKMr hK0.le
  calc _ ≤ ∑ γ ∈ S, ∑ γ' ∈ S, (C₀ * σ / K + ∑ q ∈ Icc 1 K, ∑ a ∈ range q, C₀ * σ / q *
        (4 / (M : ℝ) ^ 2 *
          ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2)) :=
        sum_le_sum fun γ _ => sum_le_sum fun γ' _ => hsplit _
    _ = K * K * (C₀ * σ / K) + ∑ γ ∈ S, ∑ γ' ∈ S, ∑ q ∈ Icc 1 K, ∑ a ∈ range q, C₀ * σ / q *
        (4 / (M : ℝ) ^ 2 *
          ‖∑ u ∈ range M, ePhase (u * (((γ' : ℝ) - γ) / (4 * M) - a / q))‖ ^ 2) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hKdef]; ring
    _ ≤ K * K * (C₀ * σ / K) + 4 * C₀ * σ / (M : ℝ) ^ 2 *
        (σ ^ 5 * (4 * M * M * K) + K * (2 * M * (Cm * M * σ)) + M * (K : ℝ) ^ 3) :=
        add_le_add_right hsm _
    _ = C₀ * σ * K + 16 * C₀ * σ ^ 6 * K + 8 * C₀ * Cm * σ ^ 2 * K +
        4 * C₀ * σ * ((K : ℝ) ^ 3 / M) := by
        field_simp; ring
    _ ≤ _ := by
        have h1 : C₀ * σ * K ≤ C₀ * σ ^ 6 * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ6 hC₀) hK0.le
        have h2 : C₀ * Cm * σ ^ 2 * K ≤ C₀ * Cm * σ ^ 6 * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ26 (mul_nonneg hC₀ hCm))
            hK0.le
        have h3 : C₀ * σ * ((K : ℝ) ^ 3 / M) ≤ C₀ * σ ^ 6 * K := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hσ6 hK3 (by positivity) (by positivity))
            hC₀
        have e : C₀ * (21 + 8 * Cm) * (K : ℝ) * σ ^ 6 =
            21 * (C₀ * σ ^ 6 * K) + 8 * (C₀ * Cm * σ ^ 6 * K) := by ring
        rw [e]
        linarith

/-- The set version of the restriction estimate (Green–Tao, proof of Prop. 4.2, with a finite
Fejér smoothing in place of the bump function and Poisson summation): for a nonnegative weight `β`
with a Fourier expansion of level `Q`, `Q² ≤ M`, coefficients `‖c(q, a)‖ ≤ C₀ q^{1/100}/q` and
`β ≤ M^{1/20}` on `[1, M]`, and for `|c_γ| ≤ 1` on `S ⊆ [0, 4M)`,
`Σ_{j ≤ M} |Σ_{γ ∈ S} c_γ e(-jγ/4M)|² β(j) ≤ C₁ M |S|^{11/10}`. -/
theorem sum_normSq_mul_le_of_expansion {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (M Q : ℕ) (β : ℕ → ℝ) (cf : ℕ → ℕ → ℂ), 1 ≤ M → Q ^ 2 ≤ M →
      (∀ j, 0 ≤ β j) →
      (∀ j : ℕ, (β j : ℂ) = ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q),
        cf q a * ePhase (-((a : ℝ) * j / q))) →
      (∀ q a, ‖cf q a‖ ≤ C₀ * (q : ℝ) ^ (1 / 100 : ℝ) / q) →
      (∀ j ∈ Icc 1 M, β j ≤ (M : ℝ) ^ (1 / 20 : ℝ)) →
      ∀ (S : Finset ℕ) (c : ℕ → ℂ), S ⊆ range (4 * M) → (∀ γ ∈ S, ‖c γ‖ ≤ 1) →
        ∑ j ∈ Icc 1 M, ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 * β j ≤
          C₁ * M * (S.card : ℝ) ^ (11 / 10 : ℝ) := by
  obtain ⟨Cm, hCm, hmom⟩ := sum_card_filter_dvd_pow_le 21 (ε := 1 / 100) (by norm_num)
  refine ⟨4 + 24 * (C₀ * (21 + 8 * Cm)), by positivity, ?_⟩
  intro M Q β cf hM hQM hβ0 hβexp hcf hβM S c hS hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := S.card with hKdef
  have hLHS0 : 0 ≤ ∑ j ∈ Icc 1 M, ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 * β j :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (hβ0 j)
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · have : S = ∅ := card_eq_zero.1 hK0
    simp only [this, sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sum_const_zero]
    positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK11 : (K : ℝ) ≤ (K : ℝ) ^ (11 / 10 : ℝ) := by
    calc (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hKr (by norm_num)
  by_cases hKM : K ^ 2 ≤ M
  · -- small `S`: Fejér smoothing and the near-coincidence count
    have h1 := sum_normSq_mul_le_smoothing M Q hM β cf hβ0 hβexp S c hc
    have h2 := sum_nearInt_le C₀ Cm hC₀ hCm.le hmom M Q hM hQM cf hcf S hS hK1 hKM
    have hσ : (K : ℝ) * ((K : ℝ) ^ (1 / 100 : ℝ)) ^ 6 ≤ (K : ℝ) ^ (11 / 10 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      calc (K : ℝ) * (K : ℝ) ^ (1 / 100 * (6 : ℕ) : ℝ) = (K : ℝ) ^ (1 + 1 / 100 * (6 : ℕ) : ℝ) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hKr (by norm_num)
    calc _ ≤ 24 * M * (C₀ * (21 + 8 * Cm) * K * ((K : ℝ) ^ (1 / 100 : ℝ)) ^ 6) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 24 * (C₀ * (21 + 8 * Cm)) * M * (K * ((K : ℝ) ^ (1 / 100 : ℝ)) ^ 6) := by ring
      _ ≤ 24 * (C₀ * (21 + 8 * Cm)) * M * (K : ℝ) ^ (11 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hσ (by positivity)
      _ ≤ _ := by
          have : 0 ≤ (M : ℝ) * (K : ℝ) ^ (11 / 10 : ℝ) := by positivity
          nlinarith
  · -- large `S`: Parseval and the pointwise bound
    rw [not_le] at hKM
    have hMK : (M : ℝ) ^ (1 / 20 : ℝ) ≤ (K : ℝ) ^ (1 / 10 : ℝ) := by
      have : (M : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hKM.le
      calc (M : ℝ) ^ (1 / 20 : ℝ) ≤ ((K : ℝ) ^ 2) ^ (1 / 20 : ℝ) :=
            Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = (K : ℝ) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hpar : ∑ j ∈ range (4 * M), ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 ≤
        4 * M * K := by
      have := sum_range_norm_sq_eq (4 * M) (by omega) S hS c
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ u ∈ S, ‖c u‖ ^ 2 ≤ ∑ u ∈ S, (1 : ℝ) :=
            sum_le_sum fun u hu => by
              have := hc u hu; nlinarith [norm_nonneg (c u)]
        _ = K := by simp [hKdef]
    have hsub : Icc 1 M ⊆ range (4 * M) := by
      intro j hj; rw [mem_range]; have := (mem_Icc.1 hj).2; omega
    calc _ ≤ ∑ j ∈ Icc 1 M, ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 *
          (M : ℝ) ^ (1 / 20 : ℝ) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hβM j hj) (by positivity)
      _ = (M : ℝ) ^ (1 / 20 : ℝ) *
          ∑ j ∈ Icc 1 M, ‖∑ γ ∈ S, c γ * ePhase (-((j : ℝ) * γ / (4 * M)))‖ ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ (K : ℝ) ^ (1 / 10 : ℝ) * (4 * M * K) := by
          refine mul_le_mul hMK ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
            positivity).trans hpar) (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * M * ((K : ℝ) * (K : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = 4 * M * (K : ℝ) ^ (11 / 10 : ℝ) := by
          rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one]
      _ ≤ _ := by
          have : 0 ≤ (M : ℝ) * (K : ℝ) ^ (11 / 10 : ℝ) := by positivity
          have : 0 ≤ 24 * (C₀ * (21 + 8 * Cm)) := by positivity
          nlinarith

end TopComb.NumberTheory.ThreePrimeWindows.Restriction