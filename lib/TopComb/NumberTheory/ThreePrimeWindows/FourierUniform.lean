module

public import TopComb.NumberTheory.ThreePrimeWindows.FourierArcs
public import TopComb.NumberTheory.ThreePrimeWindows.SieveBounds
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Fourier uniformity of the enveloping sieve

* `norm_expSum_le_minor` (**minor arcs**, Type I bound): writing
  `β_R(j) = G_W(R) Σ_{d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} 1_{[d₁, d₂] ∣ Wj + B}`, each inner sum over `j` is a
  geometric sum over one class modulo `e = [d₁, d₂]`, so
  `|β̂_R(θ)| ≤ G_W(R) Σ_{e ≤ R²} τ(e)² min(2M/e, 1/(2‖eθ‖))`;
* `sieveWeight_fourier_uniform`: for `R = ⌊M^ρ⌋` with `0 < ρ < 1/2`, `W` divisible by all primes
  `p ≤ w` and `κ > 0`, `sup_θ |β̂_R(θ) - D_M(θ)| ≤ (3/(w - 1) + κ) M` for all large `M`, uniformly
  in `B ≥ 1` coprime to `W`. The circle is split by Dirichlet's theorem with parameter
  `M/Q`, `Q = M^{(1-2ρ)/3}`: on the major arcs (`r ≤ Q`) the exact expansion
  `sieveWeight_fourier` gives the bound `norm_expSum_sub_le_major`, on the minor arcs
  (`r > Q`) Vinogradov's lemma `vinogradov_sum_le` and the divisor bound apply.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Appendix A.
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Section 4 (condition (2) of their Proposition 3.1).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- **Minor arcs** (Type I bound): `|β̂_R(θ)| ≤ G_W(R) Σ_{e ≤ R²} τ(e)² min(2M/e, 1/(2‖eθ‖))`. -/
theorem norm_expSum_le_minor (W B R M : ℕ) (hB : 0 < B) (hRM : R ^ 2 ≤ M) (θ : ℝ) :
    ‖expSum (sieveWeight W B R) M θ‖ ≤ sieveG W R *
      ∑ e ∈ Icc 1 (R ^ 2), (e.divisors.card : ℝ) ^ 2 *
        minInv (2 * M / e) (2 * distZ (e * θ)) := by
  set L : ℕ × ℕ → ℝ := fun x => sieveLambda W R x.1 * sieveLambda W R x.2
  set T : ℕ → ℂ := fun e =>
    ∑ j ∈ (Icc 1 M).filter (fun j => e ∣ W * j + B), ePhase (-(j * θ))
  set V : ℕ → ℝ := fun e =>
    if e.Coprime W then minInv (2 * M / e) (2 * distZ (e * θ)) else 0
  set X := Icc 1 R ×ˢ Icc 1 R
  have hG := sieveG_nonneg W R
  -- the lcm form of `β̂_R`
  have hexp : expSum (sieveWeight W B R) M θ =
      (sieveG W R : ℂ) * ∑ x ∈ X, (L x : ℂ) * T (Nat.lcm x.1 x.2) := by
    unfold expSum
    have hj : ∀ j ∈ Icc 1 M, ((sieveWeight W B R j : ℝ) : ℂ) * ePhase (-(j * θ)) =
        ∑ x ∈ X, (sieveG W R : ℂ) * ((L x : ℂ) *
          (if Nat.lcm x.1 x.2 ∣ W * j + B then ePhase (-(j * θ)) else 0)) := by
      intro j _
      rw [sieveWeight_eq_sum_lcm W B R j (by positivity), ← Finset.sum_product']
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [L]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hj, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    simp only [T]
    rw [Finset.sum_filter]
  -- pointwise bound
  have hpt : ∀ x ∈ X, ‖(L x : ℂ) * T (Nat.lcm x.1 x.2)‖ ≤ V (Nat.lcm x.1 x.2) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
    have hd₁ := (Finset.mem_Icc.1 h₁)
    have hd₂ := (Finset.mem_Icc.1 h₂)
    set e := Nat.lcm x.1 x.2
    have he0 : 0 < e := Nat.lcm_pos (by omega) (by omega)
    have heR : e ≤ R ^ 2 := by
      calc e ≤ x.1 * x.2 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
            (Nat.lcm_dvd_mul _ _)
        _ ≤ R * R := Nat.mul_le_mul hd₁.2 hd₂.2
        _ = R ^ 2 := (sq R).symm
    by_cases hc : e.Coprime W
    · have hL : ‖(L x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have := abs_sieveLambda_le_one W R x.1 (by omega)
        have := abs_sieveLambda_le_one W R x.2 (by omega)
        nlinarith [abs_nonneg (sieveLambda W R x.1), abs_nonneg (sieveLambda W R x.2)]
      have hT := norm_sum_ap_le W B M e he0 hc θ
      have hmono : minInv ((M : ℝ) / e + 1) (2 * distZ (e * θ)) ≤
          minInv (2 * M / e) (2 * distZ (e * θ)) := by
        apply minInv_mono
        have he' : (0 : ℝ) < e := by exact_mod_cast he0
        have : (e : ℝ) ≤ M := by exact_mod_cast heR.trans hRM
        rw [div_add_one he'.ne', div_le_div_iff_of_pos_right he']
        linarith
      rw [norm_mul]
      simp only [V, ite_eq_left hc]
      calc ‖(L x : ℂ)‖ * ‖T e‖ ≤ 1 * minInv (2 * M / e) (2 * distZ (e * θ)) :=
            mul_le_mul hL (hT.trans hmono) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · -- some `d_i` is not coprime to `W`, so `λ_{d_i} = 0`
      have hz : L x = 0 := by
        by_cases h1 : x.1.Coprime W
        · have h2 : ¬ x.2.Coprime W := fun h2 => hc (Nat.Coprime.coprime_dvd_left
            (Nat.lcm_dvd_mul _ _) (Nat.coprime_mul_iff_left.2 ⟨h1, h2⟩))
          simp [L, sieveLambda_of_not_coprime h2]
        · simp [L, sieveLambda_of_not_coprime h1]
      simp only [V, ite_eq_right hc, hz]
      simp
  -- group the pairs by `e = [d₁, d₂]`
  have hmaps : ∀ x ∈ X, Nat.lcm x.1 x.2 ∈ Icc 1 (R ^ 2) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
    have hd₁ := (Finset.mem_Icc.1 h₁)
    have hd₂ := (Finset.mem_Icc.1 h₂)
    refine Finset.mem_Icc.2 ⟨Nat.lcm_pos (by omega) (by omega), ?_⟩
    calc Nat.lcm x.1 x.2 ≤ x.1 * x.2 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
          (Nat.lcm_dvd_mul _ _)
      _ ≤ R * R := Nat.mul_le_mul hd₁.2 hd₂.2
      _ = R ^ 2 := (sq R).symm
  have hV0 : ∀ e, 0 ≤ V e := fun e => by
    simp only [V]; split_ifs
    · exact minInv_nonneg (by positivity) (by have := distZ_nonneg (e * θ); positivity)
    · exact le_rfl
  have hgroup : ∑ x ∈ X, V (Nat.lcm x.1 x.2) ≤ ∑ e ∈ Icc 1 (R ^ 2),
      (e.divisors.card : ℝ) ^ 2 * minInv (2 * M / e) (2 * distZ (e * θ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun e he => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
      nsmul_eq_mul]
    have he0 : e ≠ 0 := by have := (Finset.mem_Icc.1 he).1; omega
    have hcard : (X.filter fun x => Nat.lcm x.1 x.2 = e).card ≤ e.divisors.card ^ 2 := by
      rw [sq, ← Finset.card_product]
      apply Finset.card_le_card
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨hx' ▸ Nat.dvd_lcm_left _ _, he0⟩, ⟨hx' ▸ Nat.dvd_lcm_right _ _, he0⟩⟩
    have hVle : V e ≤ minInv (2 * M / e) (2 * distZ (e * θ)) := by
      simp only [V]; split_ifs
      · exact le_rfl
      · exact minInv_nonneg (by positivity) (by have := distZ_nonneg (e * θ); positivity)
    calc ((X.filter fun x => Nat.lcm x.1 x.2 = e).card : ℝ) * V e
        ≤ (e.divisors.card : ℝ) ^ 2 * V e := by
          gcongr
          · exact hV0 e
          · exact_mod_cast hcard
      _ ≤ (e.divisors.card : ℝ) ^ 2 * minInv (2 * M / e) (2 * distZ (e * θ)) := by gcongr
  rw [hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG]
  gcongr
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans hgroup)

/-- `K M^a (1 + log M)² ≤ κ M` for all large `M` when `a < 1`. -/
theorem exists_mul_rpow_mul_log_sq_le {a : ℝ} (ha : a < 1) (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → K * (M : ℝ) ^ a * (1 + Real.log M) ^ 2 ≤ κ * M := by
  set η := (1 - a) / 4
  have hη : 0 < η := by simp only [η]; linarith
  set K' := |K| * (1 + 1 / η) ^ 2
  have hK' : 0 ≤ K' := by positivity
  refine ⟨⌈(K' / κ) ^ (1 / (2 * η))⌉₊ + 1, fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM0 : (0 : ℝ) < M := by linarith
  have hMη : 1 ≤ (M : ℝ) ^ η := Real.one_le_rpow hM1 hη.le
  have hlog : 1 + Real.log M ≤ (1 + 1 / η) * (M : ℝ) ^ η := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg M) hη
    have : (M : ℝ) ^ η / η = 1 / η * (M : ℝ) ^ η := by ring
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
  have hbig : K' / κ ≤ (M : ℝ) ^ (2 * η) := by
    have h1 : (K' / κ) ^ (1 / (2 * η)) ≤ M := by
      have := Nat.le_ceil ((K' / κ) ^ (1 / (2 * η)))
      have : ((⌈(K' / κ) ^ (1 / (2 * η))⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
      push_cast at this; linarith
    calc K' / κ = ((K' / κ) ^ (1 / (2 * η))) ^ (2 * η) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
            Real.rpow_one]
      _ ≤ (M : ℝ) ^ (2 * η) := by gcongr
  have hsplit : (M : ℝ) ^ (1 - 2 * η) * (M : ℝ) ^ (2 * η) = M := by
    rw [← Real.rpow_add hM0]; simp
  calc K * (M : ℝ) ^ a * (1 + Real.log M) ^ 2
      ≤ |K| * (M : ℝ) ^ a * ((1 + 1 / η) * (M : ℝ) ^ η) ^ 2 := by
        gcongr
        · exact le_abs_self K
      _ = K' * (M : ℝ) ^ (1 - 2 * η) := by
        have : (M : ℝ) ^ a * ((M : ℝ) ^ η) ^ 2 = (M : ℝ) ^ (1 - 2 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]
          congr 1; simp only [η]; push_cast; ring
        simp only [K']
        rw [← this]; ring
      _ ≤ κ * (M : ℝ) ^ (2 * η) * (M : ℝ) ^ (1 - 2 * η) := by
        have := (div_le_iff₀ hκ).1 hbig
        gcongr
        linarith
      _ = κ * M := by rw [mul_assoc, mul_comm ((M : ℝ) ^ (2 * η)), hsplit]

/-- One term of the major-arc sum: `3^ω(q) h_W(q)(6qr + 6q(1 + log q)) ≤ C₃ C_τ M^{2ε} · 12 Q
(1 + log M)` for `q ≤ M`, `r ≤ Q`, `1 ≤ Q`, given `3^ω(q) ≤ C₃ q^ε` and `τ(q) ≤ C_τ q^ε`. -/
theorem major_term_le {W q M r : ℕ} {ε C3 Cτ Q : ℝ} (hq1 : 1 ≤ q) (hqM : q ≤ M) (hε : 0 < ε)
    (hC3 : 0 < C3) (hCτ : 0 < Cτ)
    (h3 : (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q ≤ C3 * (q : ℝ) ^ ε)
    (hτ : (q.divisors.card : ℝ) ≤ Cτ * (q : ℝ) ^ ε) (hrQ : (r : ℝ) ≤ Q) (hQ1 : 1 ≤ Q) :
    3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q *
        (6 * q * r + 6 * q * (1 + Real.log q)) ≤
      (C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε)) * (12 * Q * (1 + Real.log M)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqM' : (q : ℝ) ≤ M := by exact_mod_cast hqM
  have hhq : sieveH W q * q ≤ q.divisors.card := by
    have h1 : sieveH W q ≤ sieveH 1 q := by
      have := sieveH_mul_right_le 1 W q; rwa [one_mul] at this
    have h2 := sieveH_one_le_card_divisors_div q
    rw [le_div_iff₀ hq'] at h2
    calc sieveH W q * q ≤ sieveH 1 q * q := mul_le_mul_of_nonneg_right h1 hq'.le
      _ ≤ _ := h2
  have e3 : (q : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by gcongr
  have hK : 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * q ≤
      C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) := by
    calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * q
        = (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * (sieveH W q * q) := by ring
      _ ≤ (C3 * (q : ℝ) ^ ε) * (Cτ * (q : ℝ) ^ ε) :=
          mul_le_mul h3 (hhq.trans hτ) (mul_nonneg (sieveH_nonneg W q) hq'.le) (by positivity)
      _ ≤ (C3 * (M : ℝ) ^ ε) * (Cτ * (M : ℝ) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e3 hC3.le)
            (mul_le_mul_of_nonneg_left e3 hCτ.le) (by positivity) (by positivity)
      _ = C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) := by ring
  have hlq : Real.log q ≤ Real.log M := Real.log_le_log hq' hqM'
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
  have hL : 0 ≤ 1 + Real.log M := by linarith
  have hbr : 6 * (r : ℝ) + 6 * (1 + Real.log q) ≤ 12 * Q * (1 + Real.log M) := by
    have a1 : 6 * (r : ℝ) ≤ 6 * Q * (1 + Real.log M) := by
      have : Q ≤ Q * (1 + Real.log M) := by
        have : 0 ≤ Q * Real.log M := mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    have a2 : 6 * (1 + Real.log q) ≤ 6 * Q * (1 + Real.log M) := by
      have : 1 + Real.log q ≤ Q * (1 + Real.log M) := by
        have : 1 + Real.log M ≤ Q * (1 + Real.log M) := le_mul_of_one_le_left hL hQ1
        linarith
      linarith
    linarith
  have hKn : 0 ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * q := by
    have := sieveH_nonneg W q; positivity
  have hbr0 : 0 ≤ 6 * (r : ℝ) + 6 * (1 + Real.log q) := by positivity
  calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q *
        (6 * q * r + 6 * q * (1 + Real.log q))
      = (3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * q) *
          (6 * r + 6 * (1 + Real.log q)) := by ring
    _ ≤ (C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε)) * (12 * Q * (1 + Real.log M)) :=
        mul_le_mul hK hbr hbr0 (by positivity)

/-- The minor-arc bound for `β̂_R` in terms of `M`: `|β̂_R(θ)| ≤ 192 C_G (1 + log W) C_τ² M^{2ε}
X (1 + log M)²` when `2M/r + R² + r ≤ 4X`. -/
theorem minor_nu_le {W B R M r : ℕ} {b : ℤ} {θ ε Cτ CG X : ℝ} (hW : 1 ≤ W) (hB : 0 < B)
    (hR1 : 1 ≤ R) (hR2M : R ^ 2 ≤ M) (hr0 : 0 < r) (hrM : r ≤ M) (hb : IsCoprime b (r : ℤ))
    (hθr : |θ - b / r| ≤ 1 / (r : ℝ) ^ 2) (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ε) (hε : 0 < ε)
    (hGl : (W : ℝ) / W.totient * sieveG W R ≤ CG * (1 + Real.log ((R : ℝ) * W)))
    (hCG : 0 < CG) (hX : 2 * (M : ℝ) / r + ((R ^ 2 : ℕ) : ℝ) + r ≤ 4 * X) :
    ‖expSum (sieveWeight W B R) M θ‖ ≤
      192 * CG * (1 + Real.log W) * Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε * X) *
        (1 + Real.log M) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hr0.trans_le hrM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast hW)
  have hν := norm_expSum_le_minor W B R M hB hR2M θ
  have hsum : ∑ e ∈ Icc 1 (R ^ 2), (e.divisors.card : ℝ) ^ 2 *
        minInv (2 * M / e) (2 * distZ (e * θ)) ≤
      Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) *
        ∑ e ∈ Icc 1 (R ^ 2), minInv (2 * M / e) (2 * distZ (e * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 := (Finset.mem_Icc.1 he).1
    have heM : (e : ℝ) ≤ M := by
      have : e ≤ M := (Finset.mem_Icc.1 he).2.trans hR2M
      exact_mod_cast this
    have hmi : 0 ≤ minInv (2 * M / e) (2 * distZ (e * θ)) :=
      minInv_nonneg (by positivity) (by have := distZ_nonneg (e * θ); positivity)
    have e3 : (e : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by gcongr
    have : (e.divisors.card : ℝ) ^ 2 ≤ Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) := by
      calc (e.divisors.card : ℝ) ^ 2 ≤ (Cτ * (M : ℝ) ^ ε) ^ 2 := by
            gcongr; exact (hτ e he1).trans (mul_le_mul_of_nonneg_left e3 hCτ.le)
        _ = Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) := by ring
    exact mul_le_mul_of_nonneg_right this hmi
  have hV := vinogradov_sum_le hr0 hb hθr (X := 2 * M) (by positivity) (R ^ 2)
  have hR2M' : ((R ^ 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast hR2M
  have hrM' : (r : ℝ) ≤ M := by exact_mod_cast hrM
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hlog2 : 1 + Real.log (((R ^ 2 : ℕ) : ℝ) + r) ≤ 2 * (1 + Real.log M) := by
    have h1 : ((R ^ 2 : ℕ) : ℝ) + r ≤ 2 * M := by linarith
    have h2 : Real.log (((R ^ 2 : ℕ) : ℝ) + r) ≤ Real.log (2 * M) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hM0.ne'] at h2
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hVs : ∑ e ∈ Icc 1 (R ^ 2), minInv (2 * M / e) (2 * distZ (e * θ)) ≤
      24 * (4 * X) * (2 * (1 + Real.log M)) := by
    refine hV.trans ?_
    have h0 : 0 ≤ 1 + Real.log (((R ^ 2 : ℕ) : ℝ) + r) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) + r by
        linarith [(Nat.cast_nonneg (R ^ 2) : (0 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ))])
      linarith
    have h1 : 0 ≤ 2 * (M : ℝ) / r + ((R ^ 2 : ℕ) : ℝ) + r := by positivity
    calc 24 * (2 * (M : ℝ) / r + ((R ^ 2 : ℕ) : ℝ) + r) * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) + r))
        ≤ 24 * (4 * X) * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) + r)) := by gcongr
      _ ≤ 24 * (4 * X) * (2 * (1 + Real.log M)) := by
          have : 0 ≤ 24 * (4 * X) := by linarith
          gcongr
  have hGb : sieveG W R ≤ CG * (1 + Real.log W) * (1 + Real.log M) := by
    have hφ : (W.totient : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
    have hφ0 : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hW1 : 1 ≤ (W : ℝ) / W.totient := by rw [le_div_iff₀ hφ0]; linarith
    have hRM : (R : ℝ) ≤ M := by
      have : R ≤ M := (Nat.le_self_pow (by norm_num) R).trans hR2M
      exact_mod_cast this
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR1
    have hlog : Real.log ((R : ℝ) * W) ≤ Real.log M + Real.log W := by
      rw [Real.log_mul hR'.ne' (by positivity)]
      linarith [Real.log_le_log hR' hRM]
    have hG0 := sieveG_nonneg W R
    calc sieveG W R ≤ (W : ℝ) / W.totient * sieveG W R := le_mul_of_one_le_left hG0 hW1
      _ ≤ CG * (1 + Real.log ((R : ℝ) * W)) := hGl
      _ ≤ CG * (1 + Real.log M + Real.log W) := mul_le_mul_of_nonneg_left (by linarith) hCG.le
      _ ≤ CG * (1 + Real.log W) * (1 + Real.log M) := by
          rw [mul_assoc]; gcongr
          have : 0 ≤ Real.log W * Real.log M := mul_nonneg hlogW hlogM
          nlinarith
  have hG0 := sieveG_nonneg W R
  have hS0 : 0 ≤ ∑ e ∈ Icc 1 (R ^ 2), minInv (2 * M / e) (2 * distZ (e * θ)) :=
    Finset.sum_nonneg fun e _ =>
      minInv_nonneg (by positivity) (by have := distZ_nonneg (e * θ); positivity)
  have hX0 : 0 ≤ X := by
    have : 0 ≤ 2 * (M : ℝ) / r + ((R ^ 2 : ℕ) : ℝ) + r := by positivity
    linarith
  calc ‖expSum (sieveWeight W B R) M θ‖
      ≤ sieveG W R * (Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) *
          ∑ e ∈ Icc 1 (R ^ 2), minInv (2 * M / e) (2 * distZ (e * θ))) :=
        hν.trans (mul_le_mul_of_nonneg_left hsum hG0)
    _ ≤ (CG * (1 + Real.log W) * (1 + Real.log M)) * (Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) *
          (24 * (4 * X) * (2 * (1 + Real.log M)))) :=
        mul_le_mul hGb (mul_le_mul_of_nonneg_left hVs (by positivity)) (by positivity)
          (by positivity)
    _ = 192 * CG * (1 + Real.log W) * Cτ ^ 2 * ((M : ℝ) ^ ε * (M : ℝ) ^ ε * X) *
          (1 + Real.log M) ^ 2 := by ring

/-- The major-arc sum: `Σ_{q ≤ R²} 3^ω(q) h_W(q)(6qr + 6q(1 + log q)) ≤ 12 C₃ C_τ E (1 + log M)²`
when `R² ≤ Y`, `r ≤ Q` and `Y M^{2ε} Q ≤ E`. -/
theorem major_sum_le {W M r R : ℕ} {ε C3 Cτ Q Y E : ℝ} (hR2M : R ^ 2 ≤ M)
    (hR2 : ((R ^ 2 : ℕ) : ℝ) ≤ Y) (hε : 0 < ε) (hC3 : 0 < C3) (hCτ : 0 < Cτ)
    (h3 : ∀ n : ℕ, 1 ≤ n → (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ C3 * (n : ℝ) ^ ε)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ε) (hrQ : (r : ℝ) ≤ Q)
    (hQ1 : 1 ≤ Q) (hM1 : (1 : ℝ) ≤ M) (hexp : Y * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * Q ≤ E) :
    ∑ q ∈ Icc 1 (R ^ 2), 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q *
        (6 * q * r + 6 * q * (1 + Real.log q)) ≤ 12 * C3 * Cτ * E * (1 + Real.log M) ^ 2 := by
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hL1 : 1 ≤ 1 + Real.log M := by linarith
  have hterm : ∀ q ∈ Icc 1 (R ^ 2), 3 ^ ArithmeticFunction.cardDistinctFactors q *
      sieveH W q * (6 * q * r + 6 * q * (1 + Real.log q)) ≤
      (C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε)) * (12 * Q * (1 + Real.log M)) := by
    intro q hq
    have hq1 := (Finset.mem_Icc.1 hq).1
    exact major_term_le hq1 ((Finset.mem_Icc.1 hq).2.trans hR2M) hε hC3 hCτ
      (h3 q hq1) (hτ q hq1) hrQ hQ1
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hpos : 0 ≤ C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * (12 * Q * (1 + Real.log M)) := by
    have : 0 ≤ Q := by linarith
    positivity
  have hC : 0 ≤ 12 * C3 * Cτ := by positivity
  calc ((R ^ 2 : ℕ) : ℝ) * (C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * (12 * Q * (1 + Real.log M)))
      ≤ Y * (C3 * Cτ * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * (12 * Q * (1 + Real.log M))) :=
        mul_le_mul_of_nonneg_right hR2 hpos
    _ = 12 * C3 * Cτ * (Y * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * Q) * (1 + Real.log M) := by ring
    _ ≤ 12 * C3 * Cτ * E * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) (by linarith)
    _ ≤ 12 * C3 * Cτ * E * (1 + Real.log M) ^ 2 := by
        have hE : 0 ≤ E := le_trans (by
          have : 0 ≤ Y := le_trans (Nat.cast_nonneg _) hR2
          have : 0 ≤ Q := by linarith
          positivity) hexp
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **Fourier uniformity of the majorant** (MMS condition (2) for `β_R`, `R = ⌊M^ρ⌋`,
`0 < ρ < 1/2`): `sup_θ |β̂_R(θ) - D_M(θ)| ≤ (3/(w - 1) + κ) M` for all large `M`, uniformly in
`B ≥ 1`. -/
theorem sieveWeight_fourier_uniform {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) {w W : ℕ}
    (hw : 5 ≤ w) (hW : 1 ≤ W) (hwW : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ B : ℕ, 0 < B → B.Coprime W → ∀ θ : ℝ,
      ‖expSum (sieveWeight W B ⌊(M : ℝ) ^ ρ⌋₊) M θ - expSum (fun _ => 1) M θ‖ ≤
        (3 / ((w : ℝ) - 1) + κ) * M := by
  set δ := 1 - 2 * ρ
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := δ / 24
  have hε : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hε
  obtain ⟨C3, hC3, h3⟩ := pow_cardDistinctFactors_le_rpow 3 hε
  obtain ⟨CG, hCG, hGl⟩ := sieveG_le_log
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast hW)
  set K := 12 * C3 * Cτ + 192 * CG * (1 + Real.log W) * Cτ ^ 2 + 1
  obtain ⟨M₂, hM₂⟩ := exists_mul_rpow_mul_log_sq_le (a := 1 - δ / 4) (by linarith) K hκ
  refine ⟨max (⌈(3 : ℝ) ^ (3 / δ)⌉₊ + 1) M₂, fun M hM B hB _ θ => ?_⟩
  have hMa : ⌈(3 : ℝ) ^ (3 / δ)⌉₊ + 1 ≤ M := le_of_max_le_left hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hadd : ∀ x y : ℝ, (M : ℝ) ^ x * (M : ℝ) ^ y = (M : ℝ) ^ (x + y) :=
    fun x y => (Real.rpow_add hM0 x y).symm
  have hmono : ∀ x y : ℝ, x ≤ y → (M : ℝ) ^ x ≤ (M : ℝ) ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hM1 h
  have hεε : (M : ℝ) ^ ε * (M : ℝ) ^ ε = (M : ℝ) ^ (δ / 12) := by
    rw [hadd]; congr 1; simp only [ε]; ring
  -- `Q = M^{δ/3} ≥ 3`
  set Q := (M : ℝ) ^ (δ / 3)
  have hQ3 : 3 ≤ Q := by
    have h1 : (3 : ℝ) ^ (3 / δ) ≤ M := by
      have := Nat.le_ceil ((3 : ℝ) ^ (3 / δ))
      have : ((⌈(3 : ℝ) ^ (3 / δ)⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hMa
      push_cast at this; linarith
    calc (3 : ℝ) = ((3 : ℝ) ^ (3 / δ)) ^ (δ / 3) := by
          rw [← Real.rpow_mul (by norm_num), show 3 / δ * (δ / 3) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ Q := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  -- `R = ⌊M^ρ⌋`
  set R := ⌊(M : ℝ) ^ ρ⌋₊
  have hRle : (R : ℝ) ≤ (M : ℝ) ^ ρ := Nat.floor_le (by positivity)
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using Real.one_le_rpow hM1 hρ₀.le)
  have hR2 : ((R ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 - δ) := by
    push_cast
    calc (R : ℝ) ^ 2 ≤ ((M : ℝ) ^ ρ) ^ 2 := by gcongr
      _ = (M : ℝ) ^ (1 - δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; congr 1; simp only [δ]; push_cast
          ring
  have hR2M' : ((R ^ 2 : ℕ) : ℝ) ≤ M :=
    hR2.trans ((hmono (1 - δ) 1 (by linarith)).trans (by rw [Real.rpow_one]))
  have hR2M : R ^ 2 ≤ M := by exact_mod_cast hR2M'
  -- `N = ⌊M/Q⌋`
  have hMQ : (M : ℝ) / Q = (M : ℝ) ^ (1 - δ / 3) := by
    rw [Real.rpow_sub hM0, Real.rpow_one]
  have hMQ1 : 1 ≤ (M : ℝ) / Q := by
    rw [hMQ]; exact Real.one_le_rpow hM1 (by linarith)
  have hMQ' : (M : ℝ) / Q ≤ M := div_le_self hM0.le (by linarith)
  set N := ⌊(M : ℝ) / Q⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hMQ1)
  have hNle : (N : ℝ) ≤ (M : ℝ) / Q := Nat.floor_le (by positivity)
  have hNlt : (M : ℝ) / Q < N + 1 := Nat.lt_floor_add_one _
  -- Dirichlet's approximation `θ ≈ b/r`, `r ≤ N`
  obtain ⟨q₀, hq₀, hq₀N⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (n := N) (by omega)
  set r := q₀.den
  set b := q₀.num
  have hr0 : 0 < r := q₀.den_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hb : IsCoprime b (r : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 q₀.reduced
  have hθ : |θ - b / r| ≤ 1 / ((N + 1) * r) := by
    have : ((q₀ : ℚ) : ℝ) = (b : ℝ) / r := Rat.cast_def q₀
    rw [← this]; exact_mod_cast hq₀
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hq₀N
  -- reduce to an error term
  suffices herr : ‖expSum (sieveWeight W B R) M θ - expSum (fun _ => 1) M θ‖ ≤
      3 / ((w : ℝ) - 1) * M + K * (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 by
    have := hM₂ M (le_of_max_le_right hM)
    linarith
  have hL1 : 1 ≤ 1 + Real.log M := by linarith
  have hLsq : 1 + Real.log M ≤ (1 + Real.log M) ^ 2 := by nlinarith
  have hE0 : 0 ≤ (M : ℝ) ^ (1 - δ / 4) := by positivity
  by_cases hmaj : (r : ℝ) ≤ Q
  · ---------------- major arcs
    have hθ' : |θ - b / r| ≤ 1 / (2 * (R : ℝ) ^ 2 * r) := by
      refine hθ.trans ?_
      have h2R : 2 * (R : ℝ) ^ 2 ≤ N + 1 := by
        have hQQ : (M : ℝ) ^ (1 - δ / 3) = (M : ℝ) ^ (1 - δ) * (Q * Q) := by
          simp only [Q]; rw [hadd, hadd]; congr 1; ring
        have h9 : (9 : ℝ) ≤ Q * Q := by nlinarith
        have hpos : 0 ≤ (M : ℝ) ^ (1 - δ) := by positivity
        have hR2' : (R : ℝ) ^ 2 ≤ (M : ℝ) ^ (1 - δ) := by
          have := hR2; push_cast at this; exact this
        have : 2 * (M : ℝ) ^ (1 - δ) ≤ (M : ℝ) ^ (1 - δ) * (Q * Q) := by nlinarith
        rw [← hQQ, ← hMQ] at this
        linarith
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right h2R hr'.le
    have h := norm_expSum_sub_le_major W B R M w hR1 hB (by omega) hwW θ hr0 hb hθ'
    refine h.trans (add_le_add le_rfl ?_)
    have hexp : ((M : ℝ) ^ (1 - δ)) * ((M : ℝ) ^ ε * (M : ℝ) ^ ε) * Q ≤
        (M : ℝ) ^ (1 - δ / 4) := by
      rw [hεε]; simp only [Q]; rw [hadd, hadd]; apply hmono; linarith
    have hK : 12 * C3 * Cτ ≤ K := by
      show 12 * C3 * Cτ ≤ 12 * C3 * Cτ + 192 * CG * (1 + Real.log W) * Cτ ^ 2 + 1
      have : 0 ≤ 192 * CG * (1 + Real.log W) * Cτ ^ 2 := by positivity
      linarith
    refine (major_sum_le hR2M hR2 hε hC3 hCτ h3 hτ hmaj (by linarith) hM1 hexp).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hE0) (by positivity)
  · ---------------- minor arcs
    have hrQ : Q < r := lt_of_not_ge hmaj
    have hr3 : 2 * 1 < r := by
      have : (3 : ℝ) < r := by linarith
      have : 3 < r := by exact_mod_cast this
      omega
    have hθr : |θ - b / r| ≤ 1 / (r : ℝ) ^ 2 := by
      refine hθ.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hr'.le
    -- `|D_M(θ)| ≤ r ≤ M^{1 - δ/3}`
    have hD : ‖expSum (fun _ => 1) M θ‖ ≤ (M : ℝ) ^ (1 - δ / 3) := by
      have hd := distZ_mul_gt hr0 hb hθr (e := 1) le_rfl hr3
      rw [Nat.cast_one, one_mul] at hd
      have hpos : 0 < 2 * distZ θ := by
        have : (0 : ℝ) < 1 / (2 * r) := by positivity
        linarith
      refine (norm_expSum_one_le M θ).trans ((minInv_le_inv hpos).trans ?_)
      rw [← hMQ]
      have : 1 / (2 * distZ θ) ≤ r := by
        rw [div_le_iff₀ hpos]; rw [div_lt_iff₀ (by positivity)] at hd; linarith
      linarith
    have hrM : r ≤ M := by
      have : (r : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have hX : 2 * (M : ℝ) / r + ((R ^ 2 : ℕ) : ℝ) + r ≤ 4 * (M : ℝ) ^ (1 - δ / 3) := by
      have h1 : 2 * (M : ℝ) / r ≤ 2 * ((M : ℝ) / Q) := by
        rw [mul_div_assoc]; gcongr
      have h2 : ((R ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 - δ / 3) :=
        hR2.trans (hmono (1 - δ) (1 - δ / 3) (by linarith))
      rw [hMQ] at h1 hNle
      linarith
    have hν := minor_nu_le hW hB hR1 hR2M hr0 hrM hb hθr hCτ hτ hε (hGl W R hW hR1) hCG hX
    rw [hεε] at hν
    have hexp : (M : ℝ) ^ (δ / 12) * (M : ℝ) ^ (1 - δ / 3) ≤ (M : ℝ) ^ (1 - δ / 4) := by
      rw [hadd]; exact hmono _ _ (by linarith)
    set A := 192 * CG * (1 + Real.log W) * Cτ ^ 2
    have hA : 0 ≤ A := by positivity
    have hL2 : 0 ≤ (1 + Real.log M) ^ 2 := by positivity
    have hν' : ‖expSum (sieveWeight W B R) M θ‖ ≤
        A * (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := by
      refine hν.trans ?_
      have := mul_le_mul_of_nonneg_left hexp hA
      exact mul_le_mul_of_nonneg_right (by linarith) hL2
    have hD' : (M : ℝ) ^ (1 - δ / 3) ≤ (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := by
      have h1 := hmono (1 - δ / 3) (1 - δ / 4) (by linarith)
      have h2 : (M : ℝ) ^ (1 - δ / 4) ≤ (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 :=
        le_mul_of_one_le_right hE0 (one_le_pow₀ hL1)
      exact h1.trans h2
    have hw0 : 0 ≤ 3 / ((w : ℝ) - 1) * M := by
      have : (5 : ℝ) ≤ w := by exact_mod_cast hw
      exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) hM0.le
    have hK : A + 1 ≤ K := by
      show A + 1 ≤ 12 * C3 * Cτ + A + 1
      rw [add_assoc]; exact le_add_of_nonneg_left (by positivity)
    have hP : 0 ≤ (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := by positivity
    have hfin : (A + 1) * ((M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2) ≤
        K * ((M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2) :=
      mul_le_mul_of_nonneg_right hK hP
    calc ‖expSum (sieveWeight W B R) M θ - expSum (fun _ => 1) M θ‖
        ≤ ‖expSum (sieveWeight W B R) M θ‖ + ‖expSum (fun _ => 1) M θ‖ := norm_sub_le _ _
      _ ≤ A * (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 +
            (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := add_le_add hν' (hD.trans hD')
      _ = (A + 1) * ((M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2) := by ring
      _ ≤ K * ((M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2) := hfin
      _ = 0 + K * (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := by ring
      _ ≤ 3 / ((w : ℝ) - 1) * M + K * (M : ℝ) ^ (1 - δ / 4) * (1 + Real.log M) ^ 2 := by
          gcongr

end TopComb.NumberTheory.ThreePrimeWindows
