module

public import TopComb.NumberTheory.ThreePrimeWindows.Sieve
public import TopComb.NumberTheory.ThreePrimeWindows.DivisorBound
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Size of the sieve normalisation `G_W(R)`

* `TopComb.NumberTheory.ThreePrimeWindows.sieveG_ge_log`: `G_W(R) ≥ (φ(W)/W) log R`;
* `TopComb.NumberTheory.ThreePrimeWindows.sieveG_le_log`: `(W/φ(W)) G_W(R) ≤ C (1 + log(RW))`
  with an absolute constant `C`.

The lower bound compares `Σ_{n ≤ R} 1/n ≥ log R` with `G_W(R)`: the integers `n ≤ R` whose
radical has `W`-coprime part `q` contribute at most `(1/q) ∏_{p ∣ qW} (1 - 1/p)⁻¹ =
(W/φ(W)) h_W(q)` (Euler product over the `qW`-factored numbers). The upper bound uses
`(W/φ(W)) G_W(R) ≤ Σ_{l ∣ W} h_1(l) G_W(R) ≤ G_1(RW)` and
`G_1(x) ≤ (1 + log x) Σ_k h_1(k)/k`, where the last sum converges by the divisor bound.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Lemma 3.4 and Appendix A (the bounds `G_W(R) ≍ (φ(W)/W)^{-1}`-normalised
  `log R`).
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- `n/φ(n) = ∏_{p ∣ n} p/(p - 1)`. -/
theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hφ : (n.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero hn); positivity
  have hcast : ∏ p ∈ n.primeFactors, (((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have h' : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      n * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h2 := congrArg (fun t : ℕ => (t : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h2
    rw [← hcast]; exact h2
  have hne : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ hne, mul_comm (∏ p ∈ n.primeFactors, (p : ℝ))]
  linarith

/-- Euler product bound: the reciprocals of finitely many `s`-factored numbers sum to at most
`∏_{p ∈ s} (1 - 1/p)⁻¹`. -/
theorem sum_inv_le_prod_of_factoredNumbers (s T : Finset ℕ)
    (hT : ∀ m ∈ T, m ∈ Nat.factoredNumbers s) :
    ∑ m ∈ T, (m : ℝ)⁻¹ ≤ ∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hgeom : ∀ {p : ℕ}, p.Prime → ∑' n : ℕ, (((p ^ n : ℕ) : ℝ))⁻¹ = (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp_rw [Nat.cast_pow, ← inv_pow]
    exact tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖(((p ^ n : ℕ) : ℝ))⁻¹‖) := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp_rw [Nat.cast_pow, ← inv_pow, norm_pow, norm_inv, Real.norm_natCast]
    exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (n : ℝ)⁻¹) (by simp) (fun {m n} _ => by push_cast; rw [mul_inv])
    hsum s).2
  rw [Finset.prod_congr rfl fun p hp => hgeom (Finset.mem_filter.1 hp).2] at h
  have := sum_le_hasSum (T.subtype (· ∈ Nat.factoredNumbers s)) (fun _ _ => by positivity) h
  rwa [Finset.sum_subtype_of_mem (f := fun n : ℕ => (n : ℝ)⁻¹) hT] at this

/-- The product of the prime factors of `n` not dividing `W`. -/
def radCoprime (W n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with ¬ p ∣ W, p

theorem radCoprime_dvd (W n : ℕ) : radCoprime W n ∣ ∏ p ∈ n.primeFactors, p :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem squarefree_radCoprime (W n : ℕ) : Squarefree (radCoprime W n) :=
  (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd (radCoprime_dvd W n)

theorem radCoprime_dvd_self (W n : ℕ) : radCoprime W n ∣ n :=
  (radCoprime_dvd W n).trans (Nat.prod_primeFactors_dvd n)

theorem radCoprime_coprime (W n : ℕ) : (radCoprime W n).Coprime W :=
  Nat.Coprime.prod_left fun _ hp => (Nat.Prime.coprime_iff_not_dvd
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)).2 (Finset.mem_filter.1 hp).2

theorem radCoprime_pos (W n : ℕ) : 0 < radCoprime W n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

theorem div_radCoprime_mem_factoredNumbers {W n : ℕ} (hW : W ≠ 0) (hn : n ≠ 0) :
    n / radCoprime W n ∈ Nat.factoredNumbers (radCoprime W n * W).primeFactors := by
  rw [Nat.mem_factoredNumbers']
  intro p hp hpd
  have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd (radCoprime_dvd_self W n))
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, Nat.mul_ne_zero (radCoprime_pos W n).ne' hW⟩
  by_cases hpW : p ∣ W
  · exact hpW.mul_left _
  · apply Dvd.dvd.mul_right
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩, hpW⟩)

/-- `G_W(R) ≥ (φ(W)/W) log R`. -/
theorem sieveG_ge_log (W R : ℕ) (hW : 1 ≤ W) (hR : 1 ≤ R) :
    (W.totient : ℝ) / W * Real.log R ≤ sieveG W R := by
  have hW0 : W ≠ 0 := by omega
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  -- `log R ≤ Σ_{n ≤ R} 1/n`
  have hlog : Real.log R ≤ ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
    have h1 := log_add_one_le_harmonic R
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    have : Real.log R ≤ Real.log ((R : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast hR) (by linarith)
    linarith
  -- `Σ_{n ≤ R} 1/n ≤ (W/φ(W)) G_W(R)`
  have hmaps : ∀ n ∈ Icc 1 R, radCoprime W n ∈ Icc 1 R := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨radCoprime_pos W n, (Nat.le_of_dvd (by omega) (radCoprime_dvd_self W n)).trans hn.2⟩
  have hsum : ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ ≤ (W / W.totient) * sieveG W R := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, sieveG, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    set F := (Icc 1 R).filter fun n => radCoprime W n = q
    rcases F.eq_empty_or_nonempty with hF | ⟨n₀, hn₀⟩
    · rw [hF, Finset.sum_empty]
      exact mul_nonneg (by positivity) (sieveH_nonneg W q)
    have hq₀ := (Finset.mem_filter.1 hn₀).2
    have hqs : Squarefree q := hq₀ ▸ squarefree_radCoprime W n₀
    have hqW : q.Coprime W := hq₀ ▸ radCoprime_coprime W n₀
    have hq0 : 0 < q := hq₀ ▸ radCoprime_pos W n₀
    have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq0
    rw [sieveH_of_squarefree hqs hqW]
    have hdvd : ∀ n ∈ F, q ∣ n := fun n hn =>
      (Finset.mem_filter.1 hn).2 ▸ radCoprime_dvd_self W n
    have hinj : Set.InjOn (· / q) (F : Set ℕ) := by
      intro n hn n' hn' h
      simp only at h
      rw [← Nat.div_mul_cancel (hdvd n hn), ← Nat.div_mul_cancel (hdvd n' hn'), h]
    calc ∑ n ∈ F, (n : ℝ)⁻¹ = ∑ n ∈ F, (q : ℝ)⁻¹ * ((n / q : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd n hn)]
      _ = (q : ℝ)⁻¹ * ∑ m ∈ F.image (· / q), (m : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ (q : ℝ)⁻¹ * ∏ p ∈ (q * W).primeFactors with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
          gcongr
          apply sum_inv_le_prod_of_factoredNumbers
          intro m hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
          have hnq := (Finset.mem_filter.1 hn).2
          have hn0 : n ≠ 0 := by have := (Finset.mem_filter.1 hn).1; simp at this; omega
          rw [← hnq]
          exact div_radCoprime_mem_factoredNumbers hW0 hn0
      _ = (q : ℝ)⁻¹ * (((q * W : ℕ) : ℝ) / (q * W).totient) := by
          rw [div_totient_eq_prod (Nat.mul_ne_zero hq0.ne' hW0), Finset.filter_true_of_mem
            fun p hp => Nat.prime_of_mem_primeFactors hp]
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
          field_simp
      _ = W / W.totient * (1 / q.totient) := by
          rw [Nat.totient_mul hqW]
          push_cast
          field_simp
  have hpos : 0 ≤ (W.totient : ℝ) / W := by positivity
  calc (W.totient : ℝ) / W * Real.log R ≤ (W.totient : ℝ) / W * ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
        gcongr
    _ ≤ (W.totient : ℝ) / W * ((W / W.totient) * sieveG W R) := by gcongr
    _ = sieveG W R := by field_simp

/-- `W/φ(W) ≤ Σ_{l ∣ W} h_1(l)` (equality holds; the radical of `W` is used). -/
theorem div_totient_le_sum_divisors_sieveH (W : ℕ) (hW : W ≠ 0) :
    (W : ℝ) / W.totient ≤ ∑ l ∈ W.divisors, sieveH 1 l := by
  set r := ∏ p ∈ W.primeFactors, p
  have hr : Squarefree r := Nat.squarefree_prod_primeFactors W
  have hrW : r ∣ W := Nat.prod_primeFactors_dvd W
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrr : (W : ℝ) / W.totient = r / r.totient := by
    rw [div_totient_eq_prod hW, div_totient_eq_prod hr0, Nat.primeFactors_prod_primeFactors]
  rw [hrr, ← sum_divisors_sieveH hr (Nat.coprime_one_right r)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hW hrW)
    fun l _ _ => sieveH_nonneg 1 l

/-- `Σ_{l ∣ W} h_1(l) · G_W(R) ≤ G_1(W R)`. -/
theorem sum_divisors_sieveH_mul_sieveG_le (W R : ℕ) (hW : 0 < W) :
    (∑ l ∈ W.divisors, sieveH 1 l) * sieveG W R ≤ sieveG 1 (W * R) := by
  rw [sieveG, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsplit : ∑ p ∈ W.divisors ×ˢ Icc 1 R, sieveH 1 p.1 * sieveH W p.2 =
      ∑ p ∈ (W.divisors ×ˢ Icc 1 R).filter (fun p => p.2.Coprime W), sieveH 1 (p.1 * p.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with h
    · have h' := sieveH_mul_right_of_coprime (W := 1) h
      rw [one_mul] at h'
      rw [h', sieveH_mul]
      exact Nat.Coprime.coprime_dvd_left
        (Nat.dvd_of_mem_divisors (Finset.mem_product.1 hp).1) h.symm
    · rw [sieveH_of_not_coprime h, mul_zero]
  rw [hsplit]
  exact sum_divisors_mul_coprime_le _ (sieveH_nonneg 1) hW R

/-- `h_1(k) ≤ τ(k)/k`. -/
theorem sieveH_one_le_card_divisors_div (k : ℕ) :
    sieveH 1 k ≤ (k.divisors.card : ℝ) / k := by
  by_cases hk : Squarefree k
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
    have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk0
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [sieveH_of_squarefree hk (Nat.coprime_one_right k)]
    have h := sum_divisors_inv_totient hk
    have hle : ∑ l ∈ k.divisors, (1 : ℝ) / l.totient ≤ k.divisors.card := by
      calc ∑ l ∈ k.divisors, (1 : ℝ) / l.totient ≤ ∑ l ∈ k.divisors, (1 : ℝ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have : (1 : ℝ) ≤ l.totient := by
              exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_mem_divisors hl)
            rw [div_le_one (by linarith)]; exact this
        _ = k.divisors.card := by simp
    rw [h] at hle
    rw [div_le_div_iff₀ hφ hk']
    rw [div_le_iff₀ hφ] at hle
    linarith
  · rw [sieveH_of_not_squarefree hk]; positivity

/-- `G_1(x) ≤ C (1 + log x)`. -/
theorem sieveG_one_le_log : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
    sieveG 1 x ≤ C * (1 + Real.log x) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (ε := 1 / 2) (by norm_num)
  have hsumm : Summable (fun k : ℕ => ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  set Z := ∑' k : ℕ, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hZ1 : 1 ≤ Z := by
    have := hsumm.sum_le_tsum {1} (fun k _ => by positivity)
    simpa using this
  refine ⟨Cτ * Z, by positivity, fun x hx => ?_⟩
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  -- step 1: `h_1(m) ≤ (1/m) Σ_{k ∣ m} h_1(k)`
  have hstep : ∀ m ∈ Icc 1 x, sieveH 1 m ≤ ∑ k ∈ m.divisors, sieveH 1 k / m := by
    intro m hm
    by_cases hms : Squarefree m
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hms.ne_zero
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 hm0
      rw [← Finset.sum_div, sum_divisors_sieveH hms (Nat.coprime_one_right m),
        sieveH_of_squarefree hms (Nat.coprime_one_right m)]
      apply le_of_eq
      field_simp
    · rw [sieveH_of_not_squarefree hms]
      exact Finset.sum_nonneg fun k _ => div_nonneg (sieveH_nonneg 1 k) (Nat.cast_nonneg _)
  -- step 2: exchange the order of summation
  have hswap : ∑ m ∈ Icc 1 x, ∑ k ∈ m.divisors, sieveH 1 k / m =
      ∑ k ∈ Icc 1 x, ∑ m ∈ (Icc 1 x).filter (k ∣ ·), sieveH 1 k / m := by
    apply Finset.sum_comm'
    intro m k
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, Nat.pos_of_dvd_of_pos h3 (by omega),
        (Nat.le_of_dvd (by omega) h3).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩
  -- step 3: the multiples of `k`
  have hmult : ∀ k ∈ Icc 1 x, ∑ m ∈ (Icc 1 x).filter (k ∣ ·), (m : ℝ)⁻¹ ≤
      (k : ℝ)⁻¹ * (1 + Real.log x) := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Icc.1 hk).1
    have hsub : (Icc 1 x).filter (k ∣ ·) ⊆ (Icc 1 (x / k)).image (k * ·) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hm
      refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp at h1
        · exact hj
      · exact (Nat.le_div_iff_mul_le hk0).2 (by rw [mul_comm]; exact h2)
    have hinj : Set.InjOn (k * ·) (Icc 1 (x / k) : Set ℕ) := fun a _ b _ h =>
      Nat.eq_of_mul_eq_mul_left hk0 h
    calc ∑ m ∈ (Icc 1 x).filter (k ∣ ·), (m : ℝ)⁻¹
        ≤ ∑ m ∈ (Icc 1 (x / k)).image (k * ·), (m : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (k : ℝ)⁻¹ * ∑ j ∈ Icc 1 (x / k), (j : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [mul_inv]
      _ ≤ (k : ℝ)⁻¹ * (1 + Real.log x) := by
          gcongr
          have h1 := harmonic_le_one_add_log (x / k)
          rw [harmonic_eq_sum_Icc] at h1
          push_cast at h1
          have hl : Real.log ((x / k : ℕ) : ℝ) ≤ Real.log x := by
            rcases Nat.eq_zero_or_pos (x / k) with h0 | h0
            · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogx
            · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self x k)
          linarith
  -- step 4: `Σ_k h_1(k)/k ≤ Cτ Z`
  have hconv : ∑ k ∈ Icc 1 x, sieveH 1 k / k ≤ Cτ * Z := by
    calc ∑ k ∈ Icc 1 x, sieveH 1 k / k ≤ ∑ k ∈ Icc 1 x, Cτ * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (Finset.mem_Icc.1 hk).1
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
          have h1 := sieveH_one_le_card_divisors_div k
          have h2 := hτ k hk1
          have h3 : sieveH 1 k / k ≤ Cτ * (k : ℝ) ^ (1 / 2 : ℝ) / k / k := by
            gcongr
            exact h1.trans (by gcongr)
          refine h3.trans (le_of_eq ?_)
          have e1 : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ 2 := by
            rw [← Real.rpow_add hk']; norm_num
          have e2 : (0 : ℝ) < (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
          field_simp
          linear_combination e1
      _ = Cτ * ∑ k ∈ Icc 1 x, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ Cτ * Z := by
          gcongr
          exact hsumm.sum_le_tsum _ fun k _ => by positivity
  calc sieveG 1 x ≤ ∑ m ∈ Icc 1 x, ∑ k ∈ m.divisors, sieveH 1 k / m := Finset.sum_le_sum hstep
    _ = ∑ k ∈ Icc 1 x, sieveH 1 k * ∑ m ∈ (Icc 1 x).filter (k ∣ ·), (m : ℝ)⁻¹ := by
        rw [hswap]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ ≤ ∑ k ∈ Icc 1 x, sieveH 1 k * ((k : ℝ)⁻¹ * (1 + Real.log x)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact mul_le_mul_of_nonneg_left (hmult k hk) (sieveH_nonneg 1 k)
    _ = (∑ k ∈ Icc 1 x, sieveH 1 k / k) * (1 + Real.log x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_eq_mul_inv]; ring
    _ ≤ Cτ * Z * (1 + Real.log x) := by gcongr

/-- `(W/φ(W)) G_W(R) ≤ C (1 + log(R W))` with an absolute constant `C`. -/
theorem sieveG_le_log : ∃ C : ℝ, 0 < C ∧ ∀ W R : ℕ, 1 ≤ W → 1 ≤ R →
    (W : ℝ) / W.totient * sieveG W R ≤ C * (1 + Real.log ((R : ℝ) * W)) := by
  obtain ⟨C, hC, hG⟩ := sieveG_one_le_log
  refine ⟨C, hC, fun W R hW hR => ?_⟩
  calc (W : ℝ) / W.totient * sieveG W R ≤ (∑ l ∈ W.divisors, sieveH 1 l) * sieveG W R := by
        gcongr
        · exact sieveG_nonneg W R
        · exact div_totient_le_sum_divisors_sieveH W (by omega)
    _ ≤ sieveG 1 (W * R) := sum_divisors_sieveH_mul_sieveG_le W R (by omega)
    _ ≤ C * (1 + Real.log ((W * R : ℕ) : ℝ)) := hG _ (Nat.one_le_iff_ne_zero.2 (by positivity))
    _ = C * (1 + Real.log ((R : ℝ) * W)) := by push_cast; rw [mul_comm (W : ℝ)]

end TopComb.NumberTheory.ThreePrimeWindows
