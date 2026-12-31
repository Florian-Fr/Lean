module

public import TopComb.NumberTheory.ThreePrimeWindows.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The enveloping sieve for one linear form: elementary properties

For the linear form `F(j) = W j + B` and the Selberg weights of Green–Tao (Lemma 7.8 of the
source, `k = 1`), with `h_W(q) = μ(q)²/φ(q)` for `q` coprime to `W`, `G_W(R) = Σ_{q ≤ R} h_W(q)`,
`λ_d = μ(d) (d/φ(d)) G_{Wd}(⌊R/d⌋) / G_W(R)` and `β_R(j) = G_W(R) (Σ_{d ∣ F(j), d ≤ R} λ_d)²`:

* `one_le_sieveG`: `G_W(R) ≥ 1` for `R ≥ 1`;
* `sieveLambda_one`, `abs_sieveLambda_le_one`: `λ_1 = 1` and `|λ_d| ≤ 1` (Green–Tao,
  Lemma 7.9), from `G_W(R) ≥ (d/φ(d)) G_{Wd}(⌊R/d⌋)` for squarefree `d` coprime to `W`;
* `sieveLambda_eq_sum`: `λ_d = d Σ_{m ≤ R/d} μ(m) y_{dm}` with `y_l = μ(l) h_W(l)/G_W(R)`
  (`sieveY`), the Selberg diagonalisation used for the Fourier expansion;
* `sieveWeight_nonneg`, `sieveWeight_of_prime` (`β_R(j) = G_W(R)` when `F(j)` is a prime
  `> R`, Green–Tao Lemma 7.5), `primeWeight_le_sieveWeight`, `sieveWeight_eq_sum_lcm`
  (`β_R(j) = G_W(R) Σ_{d₁,d₂ ≤ R} λ_{d₁} λ_{d₂} 1_{[d₁,d₂] ∣ F(j)}`) and `sieveWeight_le`
  (`β_R(j) ≤ G_W(R) τ(F(j))²`).

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Section 3 and Appendix A (Lemmas 7.5, 7.8, 7.9).
* O. Ramaré, I. Ruzsa, *Additive properties of dense subsets of sifted sequences*, J. Théor.
  Nombres Bordeaux 13 (2001).
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TopComb.NumberTheory.ThreePrimeWindows

/-! ### The density `h_W` -/

theorem sieveH_nonneg (W q : ℕ) : 0 ≤ sieveH W q := by
  unfold sieveH; split_ifs <;> positivity

@[simp] theorem sieveH_one (W : ℕ) : sieveH W 1 = 1 := by simp [sieveH]

theorem sieveH_of_not_coprime {W q : ℕ} (h : ¬ q.Coprime W) : sieveH W q = 0 := by
  simp [sieveH, h]

theorem sieveH_of_not_squarefree {W q : ℕ} (h : ¬ Squarefree q) : sieveH W q = 0 := by
  simp [sieveH, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem sieveH_of_squarefree {W q : ℕ} (hq : Squarefree q) (hW : q.Coprime W) :
    sieveH W q = 1 / (q.totient : ℝ) := by
  have : ((μ q : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
  simp [sieveH, hW, this]

theorem squarefree_coprime_of_sieveH_ne_zero {W q : ℕ} (h : sieveH W q ≠ 0) :
    Squarefree q ∧ q.Coprime W :=
  ⟨by_contra fun h' => h (sieveH_of_not_squarefree h'),
    by_contra fun h' => h (sieveH_of_not_coprime h')⟩

theorem sieveH_mul {W m n : ℕ} (h : m.Coprime n) :
    sieveH W (m * n) = sieveH W m * sieveH W n := by
  unfold sieveH
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  by_cases hm : m.Coprime W
  · by_cases hn : n.Coprime W
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.2 ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn]
      push_cast
      ring
    · rw [ite_eq_right (fun h' => hn (Nat.Coprime.coprime_dvd_left (dvd_mul_left n m) h')),
        ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h' => hm (Nat.Coprime.coprime_dvd_left (dvd_mul_right m n) h')),
      ite_eq_right hm, zero_mul]

theorem moebius_sq_mul_sieveH (W q : ℕ) : ((μ q : ℤ) : ℝ) ^ 2 * sieveH W q = sieveH W q := by
  by_cases hq : Squarefree q
  · have : ((μ q : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    rw [this, one_mul]
  · simp [sieveH_of_not_squarefree hq]

theorem sieveH_mul_totient {W q : ℕ} (h : sieveH W q ≠ 0) : sieveH W q * q.totient = 1 := by
  obtain ⟨hq, hW⟩ := squarefree_coprime_of_sieveH_ne_zero h
  have : (q.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero hq.ne_zero)
    positivity
  rw [sieveH_of_squarefree hq hW, one_div, inv_mul_cancel₀ this]

theorem sieveH_le_one (W q : ℕ) : sieveH W q ≤ 1 := by
  by_cases h : sieveH W q = 0
  · rw [h]; exact zero_le_one
  · have h1 := sieveH_mul_totient h
    have h2 : (1 : ℝ) ≤ q.totient := by
      obtain ⟨hq, -⟩ := squarefree_coprime_of_sieveH_ne_zero h
      exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hq.ne_zero)
    nlinarith [sieveH_nonneg W q]

theorem sieveH_mul_right_of_coprime {W d q : ℕ} (h : q.Coprime d) :
    sieveH (W * d) q = sieveH W q := by
  unfold sieveH
  by_cases hW : q.Coprime W
  · rw [ite_eq_left (Nat.Coprime.mul_right hW h), ite_eq_left hW]
  · rw [ite_eq_right (fun h' => hW (Nat.Coprime.coprime_dvd_right (dvd_mul_right W d) h')),
      ite_eq_right hW]

theorem sieveH_mul_right_of_not_coprime {W d q : ℕ} (h : ¬ q.Coprime d) :
    sieveH (W * d) q = 0 := by
  rw [sieveH, ite_eq_right (fun h' => h (Nat.Coprime.coprime_dvd_right (dvd_mul_left d W) h'))]

theorem sieveH_mul_right_le (W d q : ℕ) : sieveH (W * d) q ≤ sieveH W q := by
  by_cases h : q.Coprime d
  · rw [sieveH_mul_right_of_coprime h]
  · rw [sieveH_mul_right_of_not_coprime h]; exact sieveH_nonneg W q

/-! ### The normalisation `G_W(R)` -/

theorem sieveG_nonneg (W R : ℕ) : 0 ≤ sieveG W R :=
  Finset.sum_nonneg fun q _ => sieveH_nonneg W q

theorem one_le_sieveG (W R : ℕ) (hR : 1 ≤ R) : 1 ≤ sieveG W R := by
  unfold sieveG
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hR, sieveH_one]
  linarith [Finset.sum_nonneg fun q (_ : q ∈ Ioc 1 R) => sieveH_nonneg W q]

theorem sieveG_pos (W R : ℕ) (hR : 1 ≤ R) : 0 < sieveG W R :=
  lt_of_lt_of_le one_pos (one_le_sieveG W R hR)

theorem sieveG_mono (W : ℕ) {R R' : ℕ} (h : R ≤ R') : sieveG W R ≤ sieveG W R' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    fun q _ _ => sieveH_nonneg W q

/-- For squarefree `d`: `Σ_{l ∣ d} 1/φ(l) = d/φ(d)` (from `φ(d) = φ(l) φ(d/l)` and
`Σ_{m ∣ d} φ(m) = d`). -/
theorem sum_divisors_inv_totient {d : ℕ} (hd : Squarefree d) :
    ∑ l ∈ d.divisors, (1 : ℝ) / l.totient = d / d.totient := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hφ : (d.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero hd0); positivity
  rw [eq_div_iff hφ, Finset.sum_mul]
  have : ∀ l ∈ d.divisors, (1 : ℝ) / l.totient * d.totient = (d / l).totient := by
    intro l hl
    have hl' := Nat.dvd_of_mem_divisors hl
    have hl0 : l ≠ 0 := fun h => hd0 (by rw [h] at hl'; exact Nat.eq_zero_of_zero_dvd hl')
    have hcop : l.Coprime (d / l) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' hl']
    have hlφ : (l.totient : ℝ) ≠ 0 := by
      have := Nat.totient_pos.2 (Nat.pos_of_ne_zero hl0); positivity
    conv_lhs => rw [← Nat.mul_div_cancel' hl', Nat.totient_mul hcop]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl this]
  have := Nat.sum_div_divisors d (fun m => (m.totient : ℝ))
  rw [this]
  exact_mod_cast Nat.sum_totient d

theorem sum_divisors_sieveH {W d : ℕ} (hd : Squarefree d) (hdW : d.Coprime W) :
    ∑ l ∈ d.divisors, sieveH W l = d / d.totient := by
  rw [← sum_divisors_inv_totient hd]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Nat.dvd_of_mem_divisors hl
  exact sieveH_of_squarefree (hd.squarefree_of_dvd hl') (Nat.Coprime.coprime_dvd_left hl' hdW)

/-- Every `l m` with `l ∣ d` and `m ≤ Y` coprime to `d` is at most `d Y`, and `l = gcd(lm, d)`:
so a sum of a nonnegative `f` over these products is at most its sum over `[1, d Y]`. -/
theorem sum_divisors_mul_coprime_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {d : ℕ} (hd0 : 0 < d)
    (Y : ℕ) : ∑ p ∈ (d.divisors ×ˢ Icc 1 Y).filter (fun p => p.2.Coprime d), f (p.1 * p.2) ≤
      ∑ n ∈ Icc 1 (d * Y), f n := by
  set S := (d.divisors ×ˢ Icc 1 Y).filter fun p => p.2.Coprime d
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) S := by
    intro p hp p' hp' hpp
    simp only [S, Finset.coe_filter, Finset.mem_product, Nat.mem_divisors, Set.mem_ofPred_eq]
      at hp hp'
    have key : ∀ q : ℕ × ℕ, q.1 ∣ d → q.2.Coprime d → Nat.gcd (q.1 * q.2) d = q.1 := by
      intro q h1 h2
      obtain ⟨e, he⟩ := h1
      conv_rhs => rw [← Nat.mul_one q.1]
      rw [he, Nat.gcd_mul_left]
      congr 1
      exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ he.symm) h2
    have h1 : p.1 = p'.1 := by
      rw [← key p hp.1.1.1 hp.2, ← key p' hp'.1.1.1 hp'.2]
      exact congrArg (Nat.gcd · d) hpp
    have hp1 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1.1 hd0
    have h2 : p.2 = p'.2 := by
      have : p.1 * p.2 = p.1 * p'.2 := by
        have h' := hpp
        simp only at h'
        rw [h', h1]
      exact Nat.eq_of_mul_eq_mul_left hp1 this
    exact Prod.ext h1 h2
  rw [← Finset.sum_image (f := f) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun q _ _ => hf q
  intro q hq
  simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
    Finset.mem_Icc] at hq
  obtain ⟨⟨l, m⟩, ⟨⟨⟨hl, -⟩, hm1, hm2⟩, -⟩, rfl⟩ := hq
  simp only [Finset.mem_Icc]
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl hd0
  exact ⟨Nat.mul_pos hl0 (by omega), Nat.mul_le_mul (Nat.le_of_dvd hd0 hl) hm2⟩

/-- `G_W(R) ≥ (d/φ(d)) G_{Wd}(⌊R/d⌋)` for squarefree `d` coprime to `W` (Green–Tao, proof of
Lemma 7.9): every `l m` with `l ∣ d` and `m ≤ R/d` coprime to `W d` is a squarefree
`q ≤ R` coprime to `W`, and `l = gcd(lm, d)`. -/
theorem div_totient_mul_sieveG_le {W R d : ℕ} (hd : Squarefree d) (hdW : d.Coprime W) :
    (d : ℝ) / d.totient * sieveG (W * d) (R / d) ≤ sieveG W R := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  rw [← sum_divisors_sieveH hd hdW, sieveG, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsplit : ∑ p ∈ d.divisors ×ˢ Icc 1 (R / d), sieveH W p.1 * sieveH (W * d) p.2 =
      ∑ p ∈ (d.divisors ×ˢ Icc 1 (R / d)).filter (fun p => p.2.Coprime d),
        sieveH W (p.1 * p.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with h
    · rw [sieveH_mul_right_of_coprime h, sieveH_mul]
      exact Nat.Coprime.coprime_dvd_left
        (Nat.dvd_of_mem_divisors (Finset.mem_product.1 hp).1) h.symm
    · rw [sieveH_mul_right_of_not_coprime h, mul_zero]
  rw [hsplit]
  refine (sum_divisors_mul_coprime_le _ (sieveH_nonneg W) hd0 _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.mul_div_le R d))
    fun q _ _ => sieveH_nonneg W q

/-! ### The Selberg weights `λ_d` -/

theorem sieveLambda_of_not_coprime {W R d : ℕ} (h : ¬ d.Coprime W) : sieveLambda W R d = 0 := by
  simp [sieveLambda, h]

theorem sieveLambda_of_not_squarefree {W R d : ℕ} (h : ¬ Squarefree d) :
    sieveLambda W R d = 0 := by
  simp [sieveLambda, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem sieveLambda_one (W R : ℕ) (hR : 1 ≤ R) : sieveLambda W R 1 = 1 := by
  have := (sieveG_pos W R hR).ne'
  simp [sieveLambda, this]

/-- `|λ_d| ≤ 1` (Green–Tao, Lemma 7.9). -/
theorem abs_sieveLambda_le_one (W R d : ℕ) (hR : 1 ≤ R) : |sieveLambda W R d| ≤ 1 := by
  by_cases hW : d.Coprime W
  swap
  · rw [sieveLambda_of_not_coprime hW, abs_zero]; exact zero_le_one
  by_cases hd : Squarefree d
  swap
  · rw [sieveLambda_of_not_squarefree hd, abs_zero]; exact zero_le_one
  have hG := sieveG_pos W R hR
  have hmu : |((μ d : ℤ) : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
  rw [sieveLambda, ite_eq_left hW, abs_div, abs_mul, abs_mul, hmu, one_mul, abs_of_pos hG,
    abs_of_nonneg (by positivity), abs_of_nonneg (sieveG_nonneg _ _), div_le_one hG]
  exact div_totient_mul_sieveG_le hd hW

/-- The Selberg coefficients `y_l = μ(l) h_W(l) / G_W(R)`. -/
noncomputable def sieveY (W R l : ℕ) : ℝ := ((μ l : ℤ) : ℝ) * sieveH W l / sieveG W R

theorem abs_sieveY_le (W R l : ℕ) : |sieveY W R l| ≤ sieveH W l / sieveG W R := by
  unfold sieveY
  rw [abs_div, abs_mul, abs_of_nonneg (sieveH_nonneg W l), abs_of_nonneg (sieveG_nonneg W R)]
  apply div_le_div_of_nonneg_right _ (sieveG_nonneg W R)
  have : |((μ l : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  nlinarith [sieveH_nonneg W l]

/-- The Selberg diagonalisation: `λ_d = d Σ_{m ≤ R/d} μ(m) y_{dm}`. -/
theorem sieveLambda_eq_sum (W R d : ℕ) :
    sieveLambda W R d = d * ∑ m ∈ Icc 1 (R / d), ((μ m : ℤ) : ℝ) * sieveY W R (d * m) := by
  unfold sieveY
  by_cases hW : d.Coprime W
  swap
  · rw [sieveLambda_of_not_coprime hW]
    symm
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [sieveH_of_not_coprime (fun h => hW (Nat.Coprime.coprime_dvd_left (dvd_mul_right d m) h))]
    simp
  by_cases hd : Squarefree d
  swap
  · rw [sieveLambda_of_not_squarefree hd]
    symm
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [sieveH_of_not_squarefree (fun h => hd (h.of_mul_left))]
    simp
  have hterm : ∀ m, ((μ m : ℤ) : ℝ) * (((μ (d * m) : ℤ) : ℝ) * sieveH W (d * m) / sieveG W R) =
      ((μ d : ℤ) : ℝ) * sieveH W d * sieveH (W * d) m / sieveG W R := by
    intro m
    by_cases hc : m.Coprime d
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm,
        sieveH_mul hc.symm, sieveH_mul_right_of_coprime hc]
      have h2 := moebius_sq_mul_sieveH W m
      push_cast
      linear_combination (((μ d : ℤ) : ℝ) * sieveH W d / sieveG W R) * h2
    · rw [sieveH_mul_right_of_not_coprime hc]
      have : ¬ Squarefree (d * m) := fun h =>
        hc (Nat.coprime_of_squarefree_mul h).symm
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]
      simp
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum, sieveLambda, ite_eq_left hW, sieveH_of_squarefree hd hW]
  unfold sieveG
  have hmu : ((μ d : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  ring

/-! ### The enveloping sieve `β_R` -/

theorem sieveWeight_nonneg (W B R j : ℕ) : 0 ≤ sieveWeight W B R j :=
  mul_nonneg (sieveG_nonneg W R) (sq_nonneg _)

/-- `β_R(j) = G_W(R)` when `W j + B` is a prime `> R` (Green–Tao, Lemma 7.5). -/
theorem sieveWeight_of_prime {W B R j : ℕ} (hR : 1 ≤ R) (hp : (W * j + B).Prime)
    (hRp : R < W * j + B) : sieveWeight W B R j = sieveG W R := by
  have : (W * j + B).divisors.filter (· ≤ R) = {1} := by
    rw [Nat.Prime.divisors hp]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hd⟩
      · exact h
      · omega
    · rintro rfl; exact ⟨Or.inl rfl, hR⟩
  rw [sieveWeight, this, Finset.sum_singleton, sieveLambda_one W R hR, one_pow, mul_one]

theorem primeWeight_le_sieveWeight {W B R j : ℕ} (hR : 1 ≤ R) (hRp : R < W * j + B) :
    primeWeight W B R j ≤ sieveWeight W B R j := by
  unfold primeWeight
  split_ifs with hp
  · rw [sieveWeight_of_prime hR hp hRp]
  · exact sieveWeight_nonneg W B R j

theorem sum_divisors_filter_sieveLambda (W R n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (· ≤ R), sieveLambda W R d =
      ∑ d ∈ Icc 1 R, if d ∣ n then sieveLambda W R d else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, h'⟩, h⟩
  · rintro ⟨⟨-, h'⟩, h⟩; exact ⟨⟨h, hn.ne'⟩, h'⟩

/-- `β_R(j) = G_W(R) Σ_{d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} 1_{[d₁, d₂] ∣ W j + B}`. -/
theorem sieveWeight_eq_sum_lcm (W B R j : ℕ) (hpos : 0 < W * j + B) :
    sieveWeight W B R j = sieveG W R * ∑ d₁ ∈ Icc 1 R, ∑ d₂ ∈ Icc 1 R,
      sieveLambda W R d₁ * sieveLambda W R d₂ *
        (if Nat.lcm d₁ d₂ ∣ W * j + B then 1 else 0) := by
  rw [sieveWeight, sum_divisors_filter_sieveLambda W R _ hpos, sq, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  by_cases h1 : d₁ ∣ W * j + B <;> by_cases h2 : d₂ ∣ W * j + B <;>
    simp [h1, h2, Nat.lcm_dvd_iff]

/-- `β_R(j) ≤ G_W(R) τ(W j + B)²`. -/
theorem sieveWeight_le (W B R j : ℕ) (hR : 1 ≤ R) :
    sieveWeight W B R j ≤ sieveG W R * ((W * j + B).divisors.card : ℝ) ^ 2 := by
  unfold sieveWeight
  apply mul_le_mul_of_nonneg_left _ (sieveG_nonneg W R)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc |∑ d ∈ (W * j + B).divisors.filter (· ≤ R), sieveLambda W R d|
      ≤ ∑ d ∈ (W * j + B).divisors.filter (· ≤ R), |sieveLambda W R d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (W * j + B).divisors.filter (· ≤ R), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_sieveLambda_le_one W R d hR
    _ = ((W * j + B).divisors.filter (· ≤ R)).card := by simp
    _ ≤ (W * j + B).divisors.card := by
        exact_mod_cast Finset.card_filter_le _ _

end TopComb.NumberTheory.ThreePrimeWindows
