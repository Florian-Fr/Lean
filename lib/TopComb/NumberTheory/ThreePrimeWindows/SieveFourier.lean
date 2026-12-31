module

public import TopComb.NumberTheory.ThreePrimeWindows.EPhase
public import TopComb.NumberTheory.ThreePrimeWindows.SieveCount

/-!
# The exact Fourier expansion of the enveloping sieve

For `F(j) = W j + B` and `β_R` as in `TopComb.NumberTheory.ThreePrimeWindows.Sieve`:

* `ramanujan_sum`: `Σ_{a < l, (a, l) = 1} e(an/l) = Σ_{d ∣ (l, n)} μ(l/d) d`;
* `sum_sieveLambda_eq_sum_ramanujan`: `Σ_{d ∣ n, d ≤ R} λ_d = Σ_{l ≤ R} y_l Σ_{(a, l) = 1} e(an/l)`
  with the Selberg coefficients `y_l = μ(l) h_W(l)/G_W(R)` (Green–Tao, Lemma 7.8, `α_R`);
* `sieveWeight_fourier` (**Green–Tao, Proposition 7.1, `k = 1`; Ramaré–Ruzsa**):
  `β_R(j) = Σ_{q ≤ R²} Σ_{(a, q) = 1} c(q, a) e(-aj/q)` with `c(1, 0) = 1` and
  `|c(q, a)| ≤ 3^ω(q) h_W(q)`.

The coefficient `c(q, a)` collects the pairs `(a₁/l₁, a₂/l₂)` of the expansion of `α_R²` with
`-W (a₁/l₁ + a₂/l₂) ≡ a/q (mod 1)`; its size is bounded in
`TopComb.NumberTheory.ThreePrimeWindows.sum_sieveH_mul_sieveH_le`. The hypothesis that `B` is
coprime to `W` is not needed.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Appendix A (Lemmas 7.1–7.8, Proposition 7.1).
* O. Ramaré, I. Ruzsa, *Additive properties of dense subsets of sifted sequences*, J. Théor.
  Nombres Bordeaux 13 (2001).
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TopComb.NumberTheory.ThreePrimeWindows

/-! ### Ramanujan sums -/

theorem sum_divisors_moebius_complex (n : ℕ) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

/-- Sums over the multiples of `k` in `[0, l)`. -/
theorem sum_range_filter_dvd {M : Type*} [AddCommMonoid M] {k l : ℕ} (hk : 0 < k) (hkl : k ∣ l)
    (g : ℕ → M) : ∑ a ∈ (range l).filter (k ∣ ·), g a = ∑ b ∈ range (l / k), g (k * b) := by
  have : (range l).filter (k ∣ ·) = (range (l / k)).image (k * ·) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, rfl⟩
      exact ⟨b, (Nat.lt_div_iff_mul_lt' hkl b).2 (by simpa [Nat.mul_comm] using ha), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, dvd_mul_right k b⟩
      have := (Nat.lt_div_iff_mul_lt' hkl b).1 hb
      simpa [Nat.mul_comm] using this
  rw [this, Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h]

/-- Sums over the multiples of `d` in `[1, R]`. -/
theorem sum_Icc_filter_dvd {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 0 < d) (R : ℕ)
    (g : ℕ → M) : ∑ l ∈ (Icc 1 R).filter (d ∣ ·), g l = ∑ m ∈ Icc 1 (R / d), g (d * m) := by
  have : (Icc 1 R).filter (d ∣ ·) = (Icc 1 (R / d)).image (d * ·) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact h2)⟩, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at h1
      · exact hm
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd h1, ?_⟩, dvd_mul_right d m⟩
      have := (Nat.le_div_iff_mul_le hd).1 h2
      rw [mul_comm]; exact this
  rw [this, Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h]

/-- **Ramanujan sums.** `Σ_{0 ≤ a < l, (a, l) = 1} e(an/l) = Σ_{d ∣ l, d ∣ n} μ(l/d) d`. -/
theorem ramanujan_sum {l : ℕ} (hl : 0 < l) (n : ℕ) :
    ∑ a ∈ (range l).filter (·.Coprime l), ePhase (a * n / l) =
      ((∑ d ∈ l.divisors.filter (· ∣ n), ((μ (l / d) : ℤ) : ℝ) * d : ℝ) : ℂ) := by
  -- the coprimality indicator as a Möbius sum
  have hind : ∀ a ∈ range l, (if a.Coprime l then ePhase (a * n / l) else 0) =
      ∑ k ∈ l.divisors, if k ∣ a then ((μ k : ℤ) : ℂ) * ePhase (a * n / l) else 0 := by
    intro a _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfil : l.divisors.filter (· ∣ a) = (Nat.gcd a l).divisors := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h3, h1⟩, (Nat.gcd_pos_of_pos_right a hl).ne'⟩
      · rintro ⟨⟨h1, h2⟩, -⟩
        exact ⟨⟨h2, hl.ne'⟩, h1⟩
    rw [hfil, sum_divisors_moebius_complex]
    by_cases h : a.Coprime l
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [Finset.sum_filter, Finset.sum_congr rfl hind, Finset.sum_comm]
  -- each multiple-sum is a full character sum modulo `l/k`
  have hk : ∀ k ∈ l.divisors, ∑ a ∈ range l,
      (if k ∣ a then ((μ k : ℤ) : ℂ) * ePhase (a * n / l) else 0) =
      ((μ k : ℤ) : ℂ) * (if ((l / k : ℕ) : ℤ) ∣ (n : ℤ) then ((l / k : ℕ) : ℂ) else 0) := by
    intro k hk
    have hkl := Nat.dvd_of_mem_divisors hk
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have hlk : 0 < l / k := Nat.div_pos (Nat.le_of_dvd hl hkl) hk0
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_range_filter_dvd hk0 hkl,
      ← sum_range_ePhase (l / k) hlk n]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hl' : (l : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_div hkl hk']
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hk]
  -- reindex `k ↦ l/k`
  set f : ℕ → ℂ := fun d => ((μ (l / d) : ℤ) : ℂ) * (if (d : ℤ) ∣ (n : ℤ) then (d : ℂ) else 0)
  have hre : ∀ k ∈ l.divisors, ((μ k : ℤ) : ℂ) *
      (if ((l / k : ℕ) : ℤ) ∣ (n : ℤ) then ((l / k : ℕ) : ℂ) else 0) = f (l / k) := by
    intro k hk
    simp only [f, Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hl.ne']
  rw [Finset.sum_congr rfl hre, Nat.sum_div_divisors l f]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [f, Int.natCast_dvd_natCast]
  split_ifs <;> simp

/-! ### The expansion of `α_R` -/

/-- `Σ_{d ∣ n, d ≤ R} λ_d = Σ_{l ≤ R} y_l Σ_{d ∣ (l, n)} μ(l/d) d`. -/
theorem sum_sieveLambda_eq (W R n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (· ≤ R), sieveLambda W R d =
      ∑ l ∈ Icc 1 R, sieveY W R l *
        ∑ d ∈ l.divisors.filter (· ∣ n), ((μ (l / d) : ℤ) : ℝ) * d := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := n.divisors.filter (· ≤ R))
    (s' := fun d => (Icc 1 R).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    rw [sum_Icc_filter_dvd hd0, sieveLambda_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.mul_div_cancel_left m hd0]
    ring
  · intro l d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, hn.ne'⟩, (Nat.le_of_dvd (by omega) h3).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, -⟩, -⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, by omega⟩, h4⟩

/-- The reduced fractions `a/q` with `1 ≤ q ≤ N`, as pairs `(q, a)`. -/
def redPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ range N).filter fun p => p.2 < p.1 ∧ p.2.Coprime p.1

theorem mem_redPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ redPairs N ↔ p.1 ∈ Icc 1 N ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  simp only [redPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2, h3⟩

theorem sum_redPairs {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∑ q ∈ Icc 1 N, ∑ a ∈ (range q).filter (·.Coprime q), f q a =
      ∑ p ∈ redPairs N, f p.1 p.2 := by
  rw [redPairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext a
  have := (Finset.mem_Icc.1 hq).2
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩

/-- **The expansion of `α_R`** (Green–Tao, Lemma 7.8):
`Σ_{d ∣ n, d ≤ R} λ_d = Σ_{a/l, l ≤ R} y_l e(an/l)`. -/
theorem sum_sieveLambda_eq_sum_ramanujan (W R n : ℕ) (hn : 0 < n) :
    ((∑ d ∈ n.divisors.filter (· ≤ R), sieveLambda W R d : ℝ) : ℂ) =
      ∑ p ∈ redPairs R, (sieveY W R p.1 : ℂ) * ePhase (p.2 * n / p.1) := by
  rw [sum_sieveLambda_eq W R n hn, ← sum_redPairs R (fun l a => (sieveY W R l : ℂ) *
    ePhase (a * n / l))]
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.mul_sum, ramanujan_sum (Finset.mem_Icc.1 hl).1 n]
  push_cast
  rfl

/-! ### The expansion of `β_R` and its coefficients -/

/-- The frequency `a₁/l₁ + a₂/l₂` of a pair `x = ((l₁, a₁), (l₂, a₂))` of reduced fractions. -/
noncomputable def sieveFreq (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℚ := (x.1.2 : ℚ) / x.1.1 + (x.2.2 : ℚ) / x.2.1

/-- The fractional part of `-W (a₁/l₁ + a₂/l₂)`. -/
noncomputable def sievePsi (W : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℚ :=
  Int.fract (-(W : ℚ) * sieveFreq x)

/-- The reduced fraction `a/q ∈ [0, 1)` equal to `sievePsi W x`, as the pair `(q, a)`. -/
noncomputable def sieveKey (W : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  ((sievePsi W x).den, (sievePsi W x).num.toNat)

/-- The Fourier coefficient `c(q, a)` of `β_R` for `F(j) = W j + B` at the frequency `-a/q`. -/
noncomputable def sieveCoeff (W B R q a : ℕ) : ℂ :=
  ∑ x ∈ (redPairs R ×ˢ redPairs R).filter (fun x => sieveKey W x = (q, a)),
    ((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ) *
      ePhase ((sieveFreq x : ℝ) * B)

theorem sievePsi_add (W : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    ∃ z : ℤ, sievePsi W x + W * sieveFreq x = z :=
  ⟨-⌊-(W : ℚ) * sieveFreq x⌋, by
    rw [sievePsi, ← Int.self_sub_floor]; push_cast; ring⟩

theorem sievePsi_num_nonneg (W : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : 0 ≤ (sievePsi W x).num :=
  Rat.num_nonneg.2 (Int.fract_nonneg _)

theorem sievePsi_eq_key (W : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    sievePsi W x = ((sieveKey W x).2 : ℚ) / (sieveKey W x).1 := by
  rw [sieveKey]
  simp only
  have : (((sievePsi W x).num.toNat : ℕ) : ℚ) = (sievePsi W x).num := by
    exact_mod_cast Int.toNat_of_nonneg (sievePsi_num_nonneg W x)
  rw [this, Rat.num_div_den]

theorem sieveKey_mem_redPairs {W R : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)}
    (hx : x ∈ redPairs R ×ˢ redPairs R) : sieveKey W x ∈ redPairs (R ^ 2) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
  obtain ⟨hl₁, -, -⟩ := mem_redPairs.1 h₁
  obtain ⟨hl₂, -, -⟩ := mem_redPairs.1 h₂
  have hl₁0 := (Finset.mem_Icc.1 hl₁).1
  have hl₂0 := (Finset.mem_Icc.1 hl₂).1
  set ψ := sievePsi W x
  have h0 : 0 ≤ ψ.num := sievePsi_num_nonneg W x
  -- `den ψ ∣ l₁ l₂`
  have hden : ψ.den ∣ x.1.1 * x.2.1 := by
    obtain ⟨z, hz⟩ := sievePsi_add W x
    apply den_dvd_of_mul_eq_int ψ (Nat.mul_pos hl₁0 hl₂0)
      (m := z * (x.1.1 * x.2.1) - W * (x.1.2 * x.2.1 + x.2.2 * x.1.1))
    have h1 : (x.1.1 : ℚ) ≠ 0 := by positivity
    have h2 : (x.2.1 : ℚ) ≠ 0 := by positivity
    have : ψ = z - W * sieveFreq x := by linarith
    rw [this, sieveFreq]
    push_cast
    field_simp
  have hden_le : ψ.den ≤ R ^ 2 := by
    calc ψ.den ≤ x.1.1 * x.2.1 := Nat.le_of_dvd (Nat.mul_pos hl₁0 hl₂0) hden
      _ ≤ R * R := Nat.mul_le_mul (Finset.mem_Icc.1 hl₁).2 (Finset.mem_Icc.1 hl₂).2
      _ = R ^ 2 := (sq R).symm
  have hnum : ψ.num.toNat < ψ.den := by
    have hlt : ψ < 1 := Int.fract_lt_one _
    have hpos : (0 : ℚ) < ψ.den := by exact_mod_cast ψ.den_pos
    have h := Rat.mul_den_eq_num ψ
    have : (ψ.num : ℚ) < ψ.den := by rw [← h]; nlinarith
    have : ψ.num < ψ.den := by exact_mod_cast this
    omega
  rw [mem_redPairs, sieveKey]
  refine ⟨Finset.mem_Icc.2 ⟨ψ.den_pos, hden_le⟩, hnum, ?_⟩
  have e : ψ.num.toNat = ψ.num.natAbs := by omega
  rw [e]
  exact ψ.reduced

/-- `e(a₁n/l₁) e(a₂n/l₂) = e((a₁/l₁ + a₂/l₂) B) e(-a j/q)` for `n = W j + B`, where `a/q` is the
reduced fraction of `-W (a₁/l₁ + a₂/l₂)` modulo `1`. -/
theorem ePhase_mul_ePhase_eq_key (W B j : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    ePhase (x.1.2 * ((W * j + B : ℕ) : ℝ) / x.1.1) *
        ePhase (x.2.2 * ((W * j + B : ℕ) : ℝ) / x.2.1) =
      ePhase ((sieveFreq x : ℝ) * B) *
        ePhase (-(((sieveKey W x).2 : ℝ) * j / (sieveKey W x).1)) := by
  obtain ⟨z, hz⟩ := sievePsi_add W x
  have hψ : ((sieveKey W x).2 : ℝ) * j / (sieveKey W x).1 = ((sievePsi W x : ℚ) : ℝ) * j := by
    rw [sievePsi_eq_key]; push_cast; ring
  have hz' : ((sievePsi W x : ℚ) : ℝ) = z - W * (sieveFreq x : ℝ) := by
    have : ((sievePsi W x : ℚ) : ℝ) + W * (sieveFreq x : ℝ) = z := by exact_mod_cast hz
    linarith
  have hfr : (sieveFreq x : ℝ) = (x.1.2 : ℝ) / x.1.1 + (x.2.2 : ℝ) / x.2.1 := by
    rw [sieveFreq]; push_cast; rfl
  rw [hψ, ← ePhase_add, ← ePhase_add]
  rw [show (x.1.2 : ℝ) * ((W * j + B : ℕ) : ℝ) / x.1.1 + x.2.2 * ((W * j + B : ℕ) : ℝ) / x.2.1 =
      (sieveFreq x : ℝ) * B + -((sievePsi W x : ℝ) * j) + ((z * j : ℤ) : ℝ) by
    rw [hz', hfr]; push_cast; ring, ePhase_add_intCast]

/-- The exact expansion `β_R(j) = Σ_{q ≤ R²} Σ_{(a, q) = 1} c(q, a) e(-aj/q)`. -/
theorem sieveWeight_eq_sum_sieveCoeff (W B R j : ℕ) (hpos : 0 < W * j + B) :
    (sieveWeight W B R j : ℂ) = ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (·.Coprime q),
      sieveCoeff W B R q a * ePhase (-((a : ℝ) * j / q)) := by
  have hα := sum_sieveLambda_eq_sum_ramanujan W R (W * j + B) hpos
  set T := redPairs R ×ˢ redPairs R
  set C : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun x =>
    ((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ) * ePhase ((sieveFreq x : ℝ) * B)
  set E : ℕ × ℕ → ℂ := fun k => ePhase (-((k.2 : ℝ) * j / k.1))
  rw [sum_redPairs (R ^ 2) (fun q a => sieveCoeff W B R q a * ePhase (-((a : ℝ) * j / q)))]
  have hrhs : ∑ p ∈ redPairs (R ^ 2), sieveCoeff W B R p.1 p.2 * ePhase (-((p.2 : ℝ) * j / p.1)) =
      ∑ x ∈ T, C x * E (sieveKey W x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sieveKey W) (t := redPairs (R ^ 2))
      fun x hx => sieveKey_mem_redPairs hx]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sieveCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := (Finset.mem_filter.1 hx).2
    simp only [E, this]
    rfl
  rw [hrhs, sieveWeight, Complex.ofReal_mul, Complex.ofReal_pow, hα, sq, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := ePhase_mul_ePhase_eq_key W B j x
  simp only [C, E]
  push_cast at h ⊢
  linear_combination ((sieveG W R : ℂ) * (sieveY W R x.1.1 : ℂ) * (sieveY W R x.2.1 : ℂ)) * h

/-- `|c(q, a)| ≤ 3^ω(q) h_W(q)` (Green–Tao, Proposition 7.1). -/
theorem norm_sieveCoeff_le (W B R q a : ℕ) :
    ‖sieveCoeff W B R q a‖ ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q := by
  set S := (redPairs R ×ˢ redPairs R).filter (fun x => sieveKey W x = (q, a))
  have hpos : 0 ≤ (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q :=
    mul_nonneg (by positivity) (sieveH_nonneg W q)
  show ‖∑ x ∈ S, _‖ ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · rw [hS, Finset.sum_empty, norm_zero]; exact hpos
  have hmem : ∀ x ∈ S, x ∈ redPairs R ×ˢ redPairs R ∧ sieveKey W x = (q, a) :=
    fun x hx => Finset.mem_filter.1 hx
  have hS : ∀ x ∈ S, x.1.1 ∈ Icc 1 R ∧ x.2.1 ∈ Icc 1 R ∧ x.1.2 < x.1.1 ∧
      x.1.2.Coprime x.1.1 ∧ x.2.2 < x.2.1 ∧ x.2.2.Coprime x.2.1 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 (hmem x hx).1
    obtain ⟨a₁, b₁, c₁⟩ := mem_redPairs.1 h₁
    obtain ⟨a₂, b₂, c₂⟩ := mem_redPairs.1 h₂
    exact ⟨a₁, a₂, b₁, c₁, b₂, c₂⟩
  have hR : 1 ≤ R := le_trans (Finset.mem_Icc.1 (hS x₀ hx₀).1).1 (Finset.mem_Icc.1 (hS x₀ hx₀).1).2
  have hG := sieveG_pos W R hR
  set ψ₀ := sievePsi W x₀
  have hψeq : ∀ x ∈ S, sievePsi W x = ψ₀ := by
    intro x hx
    rw [sievePsi_eq_key, (hmem x hx).2]
    show _ = sievePsi W x₀
    rw [sievePsi_eq_key W x₀, (hmem x₀ hx₀).2]
  have hq : ψ₀.den = q := congrArg Prod.fst (hmem x₀ hx₀).2
  have hψ : ∀ x ∈ S, ∃ k : ℤ, ψ₀ + W * ((x.1.2 : ℚ) / x.1.1 + (x.2.2 : ℚ) / x.2.1) = k := by
    intro x hx
    rw [← hψeq x hx]
    exact sievePsi_add W x
  have hsum := sum_sieveH_mul_sieveH_le W R ψ₀ S hS hψ
  rw [hq] at hsum
  have hterm : ∀ x ∈ S, ‖((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ) *
      ePhase ((sieveFreq x : ℝ) * B)‖ ≤ sieveH W x.1.1 * sieveH W x.2.1 / sieveG W R := by
    intro x _
    rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hG]
    have h1 := abs_sieveY_le W R x.1.1
    have h2 := abs_sieveY_le W R x.2.1
    calc sieveG W R * |sieveY W R x.1.1| * |sieveY W R x.2.1|
        ≤ sieveG W R * (sieveH W x.1.1 / sieveG W R) * (sieveH W x.2.1 / sieveG W R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hG.le) h2 (abs_nonneg _)
            (mul_nonneg hG.le (div_nonneg (sieveH_nonneg W _) hG.le))
      _ = sieveH W x.1.1 * sieveH W x.2.1 / sieveG W R := by field_simp
  calc ‖∑ x ∈ S, ((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ) *
        ePhase ((sieveFreq x : ℝ) * B)‖
      ≤ ∑ x ∈ S, ‖((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ) *
        ePhase ((sieveFreq x : ℝ) * B)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ S, sieveH W x.1.1 * sieveH W x.2.1 / sieveG W R := Finset.sum_le_sum hterm
    _ = (∑ x ∈ S, sieveH W x.1.1 * sieveH W x.2.1) / sieveG W R := by rw [Finset.sum_div]
    _ ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q * sieveG W R / sieveG W R := by
        gcongr
    _ = 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q := by field_simp

/-- `W (a₁/l₁ + a₂/l₂)` is an integer exactly when `l₁ = l₂` and `a₁ + a₂ ≡ 0 (mod l₁)`
(reduced fractions, `l₁, l₂` coprime to `W`). -/
theorem freq_int_iff {W l₁ l₂ a₁ a₂ : ℕ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hW₁ : l₁.Coprime W)
    (hW₂ : l₂.Coprime W) (ha₁ : a₁ < l₁) (ha₂ : a₂ < l₂) (ca₁ : a₁.Coprime l₁)
    (ca₂ : a₂.Coprime l₂) :
    (∃ z : ℤ, (W : ℚ) * ((a₁ : ℚ) / l₁ + (a₂ : ℚ) / l₂) = z) ↔
      (l₂ = l₁ ∧ a₂ = (l₁ - a₁) % l₁) := by
  have hl₁' : (l₁ : ℚ) ≠ 0 := by positivity
  have hl₂' : (l₂ : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    have e : ((W * (a₁ * l₂ + a₂ * l₁) : ℕ) : ℤ) = z * (l₁ * l₂) := by
      have : ((W * (a₁ * l₂ + a₂ * l₁) : ℕ) : ℚ) = ((z * (l₁ * l₂) : ℤ) : ℚ) := by
        push_cast
        field_simp at hz
        linear_combination hz
      exact_mod_cast this
    have d₁ : l₁ ∣ l₂ * (W * a₁) := by
      have : (l₁ : ℤ) ∣ ((l₂ * (W * a₁) : ℕ) : ℤ) := by
        refine ⟨z * l₂ - W * a₂, ?_⟩
        push_cast at e ⊢
        linear_combination e
      exact_mod_cast this
    have d₂ : l₂ ∣ l₁ * (W * a₂) := by
      have : (l₂ : ℤ) ∣ ((l₁ * (W * a₂) : ℕ) : ℤ) := by
        refine ⟨z * l₁ - W * a₁, ?_⟩
        push_cast at e ⊢
        linear_combination e
      exact_mod_cast this
    have h₁ := (Nat.Coprime.mul_right hW₁ ca₁.symm).dvd_of_dvd_mul_right d₁
    have h₂ := (Nat.Coprime.mul_right hW₂ ca₂.symm).dvd_of_dvd_mul_right d₂
    have hl : l₂ = l₁ := Nat.dvd_antisymm h₂ h₁
    subst hl
    refine ⟨rfl, ?_⟩
    have hs : l₂ ∣ W * (a₁ + a₂) := by
      have : (l₂ : ℤ) ∣ ((W * (a₁ + a₂) : ℕ) : ℤ) := by
        refine ⟨z, ?_⟩
        have hl₂z : (l₂ : ℤ) ≠ 0 := by positivity
        apply mul_right_cancel₀ hl₂z
        push_cast at e ⊢
        linear_combination e
      exact_mod_cast this
    have hs' : l₂ ∣ a₁ + a₂ := hW₂.dvd_of_dvd_mul_left hs
    rcases Nat.eq_zero_or_pos a₁ with h0 | h0
    · subst h0
      rw [Nat.sub_zero, Nat.mod_self]
      rw [zero_add] at hs'
      exact Nat.eq_zero_of_dvd_of_lt hs' ha₂
    · have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hs' (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨rfl, rfl⟩
    rcases Nat.eq_zero_or_pos a₁ with h0 | h0
    · subst h0
      refine ⟨0, ?_⟩
      rw [Nat.sub_zero, Nat.mod_self]
      simp
    · refine ⟨W, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub ha₁.le]
      field_simp
      push_cast
      ring

theorem sieveKey_eq_one_zero_iff {W : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} {R : ℕ}
    (hx : x ∈ redPairs R ×ˢ redPairs R) (hW₁ : x.1.1.Coprime W) (hW₂ : x.2.1.Coprime W) :
    sieveKey W x = (1, 0) ↔ x.2 = (x.1.1, (x.1.1 - x.1.2) % x.1.1) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
  obtain ⟨a₁, b₁, c₁⟩ := mem_redPairs.1 h₁
  obtain ⟨a₂, b₂, c₂⟩ := mem_redPairs.1 h₂
  have hkey : sieveKey W x = (1, 0) ↔ sievePsi W x = 0 := by
    constructor
    · intro h
      rw [sievePsi_eq_key, h]
      simp
    · intro h
      simp [sieveKey, h]
  have hpsi : sievePsi W x = 0 ↔
      ∃ z : ℤ, (W : ℚ) * ((x.1.2 : ℚ) / x.1.1 + (x.2.2 : ℚ) / x.2.1) = z := by
    rw [sievePsi, Int.fract_eq_iff]
    constructor
    · rintro ⟨-, -, z, hz⟩
      refine ⟨-z, ?_⟩
      rw [sieveFreq] at hz
      push_cast
      linarith
    · rintro ⟨z, hz⟩
      refine ⟨le_rfl, one_pos, -z, ?_⟩
      rw [sieveFreq]
      push_cast
      linarith
  rw [hkey, hpsi, freq_int_iff (Finset.mem_Icc.1 a₁).1 (Finset.mem_Icc.1 a₂).1 hW₁ hW₂ b₁ b₂ c₁ c₂,
    Prod.ext_iff]

/-- The constant coefficient: `c(1, 0) = G_W(R) Σ_{l ≤ R} φ(l) y_l² = 1`. -/
theorem sieveCoeff_one_zero (W B R : ℕ) (hR : 1 ≤ R) : sieveCoeff W B R 1 0 = 1 := by
  set U := redPairs R
  set φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, (p.1 - p.2) % p.1)
  set D : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun x =>
    ((sieveG W R * sieveY W R x.1.1 * sieveY W R x.2.1 : ℝ) : ℂ)
  have hG := sieveG_pos W R hR
  have hpt : ∀ x ∈ U ×ˢ U, (if sieveKey W x = (1, 0) then
      D x * ePhase ((sieveFreq x : ℝ) * B) else 0) = if x.2 = φ x.1 then D x else 0 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hx
    obtain ⟨a₁, b₁, c₁⟩ := mem_redPairs.1 h₁
    obtain ⟨a₂, b₂, c₂⟩ := mem_redPairs.1 h₂
    by_cases hz : sieveH W x.1.1 = 0 ∨ sieveH W x.2.1 = 0
    · have : D x = 0 := by
        rcases hz with h | h <;> simp [D, sieveY, h]
      simp [this]
    simp only [not_or] at hz
    have cW₁ := (squarefree_coprime_of_sieveH_ne_zero hz.1).2
    have cW₂ := (squarefree_coprime_of_sieveH_ne_zero hz.2).2
    have hiff := sieveKey_eq_one_zero_iff hx cW₁ cW₂
    by_cases hc : x.2 = φ x.1
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
      obtain ⟨z, hz'⟩ := (freq_int_iff (W := 1) (Finset.mem_Icc.1 a₁).1 (Finset.mem_Icc.1 a₂).1
        (Nat.coprime_one_right _) (Nat.coprime_one_right _) b₁ b₂ c₁ c₂).2 (Prod.ext_iff.1 hc)
      have hfr : (sieveFreq x : ℝ) * B = ((z * B : ℤ) : ℝ) := by
        have h' : sieveFreq x = z := by rw [sieveFreq]; simpa using hz'
        rw [h']; push_cast; ring
      rw [hfr, ePhase_intCast, mul_one]
    · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc]
  have hφU : ∀ p ∈ U, φ p ∈ U := by
    intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := mem_redPairs.1 hp
    have hp0 := (Finset.mem_Icc.1 h₁).1
    refine mem_redPairs.2 ⟨h₁, Nat.mod_lt _ hp0, ?_⟩
    show ((p.1 - p.2) % p.1).Coprime p.1
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · rw [h0] at h₃ ⊢
      rw [Nat.sub_zero, Nat.mod_self]
      exact h₃
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact (Nat.coprime_self_sub_left h₂.le).2 h₃
  rw [sieveCoeff, Finset.sum_filter, Finset.sum_congr rfl hpt, Finset.sum_product]
  have hinner : ∀ p ∈ U, ∑ p' ∈ U, (if p' = φ p then D (p, p') else 0) = D (p, φ p) := by
    intro p hp
    rw [Finset.sum_ite_eq', ite_eq_left (hφU p hp)]
  rw [Finset.sum_congr rfl hinner]
  have hreal : ∑ p ∈ U, D (p, φ p) = ((∑ p ∈ U, sieveG W R * sieveY W R p.1 ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [D, φ]
    push_cast
    ring
  rw [hreal]
  have hsum := sum_redPairs R (fun l (_ : ℕ) => sieveG W R * sieveY W R l ^ 2)
  have hcard : ∀ l, ((range l).filter (·.Coprime l)).card = l.totient := by
    intro l
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  have hterm : ∀ l, (l.totient : ℝ) * (sieveG W R * sieveY W R l ^ 2) =
      sieveH W l / sieveG W R := by
    intro l
    by_cases hl : sieveH W l = 0
    · simp [sieveY, hl]
    calc (l.totient : ℝ) * (sieveG W R * sieveY W R l ^ 2)
        = (((μ l : ℤ) : ℝ) ^ 2 * sieveH W l) * (sieveH W l * l.totient) / sieveG W R := by
          rw [sieveY]; field_simp
      _ = sieveH W l / sieveG W R := by
          rw [moebius_sq_mul_sieveH, sieveH_mul_totient hl, mul_one]
  rw [← hsum]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, hterm]
  rw [← Finset.sum_div, ← sieveG, div_self hG.ne']
  simp

/-- **Green–Tao, Proposition 7.1 (`k = 1`); Ramaré–Ruzsa.** The enveloping sieve has the exact
Fourier expansion `β_R(j) = Σ_{q ≤ R²} Σ_{(a, q) = 1} c(q, a) e(-aj/q)` with `c(1, 0) = 1` and
`|c(q, a)| ≤ 3^ω(q) h_W(q)`. -/
theorem sieveWeight_fourier (W B R : ℕ) (_hW : 1 ≤ W) (_hB : B.Coprime W) (hR : 1 ≤ R) :
    ∃ c : ℕ → ℕ → ℂ, c 1 0 = 1 ∧
      (∀ q a, ‖c q a‖ ≤ 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q) ∧
      ∀ j : ℕ, 0 < W * j + B →
        (sieveWeight W B R j : ℂ) = ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (·.Coprime q),
          c q a * ePhase (-((a : ℝ) * j / q)) :=
  ⟨sieveCoeff W B R, sieveCoeff_one_zero W B R hR, norm_sieveCoeff_le W B R,
    fun j hj => sieveWeight_eq_sum_sieveCoeff W B R j hj⟩

end TopComb.NumberTheory.ThreePrimeWindows
