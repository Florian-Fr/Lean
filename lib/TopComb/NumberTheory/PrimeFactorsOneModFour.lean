module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

@[expose] public section

/-!
# Numbers whose prime factors are all of the form 4 k + 1

Let `V` be the set of the positive integers whose prime factors are all of the form `4 k + 1`
(`TopComb.TwoSquares.PrimeFactorsOneModFour`). The sum of the reciprocals of the elements `n ≤ N` of
`V` has the order `√(log N)`:

* `TopComb.TwoSquares.sum_oneModFourIndicator_div_le`: it is at most `√(1 + 2 log N)`;
* `TopComb.TwoSquares.log_le_sum_oneModFourIndicator_div_sq`: it is at least `√(log (N + 1) / 12)`.

The proof is elementary. Let `u` be the indicator function of `V` and let `χ` be the character
modulo 4. For `n ∈ V` the number `∑_{a b = n} u(a) u(b)` of divisors of `n` is `∑_{d ∣ n} χ(d)`, and
for the other `n` the first sum is `0` and the second one is nonnegative. Hence the square of
`∑_{n ≤ N} u(n) / n` is at most the sum of `(∑_{d ∣ n} χ(d)) / n` over `n ≤ N²`. Arranged by `d`
this is an alternating sum with decreasing terms, and so it is at most its first term, the harmonic
sum up to `N²`. For the lower bound, `∑_{d ∣ n} χ(d)` is `0` unless `n = 2^a b² v` with `v ∈ V`, and
then it is at most the number of divisors of `v`.
-/

open Finset ArithmeticFunction

namespace TopComb.TwoSquares

/-- All prime factors of `n` are of the form `4 k + 1`. -/
def PrimeFactorsOneModFour (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p % 4 = 1

instance : DecidablePred PrimeFactorsOneModFour := fun n =>
  inferInstanceAs (Decidable (∀ p ∈ n.primeFactors, p % 4 = 1))

namespace PrimeFactorsOneModFour

variable {m n : ℕ}

theorem of_dvd (h : PrimeFactorsOneModFour n) (hn : n ≠ 0) (hmn : m ∣ n) :
    PrimeFactorsOneModFour m :=
  fun p hp => h p (Nat.primeFactors_mono hmn hn hp)

theorem mul (hm : PrimeFactorsOneModFour m) (hn : PrimeFactorsOneModFour n) :
    PrimeFactorsOneModFour (m * n) := by
  intro p hp
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hp
  rw [Nat.primeFactors_mul hm0 hn0, mem_union] at hp
  exact hp.elim (hm p) (hn p)

theorem mod_four (h : PrimeFactorsOneModFour n) (hn : n ≠ 0) : n % 4 = 1 := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => rfl
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.mul_mod, ih (h.of_dvd hn (dvd_mul_left a p)) ha,
      h p (Nat.mem_primeFactors.2 ⟨hp, dvd_mul_right p a, hn⟩)]

end PrimeFactorsOneModFour

/-- The sum of the character modulo 4 over the divisors of `n` is nonnegative. -/
theorem sum_divisors_χ₄_nonneg (n : ℕ) : 0 ≤ ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ^ 2 = 1 := (MulChar.isQuadratic_iff_sq_eq_one).1 (ZMod.isQuadratic_χ₄.comp _)
  have h := DirichletCharacter.zetaMul_nonneg hχ n
  rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply] at h
  have h1 : ∑ d ∈ n.divisors, toArithmeticFunction (χ ·) d =
      ((∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun d hd => ?_
    simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne', χ]
  rw [h1] at h
  exact_mod_cast h

/-- If all prime factors of `n` are of the form `4 k + 1`, then the sum of the character modulo 4
over the divisors of `n` is the number of divisors. -/
theorem PrimeFactorsOneModFour.sum_divisors_χ₄ {n : ℕ} (h : PrimeFactorsOneModFour n)
    (hn : n ≠ 0) : ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) = #n.divisors := by
  rw [← mul_one (#n.divisors : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  rw [ZMod.χ₄_nat_one_mod_four ((h.of_dvd hn hd').mod_four (ne_zero_of_dvd_ne_zero hn hd'))]
  simp

/-! ### Alternating sums -/

/-- For nonnegative decreasing `a` the sum `a 1 - a 3 + a 5 - ⋯` up to `a N` is at most `a 1`. -/
theorem sum_χ₄_mul_le {a : ℕ → ℝ} (ha : AntitoneOn a (Set.Ici 1)) (h0 : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (ZMod.χ₄ d : ℝ) * a d ≤ a 1 := by
  have key (k : ℕ) : ∑ d ∈ Ioc 0 (k + 1), (ZMod.χ₄ d : ℝ) * a d ≤
      a 1 - if (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 then 0 else a (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _), ZMod.χ₄_nat_eq_if_mod_four]
      have h1 := ha (Set.mem_Ici.2 (by omega : 1 ≤ k + 1)) (Set.mem_Ici.2 (by omega))
        (Nat.le_succ (k + 1))
      have h2 := h0 (k + 1)
      have h3 := h0 (k + 1 + 1)
      simp only [Nat.succ_eq_add_one] at h1
      have h4 : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · have : (k + 1 + 1) % 4 = 1 := by omega
        have h5 : (k + 1 + 1) % 2 = 1 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 1 + 1) % 4 = 2 := by omega
        have h5 : (k + 1 + 1) % 2 = 0 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 1 + 1) % 4 = 3 := by omega
        have h5 : (k + 1 + 1) % 2 = 1 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 1 + 1) % 4 = 0 := by omega
        have h5 : (k + 1 + 1) % 2 = 0 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
  rcases N with _ | k
  · simpa using h0 1
  · refine (key k).trans ?_
    split_ifs
    · simp
    · linarith [h0 (k + 1)]

/-- For nonnegative decreasing `a` the sum `a 1 - a 3 + a 5 - ⋯` up to `a N` is at least
`a 1 - a 2`. -/
theorem sub_le_sum_χ₄_mul {a : ℕ → ℝ} (ha : AntitoneOn a (Set.Ici 1)) (h0 : ∀ n, 0 ≤ a n)
    {N : ℕ} (hN : 1 ≤ N) : a 1 - a 2 ≤ ∑ d ∈ Ioc 0 N, (ZMod.χ₄ d : ℝ) * a d := by
  have key (k : ℕ) : (a 1 - a 2 + if (k + 2) % 4 = 1 ∨ (k + 2) % 4 = 2 then a (k + 2) else 0) ≤
      ∑ d ∈ Ioc 0 (k + 2), (ZMod.χ₄ d : ℝ) * a d := by
    induction k with
    | zero => simp [sum_Ioc_succ_top]
    | succ k ih =>
      rw [show k + 1 + 2 = k + 2 + 1 by ring, sum_Ioc_succ_top (Nat.zero_le _),
        ZMod.χ₄_nat_eq_if_mod_four]
      have h1 := ha (Set.mem_Ici.2 (by omega : 1 ≤ k + 2)) (Set.mem_Ici.2 (by omega))
        (Nat.le_succ (k + 2))
      simp only [Nat.succ_eq_add_one] at h1
      have h4 : (k + 2) % 4 = 0 ∨ (k + 2) % 4 = 1 ∨ (k + 2) % 4 = 2 ∨ (k + 2) % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · have : (k + 2 + 1) % 4 = 1 := by omega
        have h5 : (k + 2 + 1) % 2 = 1 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 2 + 1) % 4 = 2 := by omega
        have h5 : (k + 2 + 1) % 2 = 0 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 2 + 1) % 4 = 3 := by omega
        have h5 : (k + 2 + 1) % 2 = 1 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
      · have : (k + 2 + 1) % 4 = 0 := by omega
        have h5 : (k + 2 + 1) % 2 = 0 := by omega
        simp [h, this, h5] at ih ⊢
        linarith
  rcases N with _ | _ | k
  · omega
  · simpa using h0 2
  · refine le_trans ?_ (key k)
    split_ifs
    · linarith [h0 (k + 2)]
    · simp

/-! ### Sums over the divisors, weighted by reciprocals -/

/-- The arithmetic function `n ↦ f n / n`. -/
noncomputable def divById (f : ℕ → ℝ) : ArithmeticFunction ℝ := ⟨fun n => f n / n, by simp⟩

theorem divById_apply (f : ℕ → ℝ) (n : ℕ) : divById f n = f n / n := rfl

theorem divById_mul_divById_apply (f g : ℕ → ℝ) (n : ℕ) :
    (divById f * divById g) n = (∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2) / n := by
  rw [ArithmeticFunction.mul_apply, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [divById_apply, divById_apply, div_mul_div_comm, ← Nat.cast_mul,
    (Nat.mem_divisorsAntidiagonal.1 hx).1]

/-- The indicator function of the positive integers whose prime factors are all of the form
`4 k + 1`. -/
noncomputable def oneModFourIndicator (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ PrimeFactorsOneModFour n then 1 else 0

theorem oneModFourIndicator_nonneg (n : ℕ) : 0 ≤ oneModFourIndicator n := by
  unfold oneModFourIndicator; split_ifs <;> norm_num

theorem oneModFourIndicator_le_one (n : ℕ) : oneModFourIndicator n ≤ 1 := by
  unfold oneModFourIndicator; split_ifs <;> norm_num

/-- **Comparison with the character**: for the indicator `u` of the numbers whose prime factors are
all of the form `4 k + 1`, the number `∑_{a b = n} u(a) u(b)` is at most `∑_{d ∣ n} χ₄(d)`. -/
theorem sum_oneModFourIndicator_mul_le (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, oneModFourIndicator x.1 * oneModFourIndicator x.2 ≤
      ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) := by
  by_cases h : n ≠ 0 ∧ PrimeFactorsOneModFour n
  · rw [h.2.sum_divisors_χ₄ h.1]
    calc _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) := sum_le_sum fun x _ =>
          (mul_le_of_le_one_right (oneModFourIndicator_nonneg _)
            (oneModFourIndicator_le_one _)).trans (oneModFourIndicator_le_one _)
      _ = _ := by
          rw [Nat.sum_divisorsAntidiagonal fun _ _ => (1 : ℝ), sum_const, nsmul_eq_mul, mul_one]
  · refine le_trans (le_of_eq ?_) (sum_divisors_χ₄_nonneg n)
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨h1, h2⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    unfold oneModFourIndicator
    split_ifs with h3 h4
    · exact absurd ⟨h2, h1 ▸ h3.2.mul h4.2⟩ h
    all_goals simp

theorem sum_divById_one (N : ℕ) : ∑ n ∈ Ioc 0 N, divById (fun _ => 1) n = harmonic N := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine sum_congr (by ext; simp; omega) fun n _ => by simp [divById_apply]

theorem harmonic_mono_real {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ harmonic b := by
  rw [← sum_divById_one, ← sum_divById_one]
  refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) fun n _ _ => ?_
  rw [divById_apply]
  positivity

theorem harmonic_nonneg_real (a : ℕ) : (0 : ℝ) ≤ harmonic a := by
  simpa using harmonic_mono_real (Nat.zero_le a)

theorem antitoneOn_harmonic_div (N : ℕ) :
    AntitoneOn (fun d : ℕ => (harmonic (N / d) : ℝ) / d) (Set.Ici 1) := by
  intro a (ha : 1 ≤ a) b _ hab
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h3 := harmonic_mono_real (Nat.div_le_div_left (a := N) hab ha)
  have h4 := harmonic_nonneg_real (N / a)
  dsimp only
  gcongr

/-- The sum of `(∑_{d ∣ n} χ₄(d)) / n` over `n ≤ N`, arranged by the divisor `d`. -/
theorem sum_divisors_χ₄_div_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n =
      ∑ d ∈ Ioc 0 N, (ZMod.χ₄ d : ℝ) * ((harmonic (N / d) : ℝ) / d) := by
  have h1 (n : ℕ) : (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n =
      (divById (fun d => (ZMod.χ₄ d : ℝ)) * divById fun _ => 1) n := by
    rw [divById_mul_divById_apply, Nat.sum_divisorsAntidiagonal fun d _ => (ZMod.χ₄ d : ℝ) * 1]
    simp_rw [mul_one]
  simp_rw [h1]
  rw [sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_divById_one, divById_apply]
  ring

/-- The sum of `(∑_{d ∣ n} χ₄(d)) / n` over `n ≤ N` is at most `1 + log N`. -/
theorem sum_divisors_χ₄_div_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n ≤ 1 + Real.log N := by
  rw [sum_divisors_χ₄_div_eq]
  refine (sum_χ₄_mul_le (antitoneOn_harmonic_div N)
    (fun d => div_nonneg (harmonic_nonneg_real _) d.cast_nonneg) N).trans ?_
  simpa using harmonic_le_one_add_log N

/-- The sum of `(∑_{d ∣ n} χ₄(d)) / n` over `n ≤ N` is at least half of the harmonic number. -/
theorem harmonic_div_two_le_sum_divisors_χ₄_div (N : ℕ) :
    (harmonic N : ℝ) / 2 ≤ ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [sum_divisors_χ₄_div_eq]
  refine le_trans ?_ (sub_le_sum_χ₄_mul (antitoneOn_harmonic_div N)
    (fun d => div_nonneg (harmonic_nonneg_real _) d.cast_nonneg) hN)
  have := harmonic_mono_real (Nat.div_le_self N 2)
  simp only [Nat.div_one, Nat.cast_one, div_one, Nat.cast_ofNat]
  linarith

/-! ### The sum of the reciprocals -/

/-- The reciprocals of the numbers up to `N` whose prime factors are all of the form `4 k + 1` have
a sum of at most `√(1 + 2 log N)`. -/
theorem sum_oneModFourIndicator_div_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, oneModFourIndicator n / n ≤ √(1 + 2 * Real.log N) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h0 (n : ℕ) : 0 ≤ divById oneModFourIndicator n :=
    div_nonneg (oneModFourIndicator_nonneg n) n.cast_nonneg
  calc (∑ n ∈ Ioc 0 N, oneModFourIndicator n / n) ^ 2
      = ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N,
          divById oneModFourIndicator x.1 * divById oneModFourIndicator x.2 := by
        rw [sq, sum_mul_sum, sum_product]; rfl
    _ ≤ ∑ x ∈ Ioc 0 (N ^ 2) ×ˢ Ioc 0 (N ^ 2) with x.1 * x.2 ≤ N ^ 2,
          divById oneModFourIndicator x.1 * divById oneModFourIndicator x.2 := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          fun x _ _ => mul_nonneg (h0 _) (h0 _)
        simp only [mem_filter, mem_product, mem_Ioc] at hx ⊢
        have h1 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
        have h2 : x.1 * x.2 ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul hx.1.2 hx.2.2
        omega
    _ = ∑ n ∈ Ioc 0 (N ^ 2), (divById oneModFourIndicator * divById oneModFourIndicator) n :=
        (sum_Ioc_mul_eq_sum_prod_filter _ _ _).symm
    _ ≤ ∑ n ∈ Ioc 0 (N ^ 2), (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n := by
        refine sum_le_sum fun n _ => ?_
        rw [divById_mul_divById_apply]
        exact div_le_div_of_nonneg_right (sum_oneModFourIndicator_mul_le n) n.cast_nonneg
    _ ≤ 1 + 2 * Real.log N := by
        refine (sum_divisors_χ₄_div_le _).trans_eq ?_
        rw [Nat.cast_pow, Real.log_pow]; norm_num

/-- The partial sums of `∑ e^(-3/2)` are at most `3`. -/
theorem sum_one_div_mul_sqrt_le (N : ℕ) : ∑ e ∈ Ioc 0 N, 1 / ((e : ℝ) * √e) ≤ 3 := by
  have key (n : ℕ) : ∑ e ∈ Ioc 0 (n + 1), 1 / ((e : ℝ) * √e) ≤ 3 - 2 / √(n + 1 : ℕ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _)]
      have hs : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hst : √((n + 1 : ℕ) : ℝ) ≤ √((n + 1 + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hs2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
      have ht2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1 + 1))
      have he : ((n + 1 + 1 : ℕ) : ℝ) = √((n + 1 + 1 : ℕ) : ℝ) ^ 2 := ht2.symm
      have hd : √((n + 1 + 1 : ℕ) : ℝ) ^ 2 - √((n + 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [hs2, ht2]; push_cast; ring
      set s := √((n + 1 : ℕ) : ℝ)
      set t := √((n + 1 + 1 : ℕ) : ℝ)
      have ht : 0 < t := hs.trans_le hst
      have h1 : 1 / (t ^ 2 * t) ≤ 2 / s - 2 / t := by
        have h2 : 2 / s - 2 / t = 2 / (s * t * (s + t)) := by
          field_simp
          linear_combination hd
        rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hst ht.le, mul_nonneg hs.le ht.le,
          mul_nonneg (mul_nonneg hs.le ht.le) (sub_nonneg.2 hst),
          mul_nonneg (mul_nonneg ht.le ht.le) (sub_nonneg.2 hst)]
      rw [he]
      linarith
  rcases N with _ | n
  · simp
  · exact (key n).trans (sub_le_self _ (by positivity))

theorem sum_divisors_χ₄_mul {m n : ℕ} (h : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, (ZMod.χ₄ d : ℝ) =
      (∑ d ∈ m.divisors, (ZMod.χ₄ d : ℝ)) * ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) := by
  let c : ArithmeticFunction ℝ := ⟨fun n => (ZMod.χ₄ n : ℝ), by simp⟩
  have hc : c.IsMultiplicative := by
    refine ⟨by simp [c], fun {a b} _ => ?_⟩
    simp only [c, ArithmeticFunction.coe_mk]
    push_cast
    rw [map_mul]
    push_cast
    rfl
  have h1 := (hc.mul isMultiplicative_zeta.natCast).map_mul_of_coprime h
  rw [coe_mul_zeta_apply, coe_mul_zeta_apply, coe_mul_zeta_apply] at h1
  exact h1

/-- The sum `∑_{d ∣ n} χ₄(d)` is `0`, or `n = 2^a b² v`, where all prime factors of `v` are of the
form `4 k + 1`, and the sum is at most the number of divisors of `v`. -/
theorem sum_divisors_χ₄_eq_zero_or {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) = 0 ∨ ∃ a b v : ℕ, b ≠ 0 ∧ v ≠ 0 ∧
      PrimeFactorsOneModFour v ∧ n = 2 ^ a * b ^ 2 * v ∧
        ∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ) ≤ #v.divisors := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one =>
    exact Or.inr ⟨0, 1, 1, one_ne_zero, one_ne_zero, by simp [PrimeFactorsOneModFour], rfl,
      by simp⟩
  | prime_pow p k hp hk =>
    have h4 : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
      have := hp.eq_two_or_odd
      omega
    rcases h4 with rfl | h4 | h4
    · refine Or.inr ⟨k, 1, 1, one_ne_zero, one_ne_zero, by simp [PrimeFactorsOneModFour],
        by simp, ?_⟩
      rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_eq_zero]
      · simp
      · intro i _
        rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
        simp
    · have hP : PrimeFactorsOneModFour (p ^ k) := by
        intro q hq
        rw [Nat.primeFactors_prime_pow hk.ne' hp, mem_singleton] at hq
        exact hq ▸ h4
      exact Or.inr ⟨0, 1, p ^ k, one_ne_zero, hn, hP, by simp, (hP.sum_divisors_χ₄ hn).le⟩
    · have h5 : ∑ d ∈ (p ^ k).divisors, (ZMod.χ₄ d : ℝ) = if Even (k + 1) then 0 else 1 := by
        rw [Nat.sum_divisors_prime_pow hp, ← neg_one_geom_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.cast_pow, map_pow, ZMod.χ₄_nat_three_mod_four h4]
        simp
      rw [h5]
      split_ifs with h6
      · exact Or.inl rfl
      · obtain ⟨j, hj⟩ : Even k := by
          rwa [Nat.even_add_one, not_not] at h6
        refine Or.inr ⟨0, p ^ j, 1, pow_ne_zero _ hp.ne_zero, one_ne_zero,
          by simp [PrimeFactorsOneModFour], ?_, by simp⟩
        rw [hj]; ring
  | coprime m n hm hn' hmn ihm ihn =>
    rw [sum_divisors_χ₄_mul hmn]
    rcases ihm (by omega) with h | ⟨a, b, v, hb, hv, hP, h1, h2⟩
    · exact Or.inl (by rw [h, zero_mul])
    rcases ihn (by omega) with h | ⟨a', b', v', hb', hv', hP', h1', h2'⟩
    · exact Or.inl (by rw [h, mul_zero])
    refine Or.inr ⟨a + a', b * b', v * v', mul_ne_zero hb hb', mul_ne_zero hv hv', hP.mul hP',
      ?_, ?_⟩
    · rw [h1, h1']; ring
    · have hvv : v.Coprime v' := (hmn.coprime_dvd_left (h1 ▸ dvd_mul_left _ _)).coprime_dvd_right
        (h1' ▸ dvd_mul_left _ _)
      rw [hvv.card_divisors_mul, Nat.cast_mul]
      exact mul_le_mul h2 h2' (sum_divisors_χ₄_nonneg n) (Nat.cast_nonneg _)

/-- The reciprocals of the numbers up to `N` whose prime factors are all of the form `4 k + 1` have
a sum of at least `√(log (N + 1) / 12)`. -/
theorem log_le_sum_oneModFourIndicator_div_sq (N : ℕ) :
    Real.log (N + 1) ≤ 12 * (∑ n ∈ Ioc 0 N, oneModFourIndicator n / n) ^ 2 := by
  classical
  have h1 := harmonic_div_two_le_sum_divisors_χ₄_div N
  -- and from above
  let T : Finset (ℕ × ℕ × ℕ × ℕ) := range N ×ˢ Ioc 0 N ×ˢ Ioc 0 N ×ˢ Ioc 0 N
  let g (t : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 ^ t.1 * t.2.1 ^ 2 * (t.2.2.1 * t.2.2.2)
  let F (t : ℕ × ℕ × ℕ × ℕ) : ℝ := (1 / 2) ^ t.1 * ((1 / (t.2.1 : ℝ) ^ 2) *
    (oneModFourIndicator t.2.2.1 / t.2.2.1 * (oneModFourIndicator t.2.2.2 / t.2.2.2)))
  have hi (n : ℕ) : 0 ≤ oneModFourIndicator n / n :=
    div_nonneg (oneModFourIndicator_nonneg n) n.cast_nonneg
  have hF (t) : 0 ≤ F t := by
    have := hi t.2.2.1
    have := hi t.2.2.2
    positivity
  have h2 : ∑ n ∈ Ioc 0 N, (∑ d ∈ n.divisors, (ZMod.χ₄ d : ℝ)) / n ≤ ∑ t ∈ T, F t := by
    refine le_trans (sum_le_sum fun n hn => ?_)
      (sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := T) (t := Ioc 0 N) (g := g) (f := F)
        fun n _ => sum_nonneg fun t _ => hF t)
    obtain ⟨hn0, hnN⟩ := mem_Ioc.1 hn
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rcases sum_divisors_χ₄_eq_zero_or hn0.ne' with h | ⟨a, b, v, hb, hv, hP, h3, h4⟩
    · rw [h, zero_div]
      exact sum_nonneg fun t _ => hF t
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv
    have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hsub : v.divisorsAntidiagonal.image (fun x => (a, b, x.1, x.2)) ⊆
        T.filter fun t => g t = n := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      have hx2 : 0 < x.1 := Nat.pos_of_ne_zero fun h => hv (by rw [← hx1, h, zero_mul])
      have hx3 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hv (by rw [← hx1, h, mul_zero])
      have hv2 : v ≤ n := Nat.le_of_dvd hn0 (h3 ▸ dvd_mul_left _ _)
      have hb2 : b ≤ n := Nat.le_of_dvd hn0 (h3 ▸ (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self b two_ne_zero) _) _))
      have ha2 : 2 ^ a ≤ n := Nat.le_of_dvd hn0 (h3 ▸ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      have ha3 : a < 2 ^ a := Nat.lt_two_pow_self
      have hx4 : x.1 ≤ v := Nat.le_of_dvd hv1 (hx1 ▸ dvd_mul_right _ _)
      have hx5 : x.2 ≤ v := Nat.le_of_dvd hv1 (hx1 ▸ dvd_mul_left _ _)
      refine mem_filter.2 ⟨?_, ?_⟩
      · simp only [T, mem_product, mem_range, mem_Ioc]
        omega
      · simp only [g]
        rw [hx1, h3]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hF t)
    rw [sum_image (by
      rintro x - y - h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2.1 h.2.2.2)]
    have h5 (x) (hx : x ∈ v.divisorsAntidiagonal) : F (a, b, x.1, x.2) = 1 / n := by
      obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      have hx2 : x.1 ≠ 0 := fun h => hv (by rw [← hx1, h, zero_mul])
      have hx3 : x.2 ≠ 0 := fun h => hv (by rw [← hx1, h, mul_zero])
      have i1 : oneModFourIndicator x.1 = 1 :=
        ite_eq_left ⟨hx2, hP.of_dvd hv (hx1 ▸ dvd_mul_right _ _)⟩
      have i2 : oneModFourIndicator x.2 = 1 :=
        ite_eq_left ⟨hx3, hP.of_dvd hv (hx1 ▸ dvd_mul_left _ _)⟩
      simp only [F, i1, i2]
      rw [h3, ← hx1]
      push_cast
      rw [one_div_pow]
      field_simp
    rw [sum_congr rfl h5, Nat.sum_divisorsAntidiagonal fun _ _ => 1 / (n : ℝ), sum_const,
      nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right h4 hn0'.le
  set S := ∑ n ∈ Ioc 0 N, oneModFourIndicator n / n with hS
  have h3 : ∑ t ∈ T, F t = (∑ a ∈ range N, (1 / 2 : ℝ) ^ a) *
      ((∑ b ∈ Ioc 0 N, 1 / (b : ℝ) ^ 2) * (S * S)) := by
    simp only [T, F, sum_product, sum_mul_sum, hS]
    simp only [mul_sum]
  have h4 : ∑ b ∈ Ioc 0 N, 1 / (b : ℝ) ^ 2 ≤ 3 := by
    refine le_trans (sum_le_sum fun b hb => ?_) (sum_one_div_mul_sqrt_le N)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Ioc.1 hb).1
    have hb0 : (0 : ℝ) < b := by linarith
    have : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb0
    rw [sq]
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hb0.le)
    exact Real.sqrt_le_iff.2 ⟨hb0.le, by nlinarith⟩
  have h5 : ∑ t ∈ T, F t ≤ 6 * S ^ 2 := by
    rw [h3]
    calc _ ≤ (2 : ℝ) * (3 * (S * S)) := by
          have := sum_geometric_two_le N
          have : 0 ≤ S * S := mul_self_nonneg S
          gcongr
      _ = _ := by ring
  have h6 : Real.log (N + 1) ≤ harmonic N := by exact_mod_cast log_add_one_le_harmonic N
  linarith

end TopComb.TwoSquares
