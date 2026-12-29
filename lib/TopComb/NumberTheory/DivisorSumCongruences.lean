module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TopComb.GroupTheory.SubsetTranslations

/-! # Congruences for divisor sums

An arithmetic function `f` is called special modulo `n` if `t` divides `f t` for every divisor `t`
of `n` (`IsSpecial`). Special functions are closed under the Dirichlet product.

For a function `h` on the positive integers the sums `∑_{d ∣ t} h d` are divisible by `t` for all
divisors `t` of `n` if and only if this holds for the sums `∑_{d ∣ t} h d * b (t / d)` with the
binomial coefficients `b d = choose (d * m - 1) (d - 1)`, where `m` may depend on `t`
(`forall_dvd_sum_divisors_iff`). The proof counts the translates of the subsets of a cyclic group.
A consequence is the theorem of Frobenius on the number of solutions of `g ^ t = 1`
(`dvd_card_pow_eq_one`).

## References

* M. van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydin*, arXiv:1907.00513.
-/

@[expose] public section

namespace TopComb

namespace DivisorSums

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- An arithmetic function is special modulo `n` if `t` divides its value at `t` for every divisor
`t` of `n`. -/
def IsSpecial (n : ℕ) (f : ArithmeticFunction ℤ) : Prop :=
  ∀ t, t ∣ n → (t : ℤ) ∣ f t

/-- The Dirichlet product of special functions is special. -/
theorem IsSpecial.mul {n : ℕ} {f g : ArithmeticFunction ℤ} (hf : IsSpecial n f)
    (hg : IsSpecial n g) : IsSpecial n (f * g) := by
  intro t ht
  rw [ArithmeticFunction.mul_apply]
  refine dvd_sum fun x hx => ?_
  have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [← h1, Nat.cast_mul]
  exact mul_dvd_mul (hf _ ((Dvd.intro _ h1).trans ht)) (hg _ ((Dvd.intro_left _ h1).trans ht))

/-- The function `d ↦ choose (d * m - 1) (d - 1)` as an arithmetic function. -/
def binomial (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d = 0 then 0 else ((d * m - 1).choose (d - 1) : ℤ), by simp⟩

theorem binomial_apply {m d : ℕ} (hd : d ≠ 0) :
    binomial m d = ((d * m - 1).choose (d - 1) : ℤ) := by
  simp [binomial, hd]

/-- Euler's totient function as an arithmetic function with integer values. -/
def totient : ArithmeticFunction ℤ :=
  ⟨fun d => (Nat.totient d : ℤ), by simp⟩

/-- The arithmetic function `d ↦ d * μ d`. -/
def idMoebius : ArithmeticFunction ℤ :=
  ⟨fun d => d * μ d, by simp⟩

/-- `∑_{x * y = n} x * μ x * φ y = μ n`. -/
theorem idMoebius_mul_totient : idMoebius * totient = μ := by
  have h1 : totient * (ζ : ArithmeticFunction ℤ) =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
    ext n
    rw [coe_mul_zeta_apply]
    simp only [totient, coe_mk, natCoe_apply, id_apply]
    exact_mod_cast Nat.sum_totient n
  have h2 : idMoebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) = 1 := by
    ext n
    rw [ArithmeticFunction.mul_apply, sum_congr rfl (g := fun x : ℕ × ℕ => (n : ℤ) * μ x.1)]
    · rw [← mul_sum, Nat.sum_divisorsAntidiagonal (f := fun a _ => μ a), ← coe_mul_zeta_apply,
        moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      split_ifs with h <;> simp [h]
    · intro x hx
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1]
      simp only [idMoebius, coe_mk, natCoe_apply, id_apply]
      push_cast
      ring
  calc idMoebius * totient = idMoebius * (totient * (ζ * μ)) := by
        rw [coe_zeta_mul_moebius, mul_one]
    _ = (idMoebius * (totient * ζ)) * μ := by ring
    _ = μ := by rw [h1, h2, one_mul]

/-- The product of the binomial function and the totient function is special. -/
theorem isSpecial_binomial_mul_totient (n : ℕ) {m : ℕ} (hm : 0 < m) :
    IsSpecial n (binomial m * totient) := by
  classical
  intro t _
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have : NeZero (t * m) := ⟨(Nat.mul_pos ht hm).ne'⟩
  have h := SubsetTranslations.dvd_sum_choose_mul_card_orderOf
    (G := Multiplicative (ZMod (t * m))) (t := t) (m := m) (by simp [ZMod.card])
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b => binomial m a * totient b)]
  convert Int.natCast_dvd_natCast.mpr h
  push_cast
  refine sum_congr rfl fun d hd => ?_
  have hdt := Nat.dvd_of_mem_divisors hd
  rw [binomial_apply (Nat.pos_of_mem_divisors hd).ne', IsCyclic.card_orderOf_eq_totient]
  · rfl
  · rw [Fintype.card_multiplicative, ZMod.card]
    exact (Nat.div_dvd_of_dvd hdt).trans (Dvd.intro _ rfl)

/-- The product of the binomial function and the Möbius function is special. -/
theorem isSpecial_binomial_mul_moebius (n : ℕ) {m : ℕ} (hm : 0 < m) :
    IsSpecial n (binomial m * μ) := by
  rw [← idMoebius_mul_totient, mul_left_comm]
  exact IsSpecial.mul (fun t _ => Dvd.intro _ rfl) (isSpecial_binomial_mul_totient n hm)

/-- The comparison of the two divisor sums at `t`, if the first one is divisible by `k` for every
proper divisor `k` of `t`. -/
theorem dvd_sum_divisors_iff_of_forall {t m : ℕ} (hm : 0 < m) (h : ℕ → ℤ)
    (hk : ∀ k, k ∣ t → k ≠ t → (k : ℤ) ∣ ∑ d ∈ k.divisors, h d) :
    (t : ℤ) ∣ ∑ d ∈ t.divisors, h d ↔
      (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * ((t / d * m - 1).choose (t / d - 1) : ℤ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  let f : ArithmeticFunction ℤ := ⟨fun d => if d = 0 then 0 else h d, by simp⟩
  have hf (k : ℕ) : (f * ζ) k = ∑ d ∈ k.divisors, h d := by
    rw [coe_mul_zeta_apply]
    exact sum_congr rfl fun d hd => by simp [f, (Nat.pos_of_mem_divisors hd).ne']
  have h1 : ∑ d ∈ t.divisors, h d * ((t / d * m - 1).choose (t / d - 1) : ℤ) =
      ((f * ζ) * (binomial m * μ)) t := by
    have : (f * ζ) * (binomial m * μ) = f * binomial m := by
      calc (f * ζ) * (binomial m * μ) = f * binomial m * (μ * ζ) := by ring
        _ = f * binomial m := by rw [moebius_mul_coe_zeta, mul_one]
    rw [this, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b => f a * binomial m b)]
    refine sum_congr rfl fun d hd => ?_
    have hdt := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [binomial_apply (Nat.div_pos (Nat.le_of_dvd ht hdt) hd0).ne']
    simp [f, hd0.ne']
  have hs : (binomial m * μ) 1 = 1 := by
    rw [mul_apply_one, binomial_apply one_ne_zero]
    simp
  have hmem : (t, 1) ∈ t.divisorsAntidiagonal := by simp [ht.ne']
  rw [h1, ArithmeticFunction.mul_apply, ← add_sum_erase _ _ hmem, hs, mul_one, ← hf]
  refine (dvd_add_left (dvd_sum fun x hx => ?_)).symm
  obtain ⟨hx1, hx2⟩ := mem_erase.mp hx
  have h2 := (Nat.mem_divisorsAntidiagonal.mp hx2).1
  have h3 : x.1 ≠ t := by
    intro h3
    refine hx1 (Prod.ext h3 ?_)
    rw [h3] at h2
    exact Nat.eq_of_mul_eq_mul_left ht (h2.trans (mul_one t).symm)
  rw [hf, ← h2, Nat.cast_mul]
  exact mul_dvd_mul (hk _ (Dvd.intro _ h2) h3)
    (isSpecial_binomial_mul_moebius t hm _ (Dvd.intro_left _ h2))

/-- **Divisor sums with binomial weights.** The sums `∑_{d ∣ t} h d` are divisible by `t` for all
divisors `t` of `n` if and only if for every divisor `t` of `n` there is an `m ≥ 1` such that `t`
divides `∑_{d ∣ t} h d * choose ((t / d) * m - 1) (t / d - 1)`.
Corollary 3.5 of arXiv:1907.00513 (M. van der Lee). -/
theorem forall_dvd_sum_divisors_iff (n : ℕ) (h : ℕ → ℤ) :
    (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d) ↔ ∀ t, t ∣ n → ∃ m : ℕ, 0 < m ∧
      (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * ((t / d * m - 1).choose (t / d - 1) : ℤ) := by
  constructor
  · intro H t ht
    exact ⟨1, one_pos, (dvd_sum_divisors_iff_of_forall one_pos h
      fun k hk _ => H k (hk.trans ht)).mp (H t ht)⟩
  · intro H t
    induction t using Nat.strong_induction_on with | _ t ih
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    obtain ⟨m, hm, h1⟩ := H t ht
    exact (dvd_sum_divisors_iff_of_forall hm h fun k hk hne =>
      ih k (lt_of_le_of_ne (Nat.le_of_dvd ht0 hk) hne) (hk.trans ht)).mpr h1

/-- **Divisor sums with binomial weights for a fixed `m`.** Proposition 3.4 of arXiv:1907.00513
(M. van der Lee). -/
theorem forall_dvd_sum_divisors_iff_of_pos (n : ℕ) (h : ℕ → ℤ) {m : ℕ} (hm : 0 < m) :
    (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d) ↔ ∀ t, t ∣ n →
      (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * ((t / d * m - 1).choose (t / d - 1) : ℤ) := by
  constructor
  · intro H t ht
    exact (dvd_sum_divisors_iff_of_forall hm h fun k hk _ => H k (hk.trans ht)).mp (H t ht)
  · intro H
    exact (forall_dvd_sum_divisors_iff n h).mpr fun t ht => ⟨m, hm, H t ht⟩

/-- **The theorem of Frobenius.** If `t` divides the order of the finite group `G`, then `t`
divides the number of solutions of `g ^ t = 1` in `G`. Proved as in Section 6 of arXiv:1907.00513
(M. van der Lee). -/
theorem dvd_card_pow_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (ht : t ∣ Fintype.card G) : t ∣ #{g : G | g ^ t = 1} := by
  have h0 : 0 < Fintype.card G := Fintype.card_pos
  have h1 := (forall_dvd_sum_divisors_iff (Fintype.card G) fun d => #{g : G | orderOf g = d}).mpr
    (fun k hk => by
      obtain ⟨m, hm⟩ := hk
      refine ⟨m, ?_, ?_⟩
      · exact Nat.pos_of_ne_zero fun h => by simp [h] at hm
      · have h2 := Int.natCast_dvd_natCast.mpr
          (SubsetTranslations.dvd_sum_choose_mul_card_orderOf hm)
        rw [← Nat.sum_div_divisors] at h2
        push_cast at h2
        convert h2 using 1
        refine sum_congr rfl fun d hd => ?_
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2,
          mul_comm]) t ht
  have ht0 : t ≠ 0 := fun h => h0.ne' (Nat.eq_zero_of_zero_dvd (h ▸ ht))
  have h3 : #{g : G | g ^ t = 1} = ∑ d ∈ t.divisors, #{g : G | orderOf g = d} := by
    rw [card_eq_sum_card_fiberwise (f := fun g : G => orderOf g) (t := t.divisors)]
    · refine sum_congr rfl fun d hd => ?_
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨orderOf_dvd_iff_pow_eq_one.mp
        (h ▸ Nat.dvd_of_mem_divisors hd), h⟩⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
      exact Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr hg, ht0⟩
  rw [h3]
  exact_mod_cast h1

end DivisorSums

end TopComb
