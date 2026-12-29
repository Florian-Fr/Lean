module

public import TopComb.SimonProductTverberg.OddCoefficients
public import TopComb.InvariantTheory.LinearForms
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

/-!
# Odd-prime two-variable coefficients

Simon, arXiv:2608.02979v2, Theorem 5.2(b). The two-variable Euler polynomial
is a nonzero scalar times a power of the two-variable Moore determinant.
-/

noncomputable section

open Finset MvPolynomial

namespace TopComb.SimonProductTverberg

variable {p : ℕ} [NeZero p]

private def halfScalar (j : Fin ((p-1)/2)) : ZMod p := ((j.val+1 : ℕ) : ZMod p)

private theorem halfScalar_ne_zero (j : Fin ((p-1)/2)) : halfScalar j ≠ 0 := by
  have hp := NeZero.pos p
  have hj := j.isLt
  apply ZMod.val_pos.mp
  rw [halfScalar, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem pivotProduct (i : Fin 2) :
    (∏ a : {a : OddReps p 2 // oddPivot a = i}, oddLinear a.val.val) =
    ∏ z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2),
      oddLinear ((pivotFiberEquiv i).symm z).val.val := by
  classical
  exact Fintype.prod_equiv (pivotFiberEquiv i) _ _ fun a => by simp

private theorem oddEuler_two_split :
    oddEulerPolynomial p 2 =
      (∏ z : (Fin 0 → ZMod p) × Fin ((p-1)/2),
        C (halfScalar z.2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p))) *
      (∏ z : (Fin 1 → ZMod p) × Fin ((p-1)/2),
        (C (z.1 0) * MvPolynomial.X 0 + C (halfScalar z.2) * MvPolynomial.X 1)) := by
  classical
  have hfib : oddEulerPolynomial p 2 =
      ∏ i : Fin 2, ∏ a : {a : OddReps p 2 // oddPivot a = i}, oddLinear a.val.val := by
    change (∏ a : OddReps p 2, oddLinear a.val) = _
    calc
      (∏ a : OddReps p 2, oddLinear a.val) =
          ∏ z : (Σ i : Fin 2, {a : OddReps p 2 // oddPivot a = i}), oddLinear z.2.val.val :=
        Fintype.prod_equiv (Equiv.sigmaFiberEquiv (oddPivot (ell := 2) (p := p))).symm
          _ _ fun _ => rfl
      _ = _ := by rw [Fintype.prod_sigma]
  rw [hfib, Fin.prod_univ_two, pivotProduct, pivotProduct]
  congr 1
  · apply Finset.prod_congr rfl
    intro z _
    rw [oddLinear, Fin.sum_univ_two, pivotFiberEquiv_symm_apply, pivotFiberEquiv_symm_apply]
    simp [halfScalar]
  · apply Finset.prod_congr rfl
    intro z _
    rw [oddLinear, Fin.sum_univ_two, pivotFiberEquiv_symm_apply, pivotFiberEquiv_symm_apply]
    simp [halfScalar]

/-- The two-variable Moore determinant, in the sign convention with highest variable first. -/
def oddMooreTwo (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ^ p * MvPolynomial.X 1

private theorem prod_lin_half (hp : Nat.Prime p) (b : ZMod p) :
    (∏ a : ZMod p, (C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) + C b * MvPolynomial.X 1)) =
      C b * (MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ^ (p-1) * MvPolynomial.X 1) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have h := InvariantTheory.prod_add_smul (ZMod p)
    (C b * (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p))) (MvPolynomial.X 0)
  simp only [ZMod.card, MvPolynomial.smul_eq_C_mul] at h
  have hb : b ^ p = b := by
    have hb := FiniteField.pow_card b
    rwa [ZMod.card] at hb
  rw [show (∏ a : ZMod p, (C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) + C b * MvPolynomial.X 1)) =
      ∏ a : ZMod p, (C b * MvPolynomial.X 1 + C a * MvPolynomial.X 0) by simp [add_comm]]
  rw [h, mul_pow, ← map_pow, hb]
  ring

/-- The exact factorization, up to a nonzero scalar, of the two-variable Euler polynomial. -/
theorem exists_oddEuler_two_scalar (hp : Nat.Prime p) :
    ∃ c : ZMod p, c ≠ 0 ∧ oddEulerPolynomial p 2 = C c * oddMooreTwo p ^ ((p-1)/2) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let c : ZMod p := ∏ j : Fin ((p-1)/2), halfScalar j
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => halfScalar_ne_zero j
  have h0 : (∏ z : (Fin 0 → ZMod p) × Fin ((p-1)/2),
        C (halfScalar z.2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p))) =
      C c * MvPolynomial.X 0 ^ ((p-1)/2) := by
    rw [Fintype.prod_prod_type_right]
    simp only [Fintype.prod_unique]
    rw [Finset.prod_mul_distrib]
    simp [c, map_prod]
  have h1 : (∏ z : (Fin 1 → ZMod p) × Fin ((p-1)/2),
        (C (z.1 0) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) + C (halfScalar z.2) * MvPolynomial.X 1)) =
      C c * (MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ^ (p-1) * MvPolynomial.X 1) ^ ((p-1)/2) := by
    rw [Fintype.prod_prod_type_right]
    have h (j : Fin ((p-1)/2)) :
        (∏ a : Fin 1 → ZMod p, (C (a 0) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) +
          C (halfScalar j) * MvPolynomial.X 1)) =
        C (halfScalar j) * (MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ^ (p-1) * MvPolynomial.X 1) := by
      rw [← prod_lin_half hp (halfScalar j)]
      exact Fintype.prod_equiv (Equiv.piUnique (fun _ : Fin 1 => ZMod p)) _ _ fun _ => rfl
    simp_rw [h]
    rw [Finset.prod_mul_distrib]
    simp [c, map_prod]
  refine ⟨c*c, mul_ne_zero hc hc, ?_⟩
  rw [oddEuler_two_split, h0, h1, map_mul]
  have hp1 : 1 ≤ p := hp.pos
  have hp' : p - 1 + 1 = p := by omega
  have hmoore : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) *
      (MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ^ (p-1) * MvPolynomial.X 1) = oddMooreTwo p := by
    rw [oddMooreTwo, mul_sub, ← mul_assoc, ← pow_succ', hp']
  rw [← hmoore, mul_pow]
  ring

omit [NeZero p] in
/-- A two-variable Moore power has precisely the signed binomial coefficient at each
of its candidate monomials. -/
theorem oddMooreTwo_coeff (hp : Nat.Prime p) (q i : ℕ) (hi : i ≤ q) :
    (oddMooreTwo p ^ q).coeff
      (Finsupp.single 0 (q + (p-1)*i) + Finsupp.single 1 (p*q - (p-1)*i)) =
      (-1 : ZMod p)^i * (q.choose i : ZMod p) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  let A : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 * MvPolynomial.X 1 ^ p
  let B : MvPolynomial (Fin 2) (ZMod p) := -(MvPolynomial.X 0 ^ p * MvPolynomial.X 1)
  have hAB : oddMooreTwo p = B + A := by unfold oddMooreTwo A B; ring
  have hterm (j : ℕ) (hj : j ≤ q) :
      B^j * A^(q-j) * (q.choose j : MvPolynomial (Fin 2) (ZMod p)) =
      monomial (Finsupp.single 0 (q + (p-1)*j) +
        Finsupp.single 1 (p*q - (p-1)*j)) ((-1 : ZMod p)^j * (q.choose j : ZMod p)) := by
    have hB : B = monomial (Finsupp.single 0 p + Finsupp.single 1 1) (-1 : ZMod p) := by
      change - (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) = _
      rw [X_pow_eq_monomial]
      change - (monomial (Finsupp.single 0 p) (1 : ZMod p) * monomial (Finsupp.single 1 1) 1) = _
      simp [monomial_mul_monomial]
    have hA : A = monomial (Finsupp.single 0 1 + Finsupp.single 1 p) (1 : ZMod p) := by
      change (MvPolynomial.X 0 * MvPolynomial.X 1 ^ p : MvPolynomial (Fin 2) (ZMod p)) = _
      rw [X_pow_eq_monomial]
      change monomial (Finsupp.single 0 1) (1 : ZMod p) * monomial (Finsupp.single 1 p) 1 = _
      simp [monomial_mul_monomial]
    have hexp : j • (Finsupp.single (0 : Fin 2) p + Finsupp.single 1 1) +
        (q-j) • (Finsupp.single 0 1 + Finsupp.single 1 p) =
        Finsupp.single 0 (q + (p-1)*j) + Finsupp.single 1 (p*q - (p-1)*j) := by
      have hle : (p-1)*j ≤ p*q := Nat.mul_le_mul (Nat.sub_le _ _) hj
      ext l
      fin_cases l <;> simp [smul_eq_mul] <;>
        nlinarith [Nat.sub_add_cancel hj, Nat.sub_add_cancel (show 1 ≤ p from hp.pos),
          Nat.sub_add_cancel hle, congrArg (fun z : ℕ => p*z) (Nat.sub_add_cancel hj),
          congrArg (fun z : ℕ => j*z) (Nat.sub_add_cancel (show 1 ≤ p from hp.pos))]
    rw [hB, hA, monomial_pow, monomial_pow, monomial_mul_monomial, one_pow, mul_one, hexp,
      mul_comm _ (q.choose j : MvPolynomial (Fin 2) (ZMod p)), ← C_eq_natCast, C_mul_monomial,
      mul_comm (q.choose j : ZMod p)]
  rw [hAB, add_pow, coeff_sum, Finset.sum_eq_single i]
  · rw [hterm i hi, coeff_monomial, ite_eq_left rfl]
  · intro j hj hji
    rw [hterm j (by simpa using hj), coeff_monomial]
    apply ite_eq_right
    intro he
    have hh := congrArg (fun s : Fin 2 →₀ ℕ => s 0) he
    simp at hh
    have hp1 : 0 < p-1 := by have := hp.two_le; omega
    exact hji (hh.resolve_right (ne_of_gt hp1))
  · exact fun h => (h (Finset.mem_range.2 (by omega))).elim

/-- The binomial test in the odd-prime part of Simon's Theorem 5.2. -/
theorem oddEuler_two_coeff_nonzero (hp : Nat.Prime p) (d i : ℕ) (hi : i ≤ d*((p-1)/2))
    (hchoose : (Nat.choose (d*((p-1)/2)) i : ZMod p) ≠ 0) :
    (oddEulerPolynomial p 2 ^ d).coeff
      (Finsupp.single 0 (d*((p-1)/2) + (p-1)*i) +
        Finsupp.single 1 (p*(d*((p-1)/2)) - (p-1)*i)) ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨c,hc,he⟩ := exists_oddEuler_two_scalar hp
  rw [he, mul_pow, ← map_pow, ← pow_mul, mul_comm ((p-1)/2) d, coeff_C_mul,
    oddMooreTwo_coeff hp _ _ hi]
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hchoose)



omit [NeZero p] in
private theorem even_digits_div (n : ℕ) (hd : ∀ j : ℕ, Even (n / p^j % p)) :
    ∀ j : ℕ, Even ((n/p) / p^j % p) := by
  intro j
  simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (j+1)

omit [NeZero p] in
/-- A natural number whose base-p digits are all even is even. -/
theorem even_of_even_prime_digits (hp : Nat.Prime p) (n : ℕ)
    (hd : ∀ j : ℕ, Even (n / p^j % p)) : Even n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · have hq := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt) (even_digits_div n hd)
      have hr : Even (n%p) := by simpa using hd 0
      have hs := hr.add (hq.mul_left p)
      rwa [Nat.mod_add_div] at hs

omit [NeZero p] in
private theorem choose_nonzero_small (hp : Nat.Prime p) {n k : ℕ} (hn : n < p) (hk : k ≤ n) :
    (n.choose k : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hfact : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact (not_le.mpr hn) (hp.dvd_factorial.mp hfact)

omit [NeZero p] in
/-- Lucas's theorem applied to a number whose base-p digits are all even: the central
binomial coefficient is nonzero over the prime field. -/
theorem choose_half_nonzero_of_even_digits (hp : Nat.Prime p) (n : ℕ)
    (hd : ∀ j : ℕ, Even (n / p^j % p)) : (n.choose (n/2) : ZMod p) ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · have htail := even_digits_div n hd
      have hq := even_of_even_prime_digits hp (n/p) htail
      have hr : Even (n%p) := by simpa using hd 0
      obtain ⟨q,hq⟩ := hq
      obtain ⟨r,hr⟩ := hr
      have hrlt : r < p := by
        have := Nat.mod_lt n hp.pos
        omega
      have hhalf : n/2 = r + p*q := by
        have heq := Nat.mod_add_div n p
        rw [hr,hq,mul_add] at heq
        omega
      have hm : (n/2)%p = (n%p)/2 := by
        rw [hhalf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt, hr]
        omega
      have hdiv : (n/2)/p = (n/p)/2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2 p]
      have hrec := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt) htail
      have hsmall := choose_nonzero_small hp (Nat.mod_lt n hp.pos)
        (Nat.div_le_self (n%p) 2)
      have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := n) (k := n/2)
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hm, hdiv] at hlucas
      rw [hlucas]
      exact mul_ne_zero hsmall hrec

/-- Theorem 1.5(c)'s balanced odd-prime coefficient. The degree in each variable is half
the total degree, when all digits of d(p−1)/2 are even. -/
theorem oddEuler_two_balanced_coeff_nonzero (hp : Nat.Prime p) (d : ℕ)
    (hd : ∀ j : ℕ, Even ((d*((p-1)/2)) / p^j % p)) :
    (oddEulerPolynomial p 2 ^ d).coeff
      (Finsupp.equivFunOnFinite.symm
        (fun _ : Fin 2 => d*((p-1)/2) + (p-1)*((d*((p-1)/2))/2))) ≠ 0 := by
  let q := d*((p-1)/2)
  have hq : Even q := even_of_even_prime_digits hp q hd
  have hc := choose_half_nonzero_of_even_digits hp q hd
  have h := oddEuler_two_coeff_nonzero hp d (q/2) (Nat.div_le_self _ _) hc
  have hex : Finsupp.single (0 : Fin 2) (q + (p-1)*(q/2)) +
      Finsupp.single 1 (p*q - (p-1)*(q/2)) =
        Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => q + (p-1)*(q/2)) := by
    have hq2 : q = 2*(q/2) := by obtain ⟨k,hk⟩ := hq; omega
    have hp1 : p-1+1 = p := by have := hp.pos; omega
    have hle : (p-1)*(q/2) ≤ p*q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.div_le_self _ _)
    ext i
    fin_cases i
    · simp
    · simp
      nlinarith [Nat.sub_add_cancel hle, congrArg (fun z : ℕ => p*z) hq2,
        congrArg (fun z : ℕ => (q/2)*z) hp1]
  rwa [hex] at h

end TopComb.SimonProductTverberg
