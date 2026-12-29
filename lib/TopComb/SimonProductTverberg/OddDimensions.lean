module

public import TopComb.SimonProductTverberg.OddMain
public import TopComb.SimonProductTverberg.OddTwoCoefficients

@[expose] public section

/-! # Odd-prime numerical consequences of Simon's polynomial criterion -/

noncomputable section

open Finset MvPolynomial

namespace TopComb.SimonProductTverberg

variable {p d k : ℕ} [Fact p.Prime]

/-- Each of k blocks consists of a single generator. -/
def singletonBlockEquiv (k : ℕ) : (Σ _ : Fin k, Fin 1) ≃ Fin k where
  toFun := Sigma.fst
  invFun i := ⟨i, 0⟩
  left_inv := by
    rintro ⟨i,t⟩
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    rfl
  right_inv _ := rfl

/-- The odd-prime part of Theorem 1.3 in the dimensions printed in the paper. -/
theorem admissible_grouped_odd_geometric_printed (hp : p ≠ 2)
    {ell : ℕ} {r n : Fin k → ℕ} (e : (Σ j : Fin k, Fin (r j)) ≃ Fin ell)
    (hn : ∀ j, n j + 1 =
      d*(p-1)*(∑ t : Fin (r j), p^(e ⟨j,t⟩).val) + p^r j) :
    Admissible (fun j => PrimeGroup p (r j)) d n := by
  apply admissible_grouped_odd_geometric hp e
  have hh : 2*((p-1)/2) = p-1 := by
    obtain ⟨s, hs⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    omega
  intro j
  rw [hn j, mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  calc
    d*(p-1)*p^(e ⟨j,t⟩).val = d*(2*((p-1)/2))*p^(e ⟨j,t⟩).val :=
      congrArg (fun a => d*a*p^(e ⟨j,t⟩).val) hh.symm
    _ = _ := by ring

/-- The binomial coefficient criterion (Theorem 5.2(b)) for two odd-prime factors,
in terms of the characteristic exponents of their cyclic joins. -/
theorem admissible_two_odd (hp : p ≠ 2) (i : ℕ) (hi : i ≤ d*((p-1)/2))
    (hchoose : (Nat.choose (d*((p-1)/2)) i : ZMod p) ≠ 0) :
    let q := d*((p-1)/2)
    let m : Fin 2 → ℕ := ![q+(p-1)*i, p*q-(p-1)*i]
    Admissible (fun _ : Fin 2 => PrimeGroup p 1) d (fun j => 2*m j + p - 1) := by
  dsimp only
  let q := d*((p-1)/2)
  let m : Fin 2 → ℕ := ![q+(p-1)*i, p*q-(p-1)*i]
  have hc : (oddEulerPolynomial p 2 ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0 := by
    have h := oddEuler_two_coeff_nonzero (Fact.out : p.Prime) d i hi hchoose
    have he : Finsupp.single (0 : Fin 2) (q+(p-1)*i) +
        Finsupp.single 1 (p*q-(p-1)*i) = Finsupp.equivFunOnFinite.symm m := by
      ext j
      fin_cases j <;> simp [m, q]
    rwa [he] at h
  refine admissible_grouped_prime_of_zeros (singletonBlockEquiv 2)
    (primeGridZeros_of_odd_coeff hp hc) fun j => ?_
  change 2*m j + p - 1 + 1 = (∑ _ : Fin 1, 2*m j) + p^1
  rw [Fin.sum_univ_one, pow_one]
  have := (Fact.out : p.Prime).pos
  omega

/-- Theorem 5.2(b) in the printed simplex dimensions. -/
theorem admissible_two_odd_printed (hp : p ≠ 2) (i : ℕ) (hi : i ≤ d*((p-1)/2))
    (hchoose : (Nat.choose (d*((p-1)/2)) i : ZMod p) ≠ 0) :
    Admissible (fun _ : Fin 2 => PrimeGroup p 1) d
      ![(p-1)*(d+2*i+1), (p-1)*(p*d-2*i+1)] := by
  let q := d*((p-1)/2)
  let m : Fin 2 → ℕ := ![q+(p-1)*i, p*q-(p-1)*i]
  have h := admissible_two_odd (d := d) hp i hi hchoose
  have hh : 2*((p-1)/2) = p-1 := by
    obtain ⟨s, hs⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    omega
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hq : 2*q = (p-1)*d := calc
    2*q = (2*((p-1)/2))*d := by unfold q; ring
    _ = (p-1)*d := congrArg (fun a => a*d) hh
  have hi2 : 2*i ≤ p*d := by
    have h0 := Nat.mul_le_mul_left 2 hi
    change 2*i ≤ 2*q at h0
    rw [hq] at h0
    exact h0.trans (Nat.mul_le_mul_right d (Nat.sub_le p 1))
  have hs : (p-1)*i ≤ p*q :=
    (Nat.mul_le_mul_left (p-1) hi).trans (Nat.mul_le_mul_right q (Nat.sub_le _ _))
  have hdim : (fun j => 2*m j + p - 1) =
      (![ (p-1)*(d+2*i+1), (p-1)*(p*d-2*i+1)] : Fin 2 → ℕ) := by
    funext j
    fin_cases j
    · simp [m]
      rw [Nat.mul_add, hq]
      have he : 2 * ((p-1)*i) = (p-1)*(2*i) := by ring
      rw [he, Nat.mul_add, Nat.mul_add, mul_one]
      omega
    · simp [m]
      rw [Nat.mul_sub, Nat.mul_add, mul_one, Nat.mul_sub,
        show 2*(p*q) = p*(2*q) by ring, hq,
        show 2*((p-1)*i) = (p-1)*(2*i) by ring,
        show p*((p-1)*d) = (p-1)*(p*d) by ring]
      have hle := Nat.mul_le_mul_left (p-1) hi2
      omega
  exact hdim ▸ h

/-- The balanced two-factor case with all base-p digits even (Theorem 1.5(c)).
The dimension is twice the common characteristic exponent plus p−1. -/
theorem admissible_odd_balanced_two (hp : p ≠ 2)
    (hd : ∀ j : ℕ, Even ((d*((p-1)/2)) / p^j % p)) :
    let q := d*((p-1)/2)
    Admissible (fun _ : Fin 2 => PrimeGroup p 1) d
      (fun _ => 2*(q+(p-1)*(q/2))+p-1) := by
  dsimp only
  refine admissible_grouped_prime_of_zeros (singletonBlockEquiv 2)
    (primeGridZeros_of_odd_coeff hp (oddEuler_two_balanced_coeff_nonzero (Fact.out : p.Prime) d hd))
    fun _ => ?_
  simp [pow_one]
  have := (Fact.out : p.Prime).pos
  omega

/-- Theorem 1.5(c) in its printed dimension. -/
theorem admissible_odd_balanced_two_printed (hp : p ≠ 2)
    (hd : ∀ j : ℕ, Even ((d*((p-1)/2)) / p^j % p)) :
    Admissible (fun _ : Fin 2 => PrimeGroup p 1) d
      (fun _ => (p-1)*(d*(p+1)/2+1)) := by
  let q := d*((p-1)/2)
  have h := admissible_odd_balanced_two (d := d) hp hd
  have hqe : Even q := even_of_even_prime_digits (Fact.out : p.Prime) q hd
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  obtain ⟨s, hs⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hpplus : p+1 = 2*((p+1)/2) := by omega
  have hpminus : p-1 = 2*((p-1)/2) := by omega
  have hq : 2*q = (p-1)*d := calc
    2*q = (2*((p-1)/2))*d := by unfold q; ring
    _ = _ := congrArg (fun a => a*d) hpminus.symm
  have hqhalf : 2*(q/2) = q := by obtain ⟨a,ha⟩ := hqe; omega
  have hmul : d*(p+1)/2 = d*((p+1)/2) := by
    conv_lhs => rw [show p+1 = ((p+1)/2)*2 by omega, ← mul_assoc]
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hdim : 2*(q+(p-1)*(q/2))+p-1 = (p-1)*(d*(p+1)/2+1) := by
    rw [Nat.mul_add, show 2*((p-1)*(q/2)) = (p-1)*(2*(q/2)) by ring,
      hqhalf, hmul, Nat.mul_add, mul_one]
    have he : 2*q+(p-1)*q = (p+1)*q := by
      calc
        2*q+(p-1)*q = (2+(p-1))*q := by ring
        _ = _ := by congr 1; omega
    have he' : (p+1)*q = (p-1)*(d*((p+1)/2)) := calc
      (p+1)*q = (2*((p+1)/2))*q := congrArg (fun a => a*q) hpplus
      _ = (2*q)*((p+1)/2) := by ring
      _ = _ := by rw [hq]; ring
    rw [he, he']
    omega
  change Admissible (fun _ : Fin 2 => PrimeGroup p 1) d
    (fun _ => 2*(q+(p-1)*(q/2))+p-1) at h
  simpa only [hdim] using h

end TopComb.SimonProductTverberg
