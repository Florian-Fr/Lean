module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Ring

/-!
# Polynomials with leading term `T^r`

Over a commutative ring `R`, possibly the zero ring, `TopComb.IsMonicOfRank r p` states that `p` is
`T^r` plus terms of degree less than `r`. The total Chern classes of complex vector bundles of rank
`r` are encoded by such polynomials.
-/

@[expose] public section

open Polynomial

namespace TopComb

/-- The polynomials `T^r + (terms of degree < r)`. -/
def IsMonicOfRank {R : Type*} [CommRing R] (r : ℕ) (p : R[X]) : Prop :=
  (p - X ^ r).degree < (r : WithBot ℕ)

namespace IsMonicOfRank

variable {R S : Type*} [CommRing R] [CommRing S] {r s : ℕ} {p q : R[X]}

theorem sub (hp : IsMonicOfRank r p) (hq : IsMonicOfRank r q) :
    (p - q).degree < (r : WithBot ℕ) := by
  rw [show p - q = (p - X ^ r) - (q - X ^ r) by ring]
  exact (degree_sub_le _ _).trans_lt (max_lt hp hq)

theorem coeff_self (hp : IsMonicOfRank r p) : p.coeff r = 1 := by
  have h := coeff_eq_zero_of_degree_lt hp
  rwa [coeff_sub, coeff_X_pow_self, sub_eq_zero] at h

theorem coeff_of_lt (hp : IsMonicOfRank r p) {i : ℕ} (hi : r < i) : p.coeff i = 0 := by
  have h := coeff_eq_zero_of_degree_lt (hp.trans (Nat.cast_lt.2 hi))
  rwa [coeff_sub, coeff_X_pow, ite_eq_right hi.ne', sub_zero] at h

theorem map (hp : IsMonicOfRank r p) (f : R →+* S) : IsMonicOfRank r (p.map f) := by
  have h : p.map f - X ^ r = (p - X ^ r).map f := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X]
  rw [IsMonicOfRank, h]
  exact degree_map_le.trans_lt hp

theorem degree_le (hp : IsMonicOfRank r p) : p.degree ≤ (r : WithBot ℕ) := by
  rw [show p = (p - X ^ r) + X ^ r by ring]
  exact (degree_add_le _ _).trans (max_le (le_of_lt hp) (degree_X_pow_le r))

theorem mul (hp : IsMonicOfRank r p) (hq : IsMonicOfRank s q) : IsMonicOfRank (r + s) (p * q) := by
  have h : p * q - X ^ (r + s) = (p - X ^ r) * q + X ^ r * (q - X ^ s) := by ring
  rw [IsMonicOfRank, h, Nat.cast_add]
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact ((degree_mul_le _ _).trans (add_le_add_right hq.degree_le _)).trans_lt
      (WithBot.add_lt_add_of_lt_of_le WithBot.coe_ne_bot hp le_rfl)
  · exact ((degree_mul_le _ _).trans (add_le_add_left (degree_X_pow_le r) _)).trans_lt
      (WithBot.add_lt_add_of_le_of_lt WithBot.coe_ne_bot le_rfl hq)

theorem eq_X_pow (hp : IsMonicOfRank 0 p) : p = 1 := by
  have h : p - X ^ 0 = 0 := degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hp)
  rw [← sub_eq_zero, ← h, pow_zero]

end IsMonicOfRank

theorem isMonicOfRank_X_pow {R : Type*} [CommRing R] (r : ℕ) : IsMonicOfRank r (X ^ r : R[X]) := by
  rw [IsMonicOfRank, sub_self, degree_zero]
  exact WithBot.bot_lt_coe _

theorem isMonicOfRank_add_sum {R : Type*} [CommRing R] (r : ℕ) (a : Fin r → R) :
    IsMonicOfRank r (X ^ r + ∑ i : Fin r, C (a i) * X ^ i.1) := by
  rw [IsMonicOfRank, add_sub_cancel_left]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun i _ ↦ ?_)
  exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)

end TopComb
