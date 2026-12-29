module

public import TopComb.ShortIE.Potential
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Basic

/-! # A bound on the number of selected elements in each region

For Theorem 1.1 of arXiv:1207.2591, the final potential leaves room
to select one point of every required region that is missed.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

variable {ι : Type*} [DecidableEq ι]
  {V : Finset (Finset ι)} {m K b : ℕ} {p : ℚ}

theorem energy_start (hm : 0 < m) (hv : #V ≤ m) (hp : 0 ≤ p)
    (hb : (m : ℚ)*(1+p)^K < 2^b)
    (hk : ∀ A ∈ V, #A ≤ K) (U : Finset ι) (hu : ∀ A ∈ V, A ⊆ U) :
    energy V m b p ∅ U < 2 * 2^b := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have h (A : Finset ι) (ha : A ∈ V) :
      weight m b p A ∅ U ≤ (1+p)^K + 2^b * (1 / (m : ℚ)) := by
    simp only [weight,miss,inter_empty,card_empty,pow_zero,one_mul,
      inter_eq_left.mpr (hu A ha),disjoint_empty_right,and_true]
    refine add_le_add (pow_le_pow_right₀ (by linarith) (hk A ha))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    split
    next ha =>
      rw [le_div_iff₀ hm',mul_comm]
      exact ha
    positivity
  refine (sum_le_sum h).trans_lt ?_
  rw [sum_const,nsmul_eq_mul]
  have hv' : (#V : ℚ) ≤ m := by exact_mod_cast hv
  refine (mul_le_mul_of_nonneg_right hv' (by positivity)).trans_lt ?_
  rw [mul_add,mul_left_comm (m : ℚ),mul_one_div_cancel hm'.ne',mul_one]
  linarith

/-- The required regions missed by `H`. -/
def missing (V : Finset (Finset ι)) (m : ℕ) (p : ℚ) (H : Finset ι) :=
  V.filter fun A => required m p A ∧ Disjoint A H

theorem energy_end {H A : Finset ι} (ha : A ∈ V)
    (he : energy V m b p H ∅ < 2 * 2^b) :
    #(A ∩ H) + #(missing V m p H) ≤ b := by
  have hx : energy V m b p H ∅ = (∑ B ∈ V, (2:ℚ)^#(B ∩ H)) +
      2^b * #(missing V m p H) := by
    simp only [energy,weight,miss,inter_empty,card_empty,pow_zero,mul_one,
      sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,missing]
  rw [hx] at he
  have hl : (2:ℚ)^#(A ∩ H) ≤ ∑ B ∈ V, (2:ℚ)^#(B ∩ H) :=
    single_le_sum (f := fun B => (2:ℚ)^#(B ∩ H)) (fun _ _ => by positivity) ha
  have hc : #(missing V m p H) ≤ 1 := by
    by_contra! h
    have : (2 : ℚ) ≤ #(missing V m p H) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (2:ℚ)^b by positivity),
      show 0 < (2:ℚ)^#(A ∩ H) by positivity]
  rcases Nat.eq_zero_or_pos #(missing V m p H) with h|h
  · rw [h,Nat.add_zero]
    rw [h,Nat.cast_zero] at he
    by_contra! hv
    have := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show b+1 ≤ #(A ∩ H) from hv)
    rw [pow_succ] at this
    linarith
  have h₁ : #(missing V m p H) = 1 := by omega
  rw [h₁,Nat.cast_one] at he
  by_contra! hv
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show b ≤ #(A ∩ H) by omega)]

end TopComb.ShortIE
