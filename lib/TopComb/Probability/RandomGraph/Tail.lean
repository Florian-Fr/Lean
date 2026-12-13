module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A lower tail bound for independent types

Vertices `w ∈ W` receive independent random "types" `τ w ∈ T` with law `π`; the weight of an
assignment `τ : W → T` is `∏_w π (τ w)`. `sum_prod_mul_ite_card_le_le` is the Chernoff-type lower
tail for the number of vertices whose type lies in `S ⊆ T`:

  `P(#{w | τ w ∈ S} ≤ a) ≤ exp (a - |W| π(S) / 2)`,

proved by the exponential moment `E[e^{-#}] = (1 - (1 - e^{-1}) π(S))^{|W|}`. With `a = 0` it
bounds the probability that no vertex has a type in `S`.
-/

@[expose] public section

namespace TopComb.RandomGraph

open Finset

/-- **Lower tail for independent types.** -/
theorem sum_prod_mul_ite_card_le_le {W T : Type*} [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
    (π : T → ℝ) (hπ : ∀ t, 0 ≤ π t) (hsum : ∑ t, π t = 1) (S : Finset T) (a : ℝ) :
    ∑ τ : W → T, (∏ w, π (τ w)) *
        (if ((univ.filter fun w => τ w ∈ S).card : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (a - Fintype.card W * (∑ t ∈ S, π t) / 2) := by
  classical
  set πS := ∑ t ∈ S, π t with hπS
  have hπS0 : 0 ≤ πS := sum_nonneg fun t _ => hπ t
  set f : T → ℝ := fun t => π t * Real.exp (-(if t ∈ S then 1 else 0)) with hf
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have := Real.add_one_le_exp 1
    exact inv_anti₀ (by norm_num) (by linarith)
  -- the exponential moment of one vertex
  have hf_sum : ∑ t, f t = 1 - (1 - Real.exp (-1)) * πS := by
    have : ∀ t, f t = π t - (if t ∈ S then (1 - Real.exp (-1)) * π t else 0) := by
      intro t
      simp only [hf]
      split_ifs
      · ring
      · simp
    simp_rw [this, sum_sub_distrib, hsum, sum_ite_mem, univ_inter, ← mul_sum, hπS]
  have hf_le : ∑ t, f t ≤ Real.exp (-(πS / 2)) := by
    rw [hf_sum]
    refine (Real.one_sub_le_exp_neg _).trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hf_nonneg : 0 ≤ ∑ t, f t := sum_nonneg fun t _ => mul_nonneg (hπ t) (Real.exp_pos _).le
  -- the indicator is at most `exp (a - #)`
  have hind : ∀ τ : W → T, (if ((univ.filter fun w => τ w ∈ S).card : ℝ) ≤ a then (1 : ℝ) else 0)
      ≤ Real.exp a * ∏ w, Real.exp (-(if τ w ∈ S then 1 else 0)) := by
    intro τ
    rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib]
    have hcard : ((univ.filter fun w => τ w ∈ S).card : ℝ) =
        ∑ w, (if τ w ∈ S then (1 : ℝ) else 0) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    split_ifs with h
    · rw [← sub_eq_add_neg, Real.one_le_exp_iff]
      rw [hcard] at h
      linarith
    · exact (Real.exp_pos _).le
  calc ∑ τ : W → T, (∏ w, π (τ w)) *
        (if ((univ.filter fun w => τ w ∈ S).card : ℝ) ≤ a then 1 else 0)
      ≤ ∑ τ : W → T, (∏ w, π (τ w)) * (Real.exp a * ∏ w, Real.exp (-(if τ w ∈ S then 1 else 0))) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hind τ)
          (prod_nonneg fun w _ => hπ (τ w))
    _ = Real.exp a * ∑ τ : W → T, ∏ w, f (τ w) := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [hf]
        simp only [prod_mul_distrib]
        ring
    _ = Real.exp a * ∏ _w : W, ∑ t, f t := by
        rw [Fintype.prod_sum (fun (_ : W) t => f t)]
    _ ≤ Real.exp a * ∏ _w : W, Real.exp (-(πS / 2)) := by
        gcongr with w
    _ = Real.exp (a - Fintype.card W * πS / 2) := by
        rw [prod_const, card_univ, ← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

end TopComb.RandomGraph
