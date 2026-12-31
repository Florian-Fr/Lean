module

public import TopComb.TowerRuntime.Ordered

/-!
# Arithmetic work over the principal matrices

A common padded size controls all the orders. Summing over the
grades costs at most one extra factor of the Hasse diagram size.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

variable [Fintype P] (D : Hasse P) (A : Presentation X) (s : P)
open FastReduction

variable {N : ℕ} (hn : 1 ≤ N) (hg : generators A.basis ≤ N) {ω : ℝ} (hω : 2 < ω)

include hn hg hω in
theorem total :
    ∑ s, (tiled D A s).2.weight ω ≤ constant ω * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  have ht : (Fintype.card P : ℝ) ≤ size P := by
    exact_mod_cast (show Fintype.card P ≤ size P by
      rw [size,Nat.card_eq_fintype_card]
      omega)
  have h (s : P) (_ : s ∈ Finset.univ) := tiled_le D A s hω
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  cases isEmpty_or_nonempty P with
  | inl h =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
    have := constant_nonneg hω
    positivity
  | inr h =>
    have hd : ((2^depth A : ℕ) : ℝ) ≤ 2 * ((N : ℝ) * size P) := by
      exact_mod_cast ((padded A).2.trans (Nat.mul_le_mul_left _ (capacity_bound A hn hg)))
    have ha := Real.rpow_le_rpow (by positivity) hd (show 0 ≤ ω by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at ha
    have hc : 0 ≤ 2 * factor ω + 5 := by linarith only [factor_ge hω]
    apply (mul_le_mul ht (mul_le_mul_of_nonneg_left ha hc) (by positivity)
      (by positivity)).trans_eq
    rw [Real.rpow_add_of_nonneg (by positivity) (by linarith) (by norm_num),Real.rpow_one]
    unfold constant
    ring

open StrassenProduct

include hn hg in
theorem seven_total :
    ((∑ s, (seven D A s).2 : ℕ) : ℝ) ≤
      1454 * (N : ℝ)^exponent * (size P : ℝ)^(exponent+1) := by
  have h (s : P) (_ : s ∈ Finset.univ) :
      ((seven D A s).2 : ℝ) ≤ 7 * (tiled D A s).2.weight exponent := by
    rw [seven_eq]
    exact expense_le _
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (TowerRuntime.total D A hn hg exponent_gt)
    (by norm_num : (0:ℝ) ≤ 7)).trans
  rw [← mul_assoc,← mul_assoc]
  gcongr
  exact coefficient_bound

end TopComb.TowerRuntime
