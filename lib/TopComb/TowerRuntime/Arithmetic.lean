module

public import TopComb.TowerRuntime.Rates

/-!
# Substitution of a uniform square product rate

All calls have dyadic side, including the intervening product between
the old and new columns. A single multiplication bound therefore
applies to the whole family of principal reductions.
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

variable {f : ℕ → ℕ} {ω C : ℝ} (hc : 1 ≤ C)
    (hf : ∀ d : ℕ, (f (2^d) : ℝ) ≤ C * ((2^d : ℕ) : ℝ)^ω)

include hc hf in
theorem cost_le :
    (cost f (tiled D A s).2 : ℝ) ≤ C * (tiled D A s).2.weight ω := by
  rw [cost,Bill.weight,Nat.cast_add,mul_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) hc)
    (calls hf _ (fun _ => dyadic D A s))

include hc hf in
theorem costs {N : ℕ} (hn : 1 ≤ N) (hg : generators A.basis ≤ N) (hω : 2 < ω) :
    ((∑ s, cost f (tiled D A s).2 : ℕ) : ℝ) ≤
      C * constant ω * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun s _ => cost_le D A s hc hf).trans
  rw [← Finset.mul_sum,mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (total D A hn hg hω) (by linarith)

theorem cubic {N t : ℕ} (hn : 1 ≤ N) (hω : 2 ≤ ω) :
    (N : ℝ)^2 * (t : ℝ)^3 ≤ (N : ℝ)^ω * (t : ℝ)^(ω+1) := by
  have ht : (t : ℝ)^3 ≤ (t : ℝ)^(ω+1) := by
    by_cases ht : t = 0
    · rw [ht,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0)]
      positivity
    have hy : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy (by push_cast; linarith)
  exact mul_le_mul (Bill.square_le hω hn) ht (by positivity) (by positivity)

end TopComb.TowerRuntime
