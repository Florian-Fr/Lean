module

public import TopComb.FastReduction.Principal

/-!
# Summing the two-pass work over all grades

With N an upper bound on the generator count and t the size of
the Hasse diagram, the padded width at each grade is at most 2Nt.
The total includes every recorded square product call.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

open TopComb.PersistenceModules TopComb.PosetTowers TopComb.TowerBases
open TopComb.ForestResolution TopComb.TowerWork TopComb.TowerScatter TopComb.TowerEvents
open TopComb.TowerAlgorithm.Elimination

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

/-- The constant after rounding the full width to a power of two. -/
def constant (ω : ℝ) : ℝ := (2 * factor ω + 5) * 2^ω

theorem constant_nonneg {ω : ℝ} (hω : 2 < ω) : 0 ≤ constant ω :=
  mul_nonneg (by linarith only [factor_ge hω]) (by positivity)

variable [Fintype P] (A : Presentation X) {N : ℕ} (hn : 1 ≤ N)
    (hg : generators A.basis ≤ N) {ω : ℝ} (hω : 2 < ω)

include hn hg in
theorem capacity_bound [Nonempty P] : capacity A ≤ N * size P := by
  have ht : 1 ≤ size P := Nat.card_pos.trans_le (Nat.le_add_right _ _)
  refine max_le (Nat.mul_pos hn ht) ?_
  refine (Nat.add_le_add A.bounds.1 A.bounds.2).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_right _ hg

include hn hg hω in
theorem per_grade (s : P) :
    (reduce A s).2.weight ω ≤ constant ω * (N : ℝ)^ω * (size P : ℝ)^ω := by
  have : Nonempty P := ⟨s⟩
  have he : ((2^depth A : ℕ) : ℝ) ≤ 2 * ((N : ℝ) * size P) := by
    exact_mod_cast ((padded A).2.trans (Nat.mul_le_mul_left _ (capacity_bound A hn hg)))
  have h := Real.rpow_le_rpow (by positivity) he (show 0 ≤ ω by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at h
  exact (reduce_weight A s hω).trans
    ((mul_le_mul_of_nonneg_left h (by linarith only [factor_ge hω])).trans_eq
      (by unfold constant; ring))

include hn hg hω in
theorem total_weight :
    ∑ s, (reduce A s).2.weight ω ≤ constant ω * (N : ℝ)^ω * (size P : ℝ)^(ω+1) := by
  refine (Finset.sum_le_sum fun s _ => per_grade A hn hg hω s).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have ht : (Fintype.card P : ℝ) ≤ size P := by
    exact_mod_cast (show Fintype.card P ≤ size P by
      rw [size,Nat.card_eq_fintype_card]
      omega)
  have hc := constant_nonneg hω
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [Real.rpow_add_of_nonneg (by positivity) (by linarith) (by norm_num), Real.rpow_one]
  ring

end TopComb.FastReduction
