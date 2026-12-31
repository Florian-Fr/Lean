module

public import TopComb.StrassenProduct.Dyadic

/-!
# Subcubic reduction at each grade

The charged computation returns the original columns that form a
basis modulo older grades. The bound is uniform over all grades
and arbitrary finite posets.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open TopComb.FastReduction
open TopComb.PersistenceModules TopComb.PosetTowers TopComb.TowerBases
open TopComb.ForestResolution TopComb.TowerWork TopComb.TowerScatter TopComb.TowerEvents
open TopComb.TowerAlgorithm.Elimination

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

section

variable [Finite P] (A : Presentation X) (s : P)

/-- The ordered principal reduction at one grade. -/
def atGrade :=
  have := A.R.rel.finite
  passes (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (older A.F.grade A.F.relRel s) (A.F.cycleList s)

theorem atGrade_eq :
    atGrade A s = ((reduce A s).1,expense (reduce A s).2) := by
  have := A.R.rel.finite
  exact passes_eq (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (older A.F.grade A.F.relRel s) (A.F.cycleList s)

theorem atGrade_selected : (atGrade A s).1 = Set.range (A.F.reduce.value s) := by
  rw [atGrade_eq]
  exact retained A s

theorem dyadic (b : ℕ) (h : b ∈ (reduce A s).2.calls) : ∃ d, b = 2^d := by
  have := A.R.rel.finite
  obtain ⟨d,_,hd⟩ :=
    two_dyadic (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
      (older A.F.grade A.F.relRel s) (A.F.cycleList s) b h
  exact ⟨d,hd⟩

theorem atGrade_weight :
    ((atGrade A s).2 : ℝ) ≤ 7 * (reduce A s).2.weight exponent := by
  rw [atGrade_eq]
  exact expense_le _

end

theorem coefficient_bound :
    7 * constant exponent ≤ 1454 := by
  norm_num [constant,factor,base]

variable [Fintype P] (A : Presentation X) {N : ℕ} (hn : 1 ≤ N)
    (hg : generators A.basis ≤ N)

include hn hg in
theorem perGrade (s : P) :
    ((atGrade A s).2 : ℝ) ≤ 1454 * (N : ℝ)^exponent * (size P : ℝ)^exponent := by
  refine (atGrade_weight A s).trans ?_
  apply (mul_le_mul_of_nonneg_left (per_grade A hn hg exponent_gt s)
    (by norm_num : (0:ℝ) ≤ 7)).trans
  rw [← mul_assoc,← mul_assoc]
  gcongr
  exact coefficient_bound

include hn hg in
theorem total :
    ((∑ s, (atGrade A s).2 : ℕ) : ℝ) ≤
      1454 * (N : ℝ)^exponent * (size P : ℝ)^(exponent+1) := by
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun s _ => atGrade_weight A s).trans ?_
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (total_weight A hn hg exponent_gt)
    (by norm_num : (0:ℝ) ≤ 7)).trans
  rw [← mul_assoc,← mul_assoc]
  gcongr
  exact coefficient_bound

end TopComb.StrassenProduct
