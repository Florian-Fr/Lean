module

public import TopComb.FastReduction.TwoPass

/-!
# Divide-and-conquer reduction of the second differential

Apply the two scans to the actual older and current columns from
RelRel. The rank profile equals the chosen set indexing the projective
cover in Proposition 50 of arXiv:2505.08755.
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

variable [Finite P] (A : Presentation X) (s : P)

/-- A simultaneous bound on the rows and columns of every principal matrix. -/
def capacity := max 1 (Nat.card A.raw.rel.Labels + Nat.card A.raw.syz.Labels)

/-- A depth sufficient for every grade. -/
def depth := Nat.log 2 (capacity A) + 1

theorem padded : capacity A ≤ 2^depth A ∧ 2^depth A ≤ 2 * capacity A := by
  have h : 1 ≤ capacity A := le_max_left _ _
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,?_⟩
  rw [depth,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem enough_rows : Nat.card (RowIndex A s) ≤ 2^depth A := by
  have := A.R.rel.finite
  refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
  exact (Nat.le_add_right _ _).trans ((le_max_right 1 _).trans (padded A).1)

theorem enough_columns :
    (older A.F.grade A.F.relRel s).length + (A.F.cycleList s).length ≤ 2^depth A :=
  (column_count A s).trans
    ((Nat.le_add_left _ _).trans ((le_max_right 1 _).trans (padded A).1))

/-- The two-pass scan, on the same input as the sequential algorithm. -/
def reduce :=
  have := A.R.rel.finite
  two (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (older A.F.grade A.F.relRel s) (A.F.cycleList s)

theorem reduce_eq : (reduce A s).1 = (current A s).kept := by
  have := A.R.rel.finite
  have hc := enough_columns A s
  exact two_eq (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (older A.F.grade A.F.relRel s) (A.F.cycleList s) (by omega) (by omega) (enough_rows A s)

/-- Equality with the labels of the minimal matrix for every choice
of presentation data and every grade. -/
theorem retained : (reduce A s).1 = Set.range (A.F.reduce.value s) :=
  (reduce_eq A s).trans (Elimination.selected A s)

theorem reduce_weight {ω : ℝ} (hω : 2 < ω) :
    (reduce A s).2.weight ω ≤ (2 * factor ω + 5) * ((2^depth A : ℕ) : ℝ)^ω := by
  have := A.R.rel.finite
  exact two_weight (A.R.rel.columns.basis s) ((incl A.R.p).app s).hom (depth A)
    (older A.F.grade A.F.relRel s) (A.F.cycleList s) (enough_rows A s) hω

end TopComb.FastReduction
