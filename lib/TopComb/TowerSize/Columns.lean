module

public import TopComb.PosetTowers.Resolution
public import Mathlib.Order.Atoms

/-!
# Numbers of columns in graded presentations

The number of columns of a graded matrix is summed over birth grades.
At a given grade the active columns are indexed by the principal ideal.
These counts are used in Theorem 25 and Proposition 48 of arXiv:2505.08755.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

/-- Number of elementary projectives born at a grade. -/
def born (A : Grading X) (s : P) := Nat.card {i // A.birth i = s}

/-- In-degree of a vertex of the Hasse diagram. -/
def incoming (s : P) := Nat.card {t // t ⋖ s}

/-- Directed edges of the Hasse diagram, grouped by their upper endpoint. -/
def edges (P : Type*) [PartialOrder P] := Nat.card (Σ s : P, {t // t ⋖ s})

theorem sum_incoming [Fintype P] : ∑ s : P, incoming s = edges P :=
  Nat.card_sigma.symm

theorem sum_born [Fintype P] (A : Grading X) : ∑ s, born A s = Nat.card A.Labels := by
  have := A.finite
  exact Nat.card_sigma.symm.trans (Nat.card_congr (Equiv.sigmaFiberEquiv A.birth))

theorem available (A : Grading X) (s : P) :
    finrank k (X.obj s) ≤ Nat.card A.Labels := by
  have := A.finite
  rw [finrank_eq_nat_card_basis (A.columns.basis s)]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- The rank at a grade counts all labels whose birth precedes it, including
the labels born at the grade itself. -/
theorem rank_at (A : Grading X) [Fintype P] (s : P) :
    finrank k (X.obj s) = ∑ t : P, if t ≤ s then born A t else 0 := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  rw [finrank_eq_nat_card_basis (A.columns.basis s), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, ← Finset.sum_fiberwise Finset.univ A.birth]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hh (i) (hi : A.birth i = t) :
      (if s ∈ Set.Ici (A.birth i) then 1 else 0 : ℕ) = if t ≤ s then 1 else 0 := by
    simp [hi]
  rw [Finset.sum_congr rfl (fun i hi => hh i (Finset.mem_filter.mp hi).2)]
  simp only [born, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, smul_eq_mul]
  split <;> simp

end TopComb.TowerSize
