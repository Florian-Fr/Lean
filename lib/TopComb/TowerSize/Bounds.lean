module

public import TopComb.TowerSize.Quotients
public import TopComb.TowerBases.Selected

/-!
# The first two column bounds of Theorem 25

For a minimal partial resolution, the sharp counts depend only on the
number of generator labels and the Hasse diagram. The argument applies
over every field and does not require a bound on the dimension of a simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

open TopComb.TowerBases

variable (R : Resolution X)

/-- Local count of first relations. -/
theorem first_at (h : Minimal R) (s : P) : born R.rel s ≤ Nat.card R.graded.Labels := by
  rw [born, label_count]
  exact first_bound R h s

/-- Local count of second relations, including zero at all minimal grades. -/
theorem second_at [Finite P] (h : Minimal R) (s : P) :
    born R.syz s ≤ incoming s * Nat.card R.graded.Labels := by
  rw [born, label_count]
  exact second_bound R h s

/-- Theorem 25(1), column bound for the minimal presentation. -/
theorem first_columns [Finite P] (h : Minimal R) :
    Nat.card R.rel.Labels ≤ Nat.card R.graded.Labels * Nat.card P := by
  let _ := Fintype.ofFinite P
  rw [← sum_born]
  refine (Finset.sum_le_sum fun i _ => first_at R h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- Upper bound paired with Proposition 48. -/
theorem second_columns [Finite P] (h : Minimal R) :
    Nat.card R.syz.Labels ≤ Nat.card R.graded.Labels * edges P := by
  let _ := Fintype.ofFinite P
  rw [← sum_born]
  refine (Finset.sum_le_sum fun i _ => second_at R h i).trans ?_
  rw [← Finset.sum_mul, sum_incoming, mul_comm]

/-- Both bounds with the paper's input size, allowing for extra edge events. -/
theorem columns [Finite P] (h : Minimal R) (events : ℕ) :
    Nat.card R.rel.Labels ≤ (Nat.card R.graded.Labels + events) * Nat.card P ∧
    Nat.card R.syz.Labels ≤ (Nat.card R.graded.Labels + events) * edges P :=
  ⟨(first_columns R h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    (second_columns R h).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

end TopComb.TowerSize
