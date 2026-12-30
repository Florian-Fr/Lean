module

public import TopComb.TowerScatter.Lists

/-!
# Sparse products for Lift

Each label in a right factor column prompts one lookup of a left
factor column. Concatenation gives the sequence of row increments
before cancellation, including the cases of empty lists.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable {A : Grading X} {B : Grading Y} {C : Grading Z}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℕ} {s : P}

namespace Table

variable (D : Table A B f a) (E : Table B C g b)

/-- The row increments in the product. -/
def increments (s : P) (L : List (Row B s)) := L.flatMap (E.get s)

theorem increments_value (L : List (Row B s)) :
    value C s (E.increments s L) = (g.app s).hom (value B s L) := by
  induction L with
  | nil => rw [value_nil,map_zero]; rfl
  | cons j L ih =>
    change value C s (E.get s j ++ E.increments s L) = _
    rw [value_append,ih,value_cons,map_add,E.get_value]

theorem increments_length (L : List (Row B s)) :
    (E.increments s L).length ≤ L.length * b := by
  induction L with
  | nil => simp [increments]
  | cons j L ih =>
    change (E.get s j ++ E.increments s L).length ≤ _
    rw [List.length_append,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (E.get_length _)

/-- Product column table. -/
def mul : Table A C (f ≫ g) (a*b) where
  col i := E.increments _ (D.col i)
  correct i := by rw [increments_value,D.correct,comp_val]
  bound i := (E.increments_length _).trans (Nat.mul_le_mul_right _ (D.bound _))

/-- The total number of row occurrences across the birth columns. -/
def records :=
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  ∑ i, (D.col i).length

theorem records_le : D.records ≤ Nat.card A.Labels * a := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  refine (Finset.sum_le_sum fun i _ => D.bound i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem product_records : (D.mul E).records ≤ D.records * b := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  unfold records
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => E.increments_length (D.col i)

end Table

end TopComb.TowerScatter
