module

public import TopComb.TowerStorage.Buffer

/-!
# Indexed sparse matrices

A vector stores one pointer per column. Each entry in a pointed list
uses two words, the row number and the next pointer. The product takes
only integer indices in the inner loop.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

/-- A vector of column pointers with global row IDs. -/
abbrev Columns (m n : ℕ) := Vector (List (Fin n)) m

namespace Columns

variable {m n q : ℕ}

/-- The pointer vector and all allocated list cells, counting each column
separately even if some columns are identical. -/
def words (D : Columns m n) := m + 2 * ∑ i : Fin m, D[i.val].length

/-- Follow pointers in the second table and accumulate all the indicated rows. -/
def scatter (E : Columns n q) : List (Fin n) → Buffer k q → Buffer k q
  | [], u => u
  | j :: L, u => scatter E L (Buffer.run E[j.val] u.follow)

/-- Read the first pointer and initialize the buffer, then multiply. -/
def column (k : Type) [Field k] (D : Columns m n) (E : Columns n q) (i : Fin m) :=
  scatter E D[i.val] (Buffer.zero k q)

variable {A : Grading X} {B : Grading Y} {C : Grading Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℕ}
    (D : Table A B f a) (E : Table B C g b)

/-- Store a sparse table with one slot per column number. -/
def store : Columns (Nat.card A.Labels) (Nat.card B.Labels) :=
  Vector.ofFn fun i => rowIds B (D.col ((number A).symm i))

theorem read (i : A.Labels) :
    (store D)[(number A i).val] = rowIds B (D.col i) := by
  simp [store]
  exact congrArg (fun j => rowIds B (D.col j)) ((number A).symm_apply_apply i)

theorem words_eq : words (store D) = D.formation := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  unfold words Table.formation Table.records
  rw [← Equiv.sum_comp (number A)]
  simp only [read,rowIds,List.length_map]

theorem scatter_spec {s : P} (L : List (Row B s)) (u : Buffer k (Nat.card C.Labels))
    (r : Register C) (hu : Buffer.Represents C u r) :
    Buffer.Represents C (scatter (store E) (rowIds B L) u) (E.scatter L r) := by
  induction L generalizing u r with
  | nil => exact hu
  | cons j L ih =>
    change Buffer.Represents C (scatter (store E) (rowIds B L)
      (Buffer.run (store E)[(number B j.val).val] u.follow)) _
    rw [read,Table.scatter]
    exact ih _ _ (Buffer.run_spec _ _ _ (Buffer.follow_spec _ _ _ hu) _)

theorem column_spec (i : A.Labels) :
    Buffer.Represents C (column k (store D) (store E) (number A i)) (D.demand E i) := by
  rw [column,read]
  exact scatter_spec E _ _ _ (Buffer.zero_spec _)

/-- Work charged by the buffer program for every sparse system. -/
def ticks (k : Type) [Field k] (D : Columns m n) (E : Columns n q) :=
  ∑ i : Fin m, (column k D E i).ticks

theorem ticks_eq :
    ticks k (store D) (store E) = Nat.card A.Labels * Nat.card C.Labels + 2 * D.systems E := by
  have := A.finite
  let _ := Fintype.ofFinite A.Labels
  unfold ticks Table.systems
  rw [← Equiv.sum_comp (number A)]
  simp only [fun i => (column_spec D E i).2.2,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum,Nat.card_eq_fintype_card]
  ring

end Columns

end TopComb.TowerStorage
