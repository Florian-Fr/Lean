module

public import TopComb.TowerScatter.Integrated

/-!
# Array registers for the sparse scatter product

The coefficients are a vector indexed by global row numbers. The graveyard
entry is held separately. A single counter includes zeroing the vector,
initializing the extra entry and reading the source column pointer.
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

/-- Consecutive row numbers, shared by the tables and the accumulator. -/
def number (A : Grading X) : A.Labels ≃ Fin (Nat.card A.Labels) :=
  have := A.finite
  Finite.equivFin _

/-- Store the actual row numbers of a birth column. -/
def rowIds (A : Grading X) {s : P} (L : List (Row A s)) :=
  L.map (fun j => number A j.val)

/-- A vector of ordinary coefficients with a separate graveyard register. -/
structure Buffer (k : Type) (n : ℕ) where
  /-- The coefficient at each global index. -/
  data : Vector k n
  /-- The graveyard register. -/
  extra : k
  /-- Indexed word operations charged to this column. -/
  ticks : ℕ

namespace Buffer

variable {n : ℕ}

/-- Initialize all coordinates and read one column pointer. -/
def zero (k : Type) [Field k] (n : ℕ) : Buffer k n :=
  ⟨Vector.replicate n 0,0,n+2⟩

/-- Read an index and the corresponding field element, add and store the result,
then add and store the new value of the extra register. -/
def inc (u : Buffer k n) (j : Fin n) : Buffer k n :=
  ⟨u.data.set j.val (u.data[j.val] + 1),u.extra + 1,u.ticks + 6⟩

/-- Read a row number and follow the indicated column pointer. -/
def follow (u : Buffer k n) : Buffer k n := {u with ticks := u.ticks + 2}

/-- Execute a list of field increments. -/
def run (L : List (Fin n)) (u : Buffer k n) := L.foldl inc u

variable (A : Grading X) {s : P}

/-- Register contents and the exact charge, including initialization. -/
def Represents (u : Buffer k (Nat.card A.Labels)) (r : Register A) :=
  (∀ j, u.data[(number A j).val] = r.coeff j) ∧ u.extra = r.extra ∧
    u.ticks = Nat.card A.Labels + 2 + 2*r.steps

theorem zero_spec : Represents A (zero k _) (clear A) := by
  simp [Represents,zero,clear]

variable (u : Buffer k (Nat.card A.Labels)) (r : Register A)

theorem inc_spec (hu : Represents A u r) (j : Row A s) :
    Represents A (u.inc (number A j.val)) (tick A r j) := by
  obtain ⟨hc,he,hw⟩ := hu
  refine ⟨fun i => ?_,by simp [inc,tick,he],by simp only [inc,tick,hw]; omega⟩
  simp only [inc,tick,Finsupp.update_apply,Vector.getElem_set,hc]
  by_cases hi : i = j.val
  · subst i
    simp
  have hn := (number A).injective.ne hi
  have hv : (number A i).val ≠ (number A j.val).val := fun e => hn (Fin.ext e)
  simp [hi,Ne.symm hv]

theorem follow_spec (hu : Represents A u r) :
    Represents A u.follow (charge A r 1) := by
  exact ⟨hu.1,hu.2.1,by simp only [follow,charge,hu.2.2]; omega⟩

theorem run_spec (hu : Represents A u r) (L : List (Row A s)) :
    Represents A (run (rowIds A L) u) (consume A L r) := by
  induction L generalizing u r with
  | nil => exact hu
  | cons j L ih => exact ih _ _ (inc_spec A u r hu j)

end Buffer

end TopComb.TowerStorage
