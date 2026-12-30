module

public import TopComb.TowerScatter.Accumulator
public import TopComb.TowerScatter.Product

/-!
# Scatter multiplication of sparse column tables

The inner loop reads a stored column without constructing its transport.
The equality with concatenation of moved lists proves correctness at the
requested grade. The outer loop charges one column lookup per source row.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable (A : Grading X) {s t : P}

/-- Charge further operations to a register. -/
def charge (r : Register A) (m : ℕ) : Register A := {r with steps := r.steps + m}

theorem charge_add (r : Register A) (m n : ℕ) :
    charge A (charge A r m) n = charge A r (m+n) := by simp [charge,add_assoc]

theorem consume_charge (L : List (Row A s)) (r : Register A) (m : ℕ) :
    consume A L (charge A r m) = charge A (consume A L r) m := by
  induction L generalizing r with
  | nil => rfl
  | cons j L ih =>
    have h : tick A (charge A r m) j = charge A (tick A r j) m := by
      simp [charge,tick,add_right_comm _ m]
    change consume A L (tick A (charge A r m) j) = _
    rw [h,ih]
    rfl

theorem consume_move (h : s ≤ t) (L : List (Row A s)) (r : Register A) :
    consume A (move A h L) r = consume A L r := by
  induction L generalizing r with
  | nil => rfl
  | cons j L ih => exact ih (tick A r j)

theorem consume_append (L H : List (Row A s)) (r : Register A) :
    consume A (L ++ H) r = consume A H (consume A L r) := List.foldl_append

variable {A} {B : Grading Y} {C : Grading Z}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℕ}

namespace Table

variable (D : Table A B f a) (E : Table B C g b)

/-- Scatter the rows of each referenced birth column into the register. -/
def scatter : List (Row B s) → Register C → Register C
  | [], r => r
  | j :: L, r => scatter L (consume C (E.col j.val) (charge C r 1))

theorem scatter_eq (L : List (Row B s)) (r : Register C) :
    E.scatter L r = charge C (consume C (E.increments s L) r) L.length := by
  induction L generalizing r with
  | nil => rfl
  | cons j L ih =>
    rw [scatter,ih,consume_charge,consume_charge,charge_add,List.length_cons,add_comm 1]
    change _ = charge C (consume C (move C j.property (E.col j.val) ++
      E.increments s L) r) _
    rw [consume_append,consume_move]

/-- Evaluate one column of the composite matrix from the two stored tables. -/
def demand (i : A.Labels) := E.scatter (D.col i) (clear C)

theorem demand_eq (i : A.Labels) :
    D.demand E i = charge C (consume C ((D.mul E).col i) (clear C)) (D.col i).length :=
  E.scatter_eq _ _

theorem demand_steps (i : A.Labels) :
    (D.demand E i).steps = (D.col i).length + 3 * ((D.mul E).col i).length := by
  rw [demand_eq,charge,(consume_spec _ _ _ (clear_balanced C)).2.2]
  simp [clear,add_comm]

theorem demand_bound (i : A.Labels) :
    (D.demand E i).steps ≤ a + 3 * (a*b) := by
  rw [demand_steps]
  exact Nat.add_le_add (D.bound _) (Nat.mul_le_mul_left _ ((D.mul E).bound _))

theorem demand_balanced (i : A.Labels) : Balanced C (D.demand E i) := by
  rw [demand_eq]
  exact (consume_spec _ _ _ (clear_balanced C)).2.1

theorem demand_vector (i : A.Labels) :
    vector C (A.birth i) (D.demand E i) = ((f ≫ g).app _).hom (initial A i) := by
  rw [demand_eq]
  change vector C (A.birth i) (consume C ((D.mul E).col i) (clear C)) = _
  rw [(consume_spec _ _ _ (clear_balanced C)).1,clear_vector,zero_add,(D.mul E).correct]

theorem demand_coeff (i : A.Labels) (j : C.Labels) :
    (D.demand E i).coeff j =
      C.columns.coord (A.birth i) j (((f ≫ g).app _).hom (initial A i)) := by
  rw [demand_eq]
  change (consume C ((D.mul E).col i) (clear C)).coeff j = _
  rw [consume_coord,(D.mul E).correct]
  exact zero_add _

end Table

end TopComb.TowerScatter
