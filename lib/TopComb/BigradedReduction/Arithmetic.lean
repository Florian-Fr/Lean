module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Arithmetic work in the reduction to bigraded presentations

Coefficient formulas are trees of field instructions with indexed loads. Each
node costs one unit, including each constant and each read. The addresses are
separate from the coefficient data. A table is materialized entry by entry.
-/

@[expose] public section

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K]

/-- A formula on an array of coefficients indexed by `A`. -/
inductive Formula (A : Type)
  | zero
  | one
  | read (addr : A)
  | mul (x y : Formula A)
  | neg (x : Formula A)
  | div (x y : Formula A)

namespace Formula

variable {A : Type}

/-- Evaluate a field formula with the specified input. -/
def eval (a : A → K) : Formula A → K
  | .zero => 0
  | .one => 1
  | .read i => a i
  | .mul x y => x.eval a * y.eval a
  | .neg x => -x.eval a
  | .div x y => x.eval a / y.eval a

/-- Count of coefficient reads, loads of constants and field operations. -/
def work : Formula A → ℕ
  | .zero | .one | .read _ => 1
  | .neg x => x.work + 1
  | .mul x y | .div x y => x.work + y.work + 1

/-- Divisors must evaluate to nonzero field elements. -/
def valid (a : A → K) : Formula A → Prop
  | .zero | .one | .read _ => True
  | .neg x => x.valid a
  | .mul x y => x.valid a ∧ y.valid a
  | .div x y => x.valid a ∧ y.valid a ∧ y.eval a ≠ 0

/-- Table of values produced by a rectangular family of formulas. -/
def table {I J : Type} (a : A → K) (f : I → J → Formula A) : Matrix I J K :=
  Matrix.of fun i j => (f i j).eval a

/-- Total work in the table. -/
def cost {I J : Type} [Fintype I] [Fintype J] (f : I → J → Formula A) : ℕ :=
  ∑ i, ∑ j, (f i j).work

theorem cost_eq {I J : Type} [Fintype I] [Fintype J] (f : I → J → Formula A) {c : ℕ}
    (h : ∀ i j, (f i j).work = c) : cost f = Fintype.card I * Fintype.card J * c := by
  simp [cost,h,mul_assoc]

/-- Four coefficient reads, two multiplications, one negation and one division. -/
def ratio {I J : Type} (i z : I) (j w : J) : Formula (I × J) :=
  .div (.neg (.mul (.read (i,j)) (.read (z,w)))) (.mul (.read (i,w)) (.read (z,j)))

theorem ratio_work {I J : Type} (i z : I) (j w : J) : (ratio i z j w).work = 8 := rfl

theorem ratio_valid {I J : Type} (a : I × J → K) (i z : I) (j w : J) :
    (ratio i z j w).valid a ↔ a (i,w) ≠ 0 ∧ a (z,j) ≠ 0 := by
  simp [ratio,valid,eval]

end Formula

end TopComb.BigradedReduction
