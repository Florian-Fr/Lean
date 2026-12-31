module

public import TopComb.FastReduction.Product

/-!
# Reading the tiled product back in the row basis

A batch of targets and a panel of width at most b use q square
multiplications when their ambient vectors have at most bq entries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- Read the indicated entry of an array of square tiles. -/
def read (b q : ℕ) (D : Fin q → Matrix (Fin b) (Fin b) k) (j r : ℕ) : k :=
  if h : 0 < b ∧ j < b ∧ r/b < q then
    D ⟨r/b,h.2.2⟩ ⟨r%b,Nat.mod_lt r h.1⟩ ⟨j,h.2.1⟩
  else 0

/-- Read a product column, undoing the partition into tiles. -/
def column (b q : ℕ) (D : Fin q → Matrix (Fin b) (Fin b) k) (j : ℕ) : W :=
  B.equivFun.symm fun i => read b q D j (position ι i).val

/-- Subtract from the target list using the array of q products. -/
def batch (b q : ℕ) (p : Panel ι W) (l : List (V × W)) : List (V × W) :=
  let D : Fin q → Matrix (Fin b) (Fin b) k := fun z => products B b p l z.val
  List.ofFn fun j : Fin l.length => (l[j.val].1,l[j.val].2 - column B b q D j.val)

theorem column_eq (p : Panel ι W) (l : List (V × W)) {b q : ℕ}
    (hp : p.length ≤ b) (hl : l.length ≤ b) (h : Nat.card ι ≤ q*b) (j : Fin l.length) :
    column B b q (fun z => products B b p l z.val) j.val = delta B p l[j.val].2 := by
  apply B.equivFun.injective
  rw [column,LinearEquiv.apply_symm_apply]
  funext i
  let r := (position ι i).val
  have hj := j.isLt.trans_le hl
  have hb : 0 < b := (Nat.zero_le _).trans_lt hj
  have hr : r/b < q := (Nat.div_lt_iff_lt_mul hb).mpr ((position ι i).isLt.trans_le h)
  have hm : r%b + b*(r/b) < Nat.card ι := by
    rw [Nat.mod_add_div]
    exact (position ι i).isLt
  change read b q _ j.val r = B.coord i _
  rw [read,dite_eq_left (show 0 < b ∧ j.val < b ∧ r/b < q from ⟨hb,hj,hr⟩)]
  have he : (position ι).symm ⟨r%b+b*(r/b),hm⟩ = i :=
    (congrArg (position ι).symm (Fin.ext (Nat.mod_add_div r b) :
      (⟨r%b+b*(r/b),hm⟩ : Fin _) = position ι i)).trans ((position ι).symm_apply_apply i)
  exact (result B p l hp ⟨j.val,hj⟩ j.isLt ⟨r%b,Nat.mod_lt r hb⟩ (r/b) hm).trans
    (congrArg (fun a => B.coord a _) he)

theorem batch_eq (p : Panel ι W) (l : List (V × W)) {b q : ℕ}
    (hp : p.length ≤ b) (hl : l.length ≤ b) (h : Nat.card ι ≤ q*b) :
    batch B b q p l = applyAll (act B p) l := by
  unfold batch applyAll
  conv_rhs => arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  rw [column_eq B p l hp hl h]
  rfl

end TopComb.FastReduction
