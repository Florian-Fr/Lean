module

public import TopComb.TowerAlgorithm.Computed

/-!
# Gathering a sequence of pivot operations

A panel consists of pivot rows and vector columns. A single panel acts
by gathering those rows of the target matrix and subtracting the product
of its vector columns with the gathered matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

/-- A column and the index of its pivot row. -/
abbrev Panel (ι W : Type u) := List (ι × W)

/-- The low-rank part of the action. -/
def delta : Panel ι W → W →ₗ[k] W
  | [] => 0
  | (i,x)::p => (B.coord i).smulRight x + delta p

/-- Simultaneous elimination of the pivot rows. -/
def act (p : Panel ι W) : W →ₗ[k] W := LinearMap.id - delta B p

/-- Apply a linear operation to the vectors, keeping their labels. -/
def applyAll (f : W →ₗ[k] W) (l : List (V × W)) : List (V × W) :=
  l.map fun x => (x.1,f x.2)

omit [Finite ι] in
theorem delta_append (p q : Panel ι W) (x : W) :
    delta B (p ++ q) x = delta B p x + delta B q x := by
  induction p with
  | nil => simp [delta]
  | cons e p ih =>
    rcases e with ⟨i,v⟩
    simp [delta,ih,add_assoc]

omit [Finite ι] in
theorem delta_applyAll (p : Panel ι W) (f : W →ₗ[k] W) (x : W) :
    delta B (applyAll f p) x = f (delta B p x) := by
  induction p with
  | nil => simp [applyAll,delta]
  | cons e p ih =>
    rcases e with ⟨i,v⟩
    change delta B ((i,f v)::applyAll f p) x = _
    simp [delta,ih]

omit [Finite ι] in
theorem act_join (p q : Panel ι W) :
    act B (applyAll (act B q) p ++ q) = (act B q).comp (act B p) := by
  ext x
  rw [LinearMap.comp_apply,act,LinearMap.sub_apply,LinearMap.id_apply,delta_append,
    delta_applyAll,show act B p x = x - delta B p x by rfl,map_sub]
  change x - (act B q (delta B p x) + delta B q x) =
    (x - delta B q x) - act B q (delta B p x)
  abel

omit [Finite ι] in
theorem act_empty : act B [] = LinearMap.id := by simp [act,delta]

omit [Finite ι] in
theorem act_one (e : ι × W) : act B [e] = Elimination.clear B e := by
  cases e
  simp [act,delta,Elimination.clear]

end TopComb.FastReduction
