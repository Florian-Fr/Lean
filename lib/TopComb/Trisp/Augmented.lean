module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import TopComb.Trisp.Gluing

/-!
# The empty simplex of a trisp

The gluing data of a trisp can be extended by a set `S₋₁` for the empty simplex: the ordered set
`[0] = ∅` has exactly one order-preserving injection into every ordered set, so an extension is a
functor on `WithTerminal SemiSimplexCategoryᵒᵖ` (`TopComb.AugmentedGluingData`), and the added
object `star` stands for the dimension `-1`. The set `S₋₁` is required to have at most one element.
If it is empty, then all sets of simplices are empty
(`TopComb.AugmentedGluingData.isEmpty_simplex`). If it has one element, then the extension carries
no further information: every gluing data has exactly one such extension, up to isomorphism
(`TopComb.GluingData.augment`, `TopComb.GluingData.augmentUnique`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Remark 2.46.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb

/-- Gluing data with a set of simplices of dimension `-1`. -/
abbrev AugmentedGluingData := WithTerminal SemiSimplexCategoryᵒᵖ ⥤ Type u

namespace AugmentedGluingData

variable (A : AugmentedGluingData.{u})

/-- The set of simplices of dimension `-1`. -/
abbrev EmptySimplex : Type u := A.obj .star

/-- The gluing data without the simplices of dimension `-1`. -/
abbrev toGluingData : GluingData.{u} := WithTerminal.incl ⋙ A

/-- The map from the `n`-simplices to the simplices of dimension `-1`. -/
def toEmptySimplex {n : ℕ} (s : A.toGluingData.Simplex n) : A.EmptySimplex :=
  A.map (WithTerminal.starTerminal.from (.of (op ⦋n⦌ₛ))) s

variable {A} in
/-- If there is no simplex of dimension `-1`, then there are no simplices. -/
theorem isEmpty_simplex [IsEmpty A.EmptySimplex] (n : ℕ) : IsEmpty (A.toGluingData.Simplex n) :=
  ⟨fun s => isEmptyElim (A.toEmptySimplex s)⟩

end AugmentedGluingData

namespace GluingData

variable (S : GluingData.{u})

/-- The extension of gluing data by one simplex of dimension `-1`. -/
def augment : AugmentedGluingData.{u} :=
  WithTerminal.lift S (Z := PUnit.{u + 1}) (fun _ => ↾fun _ => PUnit.unit) fun _ _ _ => rfl

instance : Unique S.augment.EmptySimplex := inferInstanceAs (Unique PUnit.{u + 1})

/-- The extension does not change the gluing data. -/
def augmentRestrict : S.augment.toGluingData ≅ S := WithTerminal.inclLift _ _ _

variable {S} in
/-- **The extension is unique**: all gluing data with exactly one simplex of dimension `-1` that
extend `S` are isomorphic to `S.augment`. -/
def augmentUnique (A : AugmentedGluingData.{u}) [Unique A.EmptySimplex] (e : A.toGluingData ≅ S) :
    A ≅ S.augment :=
  NatIso.ofComponents
    (fun X => match X with
      | .of x => e.app x
      | .star => (Equiv.ofUnique A.EmptySimplex PUnit.{u + 1}).toIso)
    (by
      intro X Y f
      match X, Y, f with
      | .of x, .of y, f => exact e.hom.naturality f
      | .of x, .star, f => rfl
      | .star, .star, f => rfl)

variable {S} in
/-- The isomorphism extends the given one. -/
theorem augmentUnique_app (A : AugmentedGluingData.{u}) [Unique A.EmptySimplex]
    (e : A.toGluingData ≅ S) (n : SemiSimplexCategoryᵒᵖ) :
    (augmentUnique A e).hom.app (.of n) = e.hom.app n := rfl

variable {S} in
/-- If a trisp has a simplex, then the only extension by at most one simplex of dimension `-1` is
the extension by exactly one. -/
theorem nonempty_emptySimplex (A : AugmentedGluingData.{u}) (e : A.toGluingData ≅ S) {n : ℕ}
    (s : S.Simplex n) : Nonempty A.EmptySimplex :=
  ⟨A.toEmptySimplex (e.inv.app _ s)⟩

end GluingData

end TopComb
