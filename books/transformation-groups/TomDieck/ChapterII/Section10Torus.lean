module

public import TomDieck.ChapterII.Section10Degrees
public import TopComb.EquivariantHomotopy.TorusRep.DegreeConstancy

/-!
# Chapter II, Section 10. Degrees of maps between homotopy representations of a torus

Proposition (10.18), p. 173. The statement is proved for all closed subgroups `H`; the case of the
trivial subgroup is the one in the book. The proof uses the classification of the homotopy
representations of a torus by the dimension function, III(5.16).
-/

@[expose] public section

namespace TomDieck

open MulAction TopComb
open HomotopyRep (Geometric RepOrientation)

variable {T X Y : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace Y] [MulAction T Y]
  {d : Subgroup T → ℕ} {k : ℕ}

/-- **Proposition II(10.18)** (p. 173), for all closed subgroups. If `X` and `Y` are homotopy
representations of the torus `T` with the same dimension function, `d(f^H) = ± d(f^T)`. -/
theorem proposition_II_10_18_subgroups (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d)
    (hY : Geometric Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap T X Y)
    {H : Subgroup T} (hH : IsClosed (H : Set T)) :
    display_II_10_17 oX oY f H = display_II_10_17 oX oY f ⊤ ∨
      display_II_10_17 oX oY f H = -display_II_10_17 oX oY f ⊤ :=
  Int.associated_iff.mp (TorusRep.associated_degreeFunction_top e hX hY oX oY f hH)

/-- **Proposition II(10.18)** (p. 173). If `X` and `Y` are homotopy representations of the torus `T`
with the same dimension function, then `d(f) = ± d(f^T)`. -/
theorem proposition_II_10_18 (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d)
    (hY : Geometric Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap T X Y) :
    display_II_10_17 oX oY f ⊥ = display_II_10_17 oX oY f ⊤ ∨
      display_II_10_17 oX oY f ⊥ = -display_II_10_17 oX oY f ⊤ :=
  have : T2Space T := e.toHomeomorph.symm.t2Space
  proposition_II_10_18_subgroups e hX hY oX oY f (by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton)

end TomDieck
