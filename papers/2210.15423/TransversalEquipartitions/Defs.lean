module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Radon pairs

Disjoint labeled vertex sets form a Radon pair when their convex hulls intersect.
Minimality means that deleting vertices from either side destroys the intersection.
-/

namespace TransversalEquipartitions

/-- Euclidean space with coordinates indexed by `Fin d`. -/
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A Radon pair of a labeled configuration, as in Section 2 of arXiv:2210.15423. -/
def IsRadonPair {n d : ℕ} (a : Fin n → Pt d) (I J : Finset (Fin n)) : Prop :=
  Disjoint I J ∧
    (convexHull ℝ (a '' (I : Set (Fin n))) ∩ convexHull ℝ (a '' (J : Set (Fin n)))).Nonempty

/-- A Radon pair minimal on each side, as in Proposition 2.1 of arXiv:2210.15423. -/
def IsMinRadonPair {n d : ℕ} (a : Fin n → Pt d) (I J : Finset (Fin n)) : Prop :=
  IsRadonPair a I J ∧
    (∀ I' ⊂ I,
      convexHull ℝ (a '' (I' : Set (Fin n))) ∩ convexHull ℝ (a '' (J : Set (Fin n))) = ∅) ∧
    ∀ J' ⊂ J,
      convexHull ℝ (a '' (I : Set (Fin n))) ∩ convexHull ℝ (a '' (J' : Set (Fin n))) = ∅

end TransversalEquipartitions
