module

public import GeodesicComplexity.OctaOpposite

@[expose] public section

/-!
# Unfoldings indexed by coordinate changes

To pass between any two faces in Section 3.3 of arXiv:2508.19362, it suffices to consider
the orders in which the coordinates of opposite sign vanish.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

/-- Develop the terminal triangle by reflecting across each separating side in reverse order. -/
def unfoldList (l : List (Fin 3)) (y : Vec) : Vec := l.foldr bounce y

/-- A strict change of sign requires crossing a coordinate plane. -/
def flips (x y : Surface) (i : Fin 3) : Prop := pos x i * pos y i < 0

/-- Length of a straight segment to a specified developed copy. -/
def cost (l : List (Fin 3)) (x : Surface × Surface) : ℝ :=
  dist (fold x.1) (unfoldList l (fold x.2))

lemma sum_unfoldList (l : List (Fin 3)) (y : Vec) :
    (∑ j, unfoldList l y j) = ∑ j, y j := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (sum_bounce i (unfoldList l y)).trans ih

@[continuity, fun_prop]
lemma continuous_fold : Continuous fold := by
  unfold fold
  fun_prop

end GeodesicComplexity.Octahedron
