module

public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Vanishing homotopy groups and homotopy equivalences

* `TopComb.subsingleton_homotopyGroup_of_homotopyEquiv`: if a homotopy group of a space `Y` is
  trivial for all base points, then the same holds for every space that is homotopy equivalent
  to `Y`.
-/

public section

open scoped ContinuousMap

namespace TopComb

/-- Spaces with trivial homotopy groups at all points are invariant under homotopy equivalence. The
statement is for the homotopy groups of maps of the cube with the finite index type `N`; for
`N = Fin n` it is about `π_ n`. -/
theorem subsingleton_homotopyGroup_of_homotopyEquiv {N X Y : Type*} [Finite N] [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (h : ∀ y : Y, Subsingleton (HomotopyGroup N Y y)) (x : X) :
    Subsingleton (HomotopyGroup N X x) :=
  have := h (e.toFun x)
  (HomotopyGroup.equivOfHomotopyEquiv e x).subsingleton

end TopComb
