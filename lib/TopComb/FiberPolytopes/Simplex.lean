module

public import TopComb.FiberPolytopes.Basic
public import TopComb.Subdivisions.PointsOnLine

/-!
# The monotone path polytope of a simplex

Let `a 0 < a 1 < ⋯ < a (m + 1)` be real numbers and consider the linear functional on the simplex of
dimension `m + 1` whose values at the vertices are these numbers. The fiber polytope of this
functional is the monotone path polytope of the simplex.

* `monotonePathSimplexOrderIso`: **the monotone path polytope of a simplex of dimension `m + 1` is
  combinatorially a cube of dimension `m`.**

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
-/

@[expose] public section

open MeasureTheory TopComb.Subdivisions
open Set (range)

namespace TopComb.FiberPolytopes

variable {m : ℕ} {a : Fin (m + 2) → ℝ}

/-- **The monotone path polytope of a simplex** of dimension `m + 1` has the face poset of the cube
of dimension `m`. -/
noncomputable def monotonePathSimplexOrderIso (ha : StrictMono a) :
    {F : Set (Fin (m + 2) → ℝ) // F ∈ PaperLib.polytopeFaces
        (fiberPolytope volume (convexHull ℝ (range fun i => (Pi.single i 1 : Fin (m + 2) → ℝ)))
          (Fintype.linearCombination ℝ a))} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (Set.Icc (0 : Fin m → ℝ) 1)} := by
  have h : (fun i => Fintype.linearCombination ℝ a (Pi.single i (1 : ℝ))) = a := funext fun i => by
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  refine (fiberFaceOrderIso volume (p := fun i => (Pi.single i 1 : Fin (m + 2) → ℝ))
    (π := Fintype.linearCombination ℝ a)
    (by rw [h]; exact affineSpan_eq_top_of_strictMono ha)).symm.trans ?_
  rw [h]
  let e : {S : Subdivision a // S.IsCoherent fun i => Pi.single i (1 : ℝ)} ≃o
      {S : Subdivision a // S.IsRegular} :=
    ⟨Equiv.subtypeEquivRight fun S => by
      convert isCoherent_single_iff (S := S), Iff.rfl⟩
  exact e.trans ((lineSignsOrderIso ha).trans (tightSystem_cube m).orderIso)

end TopComb.FiberPolytopes
