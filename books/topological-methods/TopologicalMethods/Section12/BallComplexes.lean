module

public import TopComb.PolyhedralSpheres.BallComplexes

/-!
# Section 12: regular cell complexes as families of balls

A. Björner, *Topological methods*, item 12.4, p. 1861.

The unit balls are those of the maximum norm of `ℝ^d = Fin d → ℝ`. A cell complex is a CW complex
`X`, `CW.closedCells X` is the set of its closed cells, and the class `CW.IsRegularCW` says that the
characteristic maps are injective on the closed balls.
-/

public section

open Set Metric TopComb.CW Topology

universe u

namespace TopologicalMethods

variable {X : Type u} [TopologicalSpace X]

/-- **12.4, interior and boundary of a ball** (p. 1861): for a subset `B` of a space `X` and a
homeomorphism `e` from the closed unit ball of `ℝ^d` to `B`, the interior of `B` is the image of the
open unit ball, and the boundary of `B` is the image of the unit sphere. Neither of them depends on
the choice of `d` and `e`. -/
theorem item_12_4_interior {B : Set X} {d : ℕ} (e : closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)
    (v : closedBall (0 : Fin d → ℝ) 1) :
    ((e v : X) ∈ ballInterior B ↔ ‖v.1‖ < 1) ∧ ((e v : X) ∈ ballBoundary B ↔ ‖v.1‖ = 1) :=
  ⟨apply_mem_ballInterior_iff e v, apply_mem_ballBoundary_iff e v⟩

/-- **12.4, ball complexes** (p. 1861): let `𝓑` be a finite family of balls in a Hausdorff space
`X`. There is a regular cell complex on `X` whose closed cells are the members of `𝓑` if and only if

* the interiors of the balls in `𝓑` partition `X`: every point lies in exactly one of them, and
* the boundary of every ball in `𝓑` is the union of some other balls in `𝓑`; for a ball of
  dimension `0` this is the empty union. -/
theorem item_12_4_ball_complexes [T2Space X] {𝓑 : Set (Set X)} (hfin : 𝓑.Finite)
    (hball : ∀ B ∈ 𝓑, ∃ d : ℕ, Nonempty (closedBall (0 : Fin d → ℝ) 1 ≃ₜ B)) :
    (∃ _ : CWComplex (univ : Set X), IsRegularCW (univ : Set X) ∧ closedCells X = 𝓑) ↔
      (∀ x, ∃! B, B ∈ 𝓑 ∧ x ∈ ballInterior B) ∧
        ∀ B ∈ 𝓑, ∃ 𝓒 ⊆ 𝓑, B ∉ 𝓒 ∧ ballBoundary B = ⋃₀ 𝓒 :=
  exists_isRegularCW_closedCells_eq_iff hfin hball

end TopologicalMethods
