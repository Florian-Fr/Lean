module

public import ProjectiveCodes.Main
public import TopComb.OddMaps.Icosahedron

@[expose] public section

/-!
# The icosahedral example

Example 4.5 follows from the explicit six-line projective code and the equal-coefficient
convex-hull intersection theorem. The function is arbitrary; no continuity is needed.
-/

noncomputable section
namespace ProjectiveCodes
open TopComb TopComb.Rips TopComb.OddMaps

/-- Example 4.5 of arXiv:2106.14677, with at most six points. -/
theorem example_4_5 (f : S 2 → Fin 5 → ℝ) :
    ∃ X : Finset (S 2), X.card ≤ 6 ∧
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤
        Real.pi - Real.arccos (Real.goldenRatio / (1 + Real.goldenRatio ^ 2))) ∧
      (convexHull ℝ (f '' (X : Set (S 2))) ∩
        convexHull ℝ ((fun x => f (-x)) '' (X : Set (S 2)))).Nonempty := by
  exact corollary_4_4_hulls (by norm_num) f (sub_le_sub_left icosahedron_projCode Real.pi)

end ProjectiveCodes
