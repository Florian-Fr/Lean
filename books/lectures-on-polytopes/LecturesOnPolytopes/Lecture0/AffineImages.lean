module

public import TopComb.Polytopes.CentralSymmetry

/-!
# Lecture 0: affine images of simplices, crosspolytopes and cubes

G. M. Ziegler, *Lectures on Polytopes*, Example 0.9, pp. 16–17, and Exercise 0.2.

The images of polytopes under affine maps are treated in
`LecturesOnPolytopes.Lecture0.Simplices`. The simplex `Δ_n` is the convex hull of the unit vectors
in `ℝ^(n + 1)`, and the crosspolytope of dimension `n + 1` is the convex hull of the vectors `±e_i`
in `ℝ^(n + 1)`. The empty polytope is no affine image of such a polytope and is excluded.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Example 0.9, polytopes are projections of simplices** (pp. 16–17). A nonempty set is a
polytope if and only if it is the image of a standard simplex under an affine map. -/
theorem example_0_9_simplex : (IsPolytope P ∧ P.Nonempty) ↔
    ∃ (n : ℕ) (π : (Fin (n + 1) → ℝ) →ᵃ[ℝ] E),
      P = π '' convexHull ℝ (range fun i => Pi.single i 1) :=
  exists_image_simplex_iff

/-- **Example 0.9, centrally symmetric polytopes** (p. 17, with Exercise 0.2). A nonempty polytope
has a center `c`, that is, `c + x ∈ P` if and only if `c - x ∈ P`, if and only if it is the image of
a crosspolytope under an affine map. -/
theorem example_0_9_centrally_symmetric :
    (IsPolytope P ∧ P.Nonempty ∧ ∃ c, ∀ x, c + x ∈ P ↔ c - x ∈ P) ↔
      ∃ (n : ℕ) (π : (Fin (n + 1) → ℝ) →ᵃ[ℝ] E), P = π '' convexHull ℝ
        (range (fun i => (Pi.single i 1 : Fin (n + 1) → ℝ)) ∪ range fun i => -Pi.single i 1) :=
  exists_image_crosspolytope_iff

/-- **Example 0.9, zonotopes** (p. 17). The images of cubes under affine maps are the translates of
the sets `∑ [0, v i]`, and they are centrally symmetric. -/
theorem example_0_9_zonotope :
    ((∃ (n : ℕ) (π : (Fin n → ℝ) →ᵃ[ℝ] E), P = π '' Icc 0 1) ↔
      ∃ (n : ℕ) (v : Fin n → E) (c : E), P = (fun x => x + c) '' zonotope Finset.univ v) ∧
    ((∃ (n : ℕ) (π : (Fin n → ℝ) →ᵃ[ℝ] E), P = π '' Icc 0 1) →
      ∃ c, ∀ x, c + x ∈ P ↔ c - x ∈ P) :=
  ⟨exists_image_cube_iff, by
    rintro ⟨n, π, rfl⟩
    exact isCentrallySymmetric_image_cube π⟩

end LecturesOnPolytopes
