module

public import TopComb.SimplicialPolytopes.UpperBoundTheorem
public import Mathlib.Data.List.GetD

/-!
# Face numbers of convex polytopes

A polytope is simplicial if its proper faces are simplices. The numbers of faces of a simplicial
polytope of dimension `d` and its `h`-numbers `h_0, …, h_d` determine each other by linear formulas.
For natural numbers `m` and `i ≥ 1` let
`m = C(a_i, i) + C(a_{i-1}, i - 1) + ⋯ + C(a_j, j)` with `a_i > a_{i-1} > ⋯ > a_j ≥ j ≥ 1`, and
`m^{<i>} = C(a_i + 1, i + 1) + C(a_{i-1} + 1, i) + ⋯ + C(a_j + 1, j + 1)`
(`TopComb.SimplicialPolytopes.pseudopower`).

**The g-theorem for simplicial polytopes** (`TopComb.SimplicialPolytopes.gTheorem_polytope`):
integers `h_0, …, h_d` are the `h`-numbers of a simplicial polytope of dimension `d ≥ 1` if and only
if `h_{d-i} = h_i`, `h_0 = 1`, and the numbers `g_i = h_i - h_{i-1}` satisfy `g_i ≥ 0` and
`g_{i+1} ≤ g_i^{<i>}` for the indices up to `d / 2`
(`TopComb.SimplicialPolytopes.McMullenConditions`).

**The upper bound theorem** (`TopComb.SimplicialPolytopes.ncard_isKFace_le_cyclic`): among all
convex polytopes of dimension `d` with `n` vertices the cyclic polytope has the largest number of
faces of each dimension.

## Macaulay's theorem

* `TopComb.SimplicialPolytopes.card_succ_le_pseudopower`: the numbers of monomials of degree `i` and
  `i + 1` in a finite order ideal.
* `TopComb.SimplicialPolytopes.isMSequence_iff`: `1, g_1, g_2, …` are the numbers of monomials of an
  order ideal if and only if `g_{i+1} ≤ g_i^{<i>}` for `i ≥ 1`.
* `TopComb.SimplicialPolytopes.exists_isCompressed`: the order ideal can be chosen such that in each
  degree it is an initial segment in the colexicographic order.
* `TopComb.SimplicialPolytopes.finrank_le_pseudopower`: the growth of Hilbert functions.
* `TopComb.SimplicialPolytopes.gTheorem_sphere`: the g-theorem for simplicial spheres in this form.

## The theorem of Billera and Lee

* `TopComb.SimplicialPolytopes.coneSection`: the polytope of a configuration of vectors on one side
  of a hyperplane through the origin, and its boundary complex.
* `TopComb.SimplicialPolytopes.exists_thresholdFunctional`: for a compressed order ideal `M` there
  are a linear functional `L` on polynomials and numbers `t_0 < t_1 < …` such that `L` is positive
  on `∏ (T - t_v)`, `v` in the facet of a monomial `m`, for `m ∈ M`, and negative for `m ∉ M`.
* `TopComb.SimplicialPolytopes.momentConfiguration`: the vectors on the moment curve and one or two
  vectors that are given by `L`.
* `TopComb.SimplicialPolytopes.exists_isSimplicial_hNumber_squeezedBall`,
  `TopComb.SimplicialPolytopes.exists_isSimplicial_of_isMSequence`: the simplicial polytope of an
  M-sequence.

## Polytopes that are not simplicial

* `TopComb.SimplicialPolytopes.exists_triangulation_extremePoints`: triangulations without
  additional vertices, and `TopComb.SimplicialPolytopes.space_frontierComplex`: the triangulation of
  the frontier.
* `TopComb.SimplicialPolytopes.exists_isSimplicial_faceCount_ge`: for each polytope there is a
  simplicial polytope of the same dimension with the same number of vertices and at least as many
  faces of each dimension.

## Examples

* `TopComb.SimplicialPolytopes.exists_polytope_six`: the numbers `1, 4, 7, 11, 7, 4, 1` are the
  `h`-numbers of a simplicial polytope of dimension 6. (It has `4 + 6 = 10` vertices.)
* `TopComb.SimplicialPolytopes.not_exists_polytope_six`: the numbers `1, 4, 7, 12, 7, 4, 1` are not:
  here `g_2 = 3 = C(3, 2)` and `g_3 = 5 > C(4, 3)`.
* `TopComb.SimplicialPolytopes.ncard_facets_le_fourteen`: a polytope of dimension 4 with 7 vertices
  has at most 14 facets.
-/

public section

open TopComb.Polytope

namespace TopComb.SimplicialPolytopes

/-- **Example.** There is a simplicial polytope of dimension 6 with the `h`-numbers
`1, 4, 7, 11, 7, 4, 1`. -/
theorem exists_polytope_six : ∃ P : Set (EuclideanSpace ℝ (Fin 6)),
    Convex.IsPolytope P ∧ IsSimplicial P ∧ Module.finrank ℝ (vectorSpan ℝ P) = 6 ∧
    ∀ i ≤ 6, (boundaryComplex P).hNumber 6 i = [1, 4, 7, 11, 7, 4, 1].getD i 0 := by
  refine (gTheorem_polytope (by decide) fun i => [1, 4, 7, 11, 7, 4, 1].getD i 0).mpr
    ⟨by decide, by decide, fun i hi => ?_, fun i hi => ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

/-- **Example.** There is no simplicial polytope of dimension 6 with the `h`-numbers
`1, 4, 7, 12, 7, 4, 1`, although they are symmetric and unimodal. -/
theorem not_exists_polytope_six : ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 6)),
    Convex.IsPolytope P ∧ IsSimplicial P ∧ Module.finrank ℝ (vectorSpan ℝ P) = 6 ∧
    ∀ i ≤ 6, (boundaryComplex P).hNumber 6 i = [1, 4, 7, 12, 7, 4, 1].getD i 0 := fun h =>
  absurd (((gTheorem_polytope (by decide) fun i => [1, 4, 7, 12, 7, 4, 1].getD i 0).mp h).sub_le 1
    (by decide)) (by decide)

/-- **Example.** A convex polytope of dimension 4 with 7 vertices has at most 14 facets. -/
theorem ncard_facets_le_fourteen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = 4) (hn : (P.extremePoints ℝ).ncard = 7) :
    {G | Convex.IsKFace P 3 G}.ncard ≤ 14 := by
  have h := ncard_isKFace_le (d := 3) (j := 3) hP hd le_rfl
  rw [hn] at h
  exact h.trans (by decide)

end TopComb.SimplicialPolytopes
