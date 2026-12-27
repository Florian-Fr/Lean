module

public import LecturesOnPolytopes.Lecture0.Hypersimplices
public import TopComb.Polytopes.BirkhoffFacets

/-!
# Lecture 0: dimension and facets of the Birkhoff polytope

G. M. Ziegler, *Lectures on Polytopes*, Example 0.12, p. 20.

The Birkhoff polytope `P(d)` is the convex hull of the permutation matrices. Its linear description
and its vertices are in `LecturesOnPolytopes.example_0_12`. The number `d²` of the facets is that of
the inequalities `X i j ≥ 0`; it holds for `d ≥ 3`, while `P(2)` is a segment with two facets and
`P(1)` is a point.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

theorem birkhoff_eq_doublyStochastic (d : ℕ) :
    convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ) =
      (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) :=
  (doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := Fin d)).symm

/-- **Example 0.12, the dimension of the Birkhoff polytope** (p. 20) is `(d - 1)²`. -/
theorem example_0_12_dimension (d : ℕ) :
    affineDim (convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ)) =
      (d - 1) ^ 2 := by
  rw [birkhoff_eq_doublyStochastic]
  exact affineDim_doublyStochastic d

/-- **Example 0.12, the facets of the Birkhoff polytope** (p. 20). For `d ≥ 3` there are `d²`
facets, and they are given by the equations `X i j = 0`. -/
theorem example_0_12_facets {d : ℕ} (hd : 3 ≤ d) :
    {H | IsFacet (convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ)) H} =
        range (fun p : Fin d × Fin d =>
          {X ∈ convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ) |
            X p.1 p.2 = 0}) ∧
      {H | IsFacet (convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ)) H}.ncard =
        d ^ 2 := by
  rw [birkhoff_eq_doublyStochastic]
  exact ⟨facets_doublyStochastic hd, ncard_facets_doublyStochastic hd⟩

/-- **Example 0.12, the case `d = 2`** (p. 20). The polytope `P(2)` has two facets. -/
theorem example_0_12_facets_two :
    {H | IsFacet (convexHull ℝ (range fun σ : Equiv.Perm (Fin 2) => σ.permMatrix ℝ)) H}.ncard =
      2 := by
  rw [birkhoff_eq_doublyStochastic]
  exact ncard_facets_doublyStochastic_two

end LecturesOnPolytopes
