module

public import TopComb.Globalization.Overview

/-!
# Chapter 10, Section 4: curvature and diameter

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 351, 364, 365: the convention on
one-dimensional spaces, 10.4.1, 10.4.2.

By the convention on p. 351, an Alexandrov space of curvature at least `κ > 0` is a complete length
space of curvature at least `κ` that is not isometric to the line, to the half-line, to a segment
longer than `π / √κ`, or to a circle longer than `2π / √κ`. These four families form the predicate
`TopComb.Globalization.IsExceptional κ X`. The circle of length `ℓ` is `AddCircle ℓ`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.Globalization

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- **Theorem 10.4.1** (p. 364): an Alexandrov space of curvature at least `κ > 0` has diameter at
most `π / √κ`. The hypothesis `hX` is the convention on p. 351. -/
theorem theorem_10_4_1 [CompleteSpace X] [IsLengthSpace X] [CurvatureGE κ X] (hκ : 0 < κ)
    (hX : ¬ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
      (∃ L : ℝ, π / √κ < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
        ∃ ℓ : ℝ, 2 * (π / √κ) < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ))) :
    Metric.diam (univ : Set X) ≤ π / √κ ∧ ∀ x y : X, dist x y ≤ π / √κ := by
  have h := dist_le_of_forall_nhds hκ (exists_quadrupleOn_of_curvatureGE κ) fun h => hX h.2
  exact ⟨Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ => h x y, h⟩

/-- **The convention on p. 351**: for complete length spaces of curvature at least `κ > 0`, to
exclude the line, the half-line, the segments longer than `π / √κ` and the circles longer than
`2π / √κ` is equivalent to requiring that all distances are at most `π / √κ`. -/
theorem exceptional_spaces_iff [CompleteSpace X] [IsLengthSpace X] [CurvatureGE κ X] (hκ : 0 < κ) :
    ¬ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
      (∃ L : ℝ, π / √κ < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
        ∃ ℓ : ℝ, 2 * (π / √κ) < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ)) ↔
      ∀ x y : X, dist x y ≤ π / √κ := by
  refine ⟨fun h => (theorem_10_4_1 hκ h).2, fun h h' => ?_⟩
  obtain ⟨x, y, hxy⟩ := IsExceptional.exists_lt_dist (κ := κ) ⟨hκ, h'⟩
  exact (h x y).not_gt hxy

/-- **The excluded spaces have curvature at least `κ`** (p. 351), so the convention is needed. -/
theorem exceptional_spaces_curvature (h : IsExceptional κ X) :
    CurvatureGE κ X ∧ ∃ x y : X, π / √κ < dist x y :=
  ⟨h.curvatureGE κ, h.exists_lt_dist⟩

/-- **Alexandrov spaces** (p. 351): for complete spaces in which any two points are joined by a
shortest path, the definition by small triangles together with the convention on one-dimensional
spaces is equivalent to the comparison for all triangles together with the bound for the diameter,
the notion `IsAlexandrov κ X`. -/
theorem definition_alexandrov_space_local [CompleteSpace X] [IsGeodesicSpace X] :
    IsAlexandrov κ X ↔ CurvatureGE κ X ∧ ¬ IsExceptional κ X :=
  isAlexandrov_iff_curvatureGE

/-- **Corollary 10.4.2** (p. 365): in an Alexandrov space of curvature at least `κ > 0` every
triangle has perimeter at most `2π / √κ`. The hypothesis `hX` is the convention on p. 351. -/
theorem corollary_10_4_2 [CompleteSpace X] [IsLengthSpace X] [CurvatureGE κ X] (hκ : 0 < κ)
    (hX : ¬ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
      (∃ L : ℝ, π / √κ < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
        ∃ ℓ : ℝ, 2 * (π / √κ) < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ))) (x y z : X) :
    dist x y + dist y z + dist z x ≤ 2 * π / √κ :=
  perimeter_le_of_forall_nhds hκ (exists_quadrupleOn_of_curvatureGE κ) (fun h => hX h.2) x y z

end MetricGeometry
