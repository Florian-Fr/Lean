module

public import TopComb.ConeCurvature.Overview

/-!
# Chapter 4, Section 7: curvature of cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 131–133: 4.7.1–4.7.3.

The Euclidean cone over `X` is `KCone 0 X`, its origin is `KCone.apex`. The distances of `X` may be
infinite; `finiteComponent x` is the set of the points at finite distance from `x`, a metric space.
In a length space it is the component of `x`. Curvature bounds in the large are `IsCATSpace κ X` and
`IsCBBSpace κ X`, curvature bounds are `CurvatureLE κ X` and `CurvatureGE κ X`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.MetricCones.KCone TopComb.MetricGluing TopComb.ConeCurvature TopComb.Globalization
open scoped Topology

namespace MetricGeometry

section LengthSpaces

variable (X : Type*) [EMetricSpace X] [IsLengthSpace X] [Nonempty X]

/-- **Theorem 4.7.1 (1)** (p. 132), nonpositive curvature: the cone without its origin, with its
length metric, is nonpositively curved if and only if `X` has curvature at most `1`. The same holds
for the cone without its origin as a subspace of the cone. -/
theorem theorem_4_7_1_1_le :
    ((∀ p : IntrinsicSpace ({apex}ᶜ : Set (KCone 0 X)), CurvatureLE 0 (finiteComponent p)) ↔
      ∀ x : X, CurvatureLE 1 (finiteComponent x)) ∧
    (CurvatureLE 0 ({apex}ᶜ : Set (KCone 0 X)) ↔ ∀ x : X, CurvatureLE 1 (finiteComponent x)) :=
  ⟨curvatureLE_compl_apex_iff_length le_rfl, curvatureLE_compl_apex_iff le_rfl⟩

/-- **Theorem 4.7.1 (1)** (p. 132), nonnegative curvature. -/
theorem theorem_4_7_1_1_ge :
    ((∀ p : IntrinsicSpace ({apex}ᶜ : Set (KCone 0 X)), CurvatureGE 0 (finiteComponent p)) ↔
      ∀ x : X, CurvatureGE 1 (finiteComponent x)) ∧
    (CurvatureGE 0 ({apex}ᶜ : Set (KCone 0 X)) ↔ ∀ x : X, CurvatureGE 1 (finiteComponent x)) :=
  ⟨curvatureGE_compl_apex_iff_length le_rfl, curvatureGE_compl_apex_iff le_rfl⟩

omit [IsLengthSpace X] [Nonempty X] in
/-- **Theorem 4.7.1 (2)** (p. 132): the cone is nonpositively curved if and only if `X`, that is,
each component of `X`, has curvature at most `1` in the large. -/
theorem theorem_4_7_1_2 :
    CurvatureLE 0 (KCone 0 X) ↔ ∀ x : X, IsCATSpace 1 (finiteComponent x) :=
  curvatureLE_kCone_iff.trans isCATSpace_angleSpace_iff_finiteComponent

omit [Nonempty X] in
/-- **Theorem 4.7.1 (3)** (p. 132): the cone is nonnegatively curved if and only if `X` consists of
exactly two points, or `X` is connected and has curvature at least `1` in the large, and no triangle
in `X` has perimeter greater than `2π`. -/
theorem theorem_4_7_1_3 :
    CurvatureGE 0 (KCone 0 X) ↔ (∃ x y : X, x ≠ y ∧ ∀ z, z = x ∨ z = y) ∨
      (PreconnectedSpace X ∧ (∀ x : X, IsCBBSpace 1 (finiteComponent x)) ∧
        ∀ x y z : X, edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π)) :=
  curvatureGE_kCone_iff.trans ((isCBBSpace_kCone_iff (κ := 0)).symm.trans
    isCBBSpace_kCone_iff_connected)

end LengthSpaces

/-- **Theorem 4.7.1 (3)** (p. 132) for a length space `X` with finite distances: there `X` cannot
consist of two points. -/
theorem theorem_4_7_1_3_finite (X : Type*) [MetricSpace X] [IsLengthSpace X] :
    CurvatureGE 0 (KCone 0 X) ↔
      IsCBBSpace 1 X ∧ ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π := by
  rw [curvatureGE_kCone_iff, ← isCBBSpace_kCone_iff (κ := 0), isCBBSpace_kCone_iff_metricSpace]
  refine or_iff_right ?_
  rintro ⟨x, y, h1, h2⟩
  refine edist_ne_top x y (edist_eq_top_of_pair (fun h => ?_) h2)
  rw [h, dist_self] at h1
  exact pi_pos.not_gt h1

/-- **Remark 4.7.2** (p. 132): the condition on the perimeters is satisfied in all complete length
spaces of curvature at least `1` except for four kinds of one-dimensional spaces: the line, the
half-line, the segments longer than `π` and the circles longer than `2π`. In these spaces it is not
satisfied. -/
theorem remark_4_7_2 (X : Type*) [MetricSpace X] [CompleteSpace X] [IsLengthSpace X]
    [CurvatureGE 1 X] :
    (∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π) ↔
      ¬ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
        (∃ L : ℝ, π < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
          ∃ ℓ : ℝ, 2 * π < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ)) := by
  have h : IsExceptional 1 X ↔ (Nonempty (X ≃ᵢ ℝ) ∨ Nonempty (X ≃ᵢ Ici (0 : ℝ)) ∨
        (∃ L : ℝ, π < L ∧ Nonempty (X ≃ᵢ Icc 0 L)) ∨
          ∃ ℓ : ℝ, 2 * π < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ)) := by
    simp only [IsExceptional, sqrt_one, div_one, zero_lt_one, true_and]
  rw [← h]
  refine ⟨fun h1 h2 => ?_, fun h1 => perimeter_le_two_pi h1⟩
  obtain ⟨x, y, z, h3⟩ := exists_two_pi_lt_perimeter h2
  exact (h1 x y z).not_gt h3

/-- **Remark 4.7.2** (p. 132), the simplified form of the last part of the theorem: the cone over a
complete space `X` with shortest paths is nonnegatively curved if and only if `X` has curvature at
least `1` and is not one of the exceptional spaces. -/
theorem remark_4_7_2_cone (X : Type*) [MetricSpace X] [CompleteSpace X] [IsGeodesicSpace X] :
    CurvatureGE 0 (KCone 0 X) ↔ CurvatureGE 1 X ∧ ¬ IsExceptional 1 X :=
  curvatureGE_kCone_iff_not_isExceptional

/-- **Remark 4.7.3** (p. 132): a curvature bound for the cone implies the bound in the large. The
comparison in one neighbourhood of the origin is sufficient. -/
theorem remark_4_7_3 (X : Type*) [EMetricSpace X] :
    (CurvatureLE 0 (KCone 0 X) → IsCATSpace 0 (KCone 0 X)) ∧
    (CurvatureGE 0 (KCone 0 X) → IsCBBSpace 0 (KCone 0 X)) ∧
    ((∃ U ∈ 𝓝 (apex : KCone 0 X), IsCATOn 0 U) → IsCATSpace 0 (KCone 0 X)) ∧
    ((∃ U ∈ 𝓝 (apex : KCone 0 X), IsCBBOn 0 U) → IsCBBSpace 0 (KCone 0 X)) :=
  ⟨((isCATSpace_kCone_tfae 0 X).out 2 1).1, ((isCBBSpace_kCone_tfae 0 X).out 2 1).1,
    ((isCATSpace_kCone_tfae 0 X).out 3 1).1, ((isCBBSpace_kCone_tfae 0 X).out 3 1).1⟩

end MetricGeometry
