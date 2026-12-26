module

public import TopComb.GromovHyperbolic.Overview
public import TopComb.NonpositiveCurvatureGroups.Overview

/-!
# Chapter 8, Section 4: spaces of negative curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 287 and p. 295: 8.4.8 and 8.4.28.

A length space of curvature at most `κ` in the large is a CAT(κ) space (`IsCATSpace κ X`), and
`CurvatureLE κ X` is the local condition. For complete simply connected length spaces and `κ ≤ 0`
they are equivalent by Theorem 9.2.9. A space is `δ`-hyperbolic if `HasThinTriangles δ X`
(Definition 8.4.1).
-/

@[expose] public section

open TauCeti TopComb.GromovHyperbolic TopComb.LengthSpaces TopComb.NonpositiveCurvatureGroups

namespace MetricGeometry

/-- **Exercise 8.4.8** (p. 287): a complete simply connected length space of curvature at most `-k`,
`k > 0`, is `δ`-hyperbolic for all `δ ≥ 2 / √k`. -/
theorem exercise_8_4_8 {X : Type*} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
    [IsLengthSpace X] {k : ℝ} (hk : 0 < k) [CurvatureLE (-k) X] {δ : ℝ} (hδ : 2 / √k ≤ δ) :
    HasThinTriangles δ X :=
  have := isCATSpace_of_simplyConnectedSpace (X := X) (neg_neg_iff_pos.2 hk).le
  hasThinTriangles_of_isCATSpace_of_le (neg_neg_iff_pos.2 hk) (by rwa [neg_neg])

/-- **Exercise 8.4.8** (p. 287), a better value: the space is `δ`-hyperbolic for
`δ = (3 / 2) log 2 / √k`. It is enough that the space has curvature at most `-k` in the large. -/
theorem exercise_8_4_8_better {X : Type*} [MetricSpace X] {k : ℝ} (hk : 0 < k)
    [IsCATSpace (-k) X] : HasThinTriangles (3 / 2 * Real.log 2 / √k) X ∧
      3 / 2 * Real.log 2 / √k < 2 / √k := by
  constructor
  · have := hasThinTriangles_of_isCATSpace (X := X) (neg_neg_iff_pos.2 hk)
    rwa [neg_neg] at this
  · have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    have := Real.sqrt_pos.2 hk
    gcongr
    linarith

/-- **Theorem 8.4.28** (p. 295): the fundamental group of a compact length space of curvature at
most `-k`, `k > 0`, is hyperbolic. -/
theorem theorem_8_4_28 {M : Type*} [MetricSpace M] [IsLengthSpace M] [CompactSpace M] {k : ℝ}
    (hk : 0 < k) [CurvatureLE (-k) M] (p : M) : IsHyperbolicGroup (FundamentalGroup M p) :=
  isHyperbolicGroup_fundamentalGroup (neg_neg_iff_pos.2 hk) p

end MetricGeometry
