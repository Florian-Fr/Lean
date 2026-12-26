module

public import TopComb.HadamardSpaces.Overview

/-!
# Chapter 9, Section 2: minimum points of convex functions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 333–334: 9.2.20–9.2.25.

A Hadamard space is a complete CAT(0) space. Convex functions are explained in `definition_9_2_12`
and `definition_9_2_17`. Weights of points may be zero, but not all of them.
-/

@[expose] public section

open Set Filter Metric Bornology TauCeti TopComb TopComb.LengthSpaces TopComb.HadamardSpaces

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- **Proposition 9.2.20** (p. 333): a continuous `l`-convex function, `l > 0`, that is bounded
below on a complete nonempty space with strictly intrinsic metric has exactly one minimum point. -/
theorem proposition_9_2_20 [CompleteSpace X] [Nonempty X] [IsGeodesicSpace X] {f : X → ℝ}
    (hf : Continuous f) {l : ℝ} (hl : 0 < l) (h : IsGeodConvexFun (2 * l) f)
    (hb : BddBelow (range f)) : ∃! x, ∀ y, f x ≤ f y := by
  simpa only [isMinOn_iff, mem_univ, true_implies] using
    h.existsUnique_isMinOn (by positivity) hf.lowerSemicontinuous hb

section Barycenter

variable {ι : Type*} [Fintype ι]

/-- **Definition 9.2.21** (p. 334), with the remark after it: in a Hadamard space finitely many
points `p i` with masses `m i` have exactly one barycenter, that is, one minimum point of
`x ↦ ∑ i, m i * d(x, p i)²`. -/
theorem definition_9_2_21 [CompleteSpace X] [IsCATZeroSpace X] {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hpos : 0 < ∑ i, m i) (p : ι → X) :
    ∃! b, ∀ z, ∑ i, m i * dist b (p i) ^ 2 ≤ ∑ i, m i * dist z (p i) ^ 2 :=
  existsUnique_isWeightedBarycenter hm hpos p

/-- **Exercise 9.2.22** (p. 334), part 1: in a Hadamard space the barycenter is a continuous
function of the masses and the points. -/
theorem exercise_9_2_22_continuous [CompleteSpace X] [Nonempty X] [IsCATZeroSpace X] :
    ContinuousOn (fun z : (ι → ℝ) × (ι → X) => weightedBarycenter z.1 z.2)
      {z | (∀ i, 0 ≤ z.1 i) ∧ 0 < ∑ i, z.1 i} := continuousOn_weightedBarycenter

/-- **Exercise 9.2.22** (p. 334), part 2: for fixed masses `m i` the distance of the barycenters of
the points `p i` and `q i` is at most the weighted mean of the distances `d(p i, q i)`. In
particular the barycenter is a Lipschitz function of the points with constant `1`. -/
theorem exercise_9_2_22_lipschitz [CompleteSpace X] [Nonempty X] [IsCATZeroSpace X] {m : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hpos : 0 < ∑ i, m i) :
    (∀ p q : ι → X, dist (weightedBarycenter m p) (weightedBarycenter m q) ≤
      (∑ i, m i * dist (p i) (q i)) / ∑ i, m i) ∧
      LipschitzWith 1 fun p : ι → X => weightedBarycenter m p := by
  refine ⟨fun p q => ?_, lipschitzWith_weightedBarycenter hm hpos⟩
  rw [le_div_iff₀' hpos]
  exact (isWeightedBarycenter_weightedBarycenter hm hpos p).dist_le_of_points
    (isWeightedBarycenter_weightedBarycenter hm hpos q) hm

end Barycenter

section Circumcenter

/-- **Definition 9.2.23** (p. 334): the point `c` is a circumcenter of the bounded nonempty set `Y`
if and only if a closed ball about `c` contains `Y` and has the smallest radius of all closed balls
that contain `Y`. This radius is the circumradius. -/
theorem definition_9_2_23 {Y : Set X} (hY : IsBounded Y) (hne : Y.Nonempty) {c : X} :
    IsCircumcenter Y c ↔
      Y ⊆ closedBall c (circumradius Y) ∧ ∀ x r, Y ⊆ closedBall x r → circumradius Y ≤ r := by
  have hmin (x : X) (r : ℝ) (h : Y ⊆ closedBall x r) : circumradius Y ≤ r :=
    (circumradius_le_radiusAt Y x).trans
      (radiusAt_le (dist_nonneg.trans (h hne.some_mem)) fun _ hy => h hy)
  refine ⟨fun h => ⟨fun y hy => ?_, hmin⟩, fun h => le_antisymm ?_ (circumradius_le_radiusAt Y c)⟩
  · rw [mem_closedBall, ← show radiusAt Y c = circumradius Y from h]
    exact dist_le_radiusAt hY hy c
  · exact radiusAt_le (circumradius_nonneg Y) fun y hy => h.1 hy

/-- **Proposition 9.2.24** (p. 334): in a Hadamard space every bounded nonempty set has exactly one
circumcenter. -/
theorem proposition_9_2_24 [CompleteSpace X] [IsCATZeroSpace X] {Y : Set X} (hY : IsBounded Y)
    (hne : Y.Nonempty) : ∃! c, IsCircumcenter Y c := existsUnique_isCircumcenter hY hne

/-- **Exercise 9.2.25** (p. 334): the circumcenter in a Hadamard space is a continuous function on
the bounded nonempty sets with the Hausdorff distance. -/
theorem exercise_9_2_25 [IsCATZeroSpace X] {A : Set X} (hA : IsBounded A) (hne : A.Nonempty) {a : X}
    (ha : IsCircumcenter A a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (B : Set X) (b : X), IsBounded B → B.Nonempty → IsCircumcenter B b →
      hausdorffDist B A < δ → dist b a < ε := by
  have h0 := circumradius_nonneg A
  refine ⟨min 1 (ε ^ 2 / (2 * circumradius A + 2)), by positivity, fun B b hB hBne hb hd => ?_⟩
  have h1 := dist_sq_le_of_isCircumcenter hB hBne hA hne hb ha
  have h2 := circumradius_le_circumradius_add_hausdorffDist hB hBne hA hne
  have h3 := hd.trans_le (min_le_left _ _)
  have h4 := (lt_div_iff₀ (by positivity)).1 (hd.trans_le (min_le_right _ _))
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt (lt_of_le_of_lt ?_ h4))
  exact mul_le_mul_of_nonneg_left (by linarith) hausdorffDist_nonneg

/-- **Exercise 9.2.25** (p. 334), with an estimate: `d(a, b)² ≤ δ (r(A) + r(B) + δ)` for the
circumcenters `a` and `b` of sets `A` and `B` with Hausdorff distance `δ` and circumradii `r(A)` and
`r(B)`. -/
theorem exercise_9_2_25_estimate [IsCATZeroSpace X] {A B : Set X} {a b : X} (hA : IsBounded A)
    (hA' : A.Nonempty) (hB : IsBounded B) (hB' : B.Nonempty) (ha : IsCircumcenter A a)
    (hb : IsCircumcenter B b) :
    dist a b ^ 2 ≤ hausdorffDist A B * (circumradius A + circumradius B + hausdorffDist A B) :=
  dist_sq_le_of_isCircumcenter hA hA' hB hB' ha hb

end Circumcenter

end MetricGeometry
