module

public import TopComb.SplittingTheorem.Overview

/-!
# Chapter 10, Section 5: the splitting theorem

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 10.5, pp. 366–369.

An Alexandrov space of nonnegative curvature is a complete geodesic space `X` with
`TauCeti.IsCBBZeroSpace X`: the comparison with Euclidean triangles holds for all triangles. For the
definition by small triangles this is the globalization theorem, Theorem 10.3.1. Local compactness
is not needed for the results of this section. A line is an isometric embedding `γ : ℝ → X`, and
`Set.range γ` is the set of its points. Shortest paths parametrized proportionally to arc length on
`[0, 1]` are `TauCeti.IsGeodesicSegment`.
-/

@[expose] public section

open Set Module TauCeti TopComb.LengthSpaces TopComb.SplittingTheorem

universe u

namespace MetricGeometry

variable {X : Type u} [MetricSpace X]

/-- **Theorem 10.5.1** (p. 366), the splitting theorem: an Alexandrov space `X` of nonnegative
curvature that contains a line is isometric to a product `ℝ × Y`, where `Y` is an Alexandrov space
of nonnegative curvature. The line corresponds to a line `ℝ × {y}`. -/
theorem theorem_10_5_1 [CompleteSpace X] [IsCBBZeroSpace X] {γ : ℝ → X} (hγ : Isometry γ) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCBBZeroSpace Y)
      (e : X ≃ᵢ WithLp 2 (ℝ × Y)) (y : Y), ∀ t, e (γ t) = WithLp.toLp 2 (t, y) :=
  exists_isometryEquiv_prod hγ

/-- **Definition 10.5.3** (p. 366): the lines `γ` and `γ₁` are parallel (`ParallelLines`) if and
only if there are two parallel lines `L` and `L₁` in the Euclidean plane and an isometry from the
union of the two lines, with the metric of `X`, to `L ∪ L₁`, with the metric of the plane, that
takes `γ` to `L` and `γ₁` to `L₁`. -/
theorem definition_10_5_3 {γ γ₁ : ℝ → X} : ParallelLines γ γ₁ ↔ Isometry γ ∧ Isometry γ₁ ∧
    ∃ (L L₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (f : X → EuclideanSpace ℝ (Fin 2)),
      finrank ℝ L.direction = 1 ∧ L.Parallel L₁ ∧
      (∀ x ∈ range γ ∪ range γ₁, ∀ y ∈ range γ ∪ range γ₁, dist (f x) (f y) = dist x y) ∧
      f '' range γ = L ∧ f '' range γ₁ = L₁ :=
  parallelLines_iff_plane

variable [IsCBBZeroSpace X]

/-- **Lemma 10.5.4** (p. 367): let `x` and `y` be different points of a line `γ`, and `p` a point.
The angle at `x` of a triangle with the vertices `p`, `x`, `y`, that is, the angle between shortest
paths `α` from `x` to `p` and `β` from `x` to `y`, exists and equals the angle of the comparison
triangle in the Euclidean plane. The statement for the angle at `y` is the same with `x` and `y`
exchanged. -/
theorem lemma_10_5_4 {γ : ℝ → X} (hγ : Isometry γ) {p x y : X} (hx : x ∈ range γ) (hy : y ∈ range γ)
    (hxp : x ≠ p) (hxy : x ≠ y) {α β : ℝ → X} (hα : IsShortestOn α (Icc 0 (dist x p)))
    (hβ : IsShortestOn β (Icc 0 (dist x y))) (hα0 : α 0 = x) (hα1 : α (dist x p) = p)
    (hβ0 : β 0 = x) (hβ1 : β (dist x y) = y) :
    HasAngle α β (compAngle 0 (dist x p) (dist x y) (dist p y)) :=
  hasAngle_of_line hγ hx hy hxp hxy hα hβ hα0 hα1 hβ0 hβ1

/-- **Corollary 10.5.5** (p. 367), part 1: let `x` and `y` be points of a line `γ`, let `P`, `Q`,
`R` be points of the Euclidean plane with the same distances as `p`, `x`, `y`, and let `σ` and `τ`
be shortest paths from `x` to `p` and to `y`. Then the points `σ u` and `τ v` have the same distance
as the corresponding points of the segments from `Q` to `P` and to `R`. -/
theorem corollary_10_5_5_1 {γ : ℝ → X} (hγ : Isometry γ) {p x y : X} (hx : x ∈ range γ)
    (hy : y ∈ range γ) {σ τ : ℝ → X} (hσ : IsGeodesicSegment σ x p) (hτ : IsGeodesicSegment τ x y)
    {P Q R : EuclideanSpace ℝ (Fin 2)} (h1 : dist Q P = dist x p) (h2 : dist Q R = dist x y)
    (h3 : dist P R = dist p y) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (σ u) (τ v) = dist (AffineMap.lineMap Q P u) (AffineMap.lineMap Q R v) :=
  dist_eq_lineMap hγ hx hy hσ hτ h1 h2 h3 hu hv

/-- **Corollary 10.5.5** (p. 367), part 2: for a line `γ` and a point `p` there is exactly one point
of `γ` that is nearest to `p`. -/
theorem corollary_10_5_5_2 {γ : ℝ → X} (hγ : Isometry γ) (p : X) :
    ∃! q, q ∈ range γ ∧ ∀ x ∈ range γ, dist p q ≤ dist p x := by
  refine ⟨γ (footParam γ p), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact dist_footParam_le hγ p t
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    rw [eq_footParam_of_forall_le hγ fun t => hs _ ⟨t, rfl⟩]

/-- **Lemma 10.5.6** (p. 367), part 1: through every point `p` there is at most one line parallel to
`γ`. Lines with the same points are regarded as equal. -/
theorem lemma_10_5_6_1 {γ γ₁ γ₂ : ℝ → X} {p : X} (h₁ : ParallelLines γ γ₁) (h₂ : ParallelLines γ γ₂)
    (hp₁ : p ∈ range γ₁) (hp₂ : p ∈ range γ₂) : range γ₁ = range γ₂ := by
  obtain ⟨s, rfl⟩ := hp₁
  obtain ⟨t, ht⟩ := hp₂
  exact h₁.range_eq h₂ ht.symm

/-- **Lemma 10.5.6** (p. 367), part 2: the relation of being parallel is transitive. -/
theorem lemma_10_5_6_2 {γ₁ γ₂ γ₃ : ℝ → X} (h : ParallelLines γ₁ γ₂) (h' : ParallelLines γ₂ γ₃) :
    ParallelLines γ₁ γ₃ := h.trans h'

end MetricGeometry
