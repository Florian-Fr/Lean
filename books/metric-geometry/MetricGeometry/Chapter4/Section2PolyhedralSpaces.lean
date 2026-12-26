module

public import TopComb.CurvatureOfGluings.AngleSums

/-!
# Chapter 4, Section 2: polyhedral spaces of bounded curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 112: Theorem 4.2.14.

A polyhedral space `P` is glued from convex Euclidean polyhedra `D t` along faces; the data are a
`CellAtlas` with `IsPolyhedral 0` and `IsGlued`. Dimension at most two means that all cells lie in
Euclidean spaces of dimension at most two. The spaces are locally finite: every point belongs to
finitely many cells. The **vertices** are the points of `P` that are extreme points (corners) of a
cell. The **link** of `x` is the space of directions `C.Link _ x`, with its length metric.

For nonnegative curvature the space is two-dimensional at every point: every point belongs to a
two-dimensional cell (`IsPureTwoDimensional`).
-/

@[expose] public section

open Real Set TopComb TopComb.LengthSpaces TopComb.MetricCones TopComb.PolyhedralSpaces
  TopComb.CurvatureOfGluings

namespace MetricGeometry

universe u

variable {P T : Type u} {E : T → Type u} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, InnerProductSpace ℝ (E t)] [∀ t, FiniteDimensional ℝ (E t)] {D : ∀ t, Set (E t)}
  {H : ∀ t, Set (E t × E t)} {A : T → Type u} {C : CellAtlas P D A}

/-- **Theorem 4.2.14 (1)** (p. 112): a two-dimensional polyhedral space is nonnegatively curved if
and only if it is a topological manifold, possibly with boundary, and the sum of the angles at each
vertex is at most `2π`, and at most `π` if the vertex belongs to the boundary. No two-dimensional
cell occurs twice (`HasDistinctCells`), so that each angle is counted once. -/
theorem theorem_4_2_14_1 [MetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hpure : IsPureTwoDimensional C)
    (hcell : HasDistinctCells C)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureGE 0 P ↔ IsManifoldWithBoundaryOfDim P 1 ∧ ∀ x, IsVertex C x →
      angleSum C x ≤ 2 * π ∧ (x ∈ manifoldBoundary P 1 → angleSum C x ≤ π) :=
  curvatureGE_zero_iff_angleSum h hC hdim hpure hcell hfin

/-- **Theorem 4.2.14 (1)** (p. 112), the equivalent condition: a two-dimensional polyhedral space is
nonnegatively curved if and only if the link of each vertex is a circle of length at most `2π` or a
segment of length at most `π`. -/
theorem theorem_4_2_14_1_links [MetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hpure : IsPureTwoDimensional C)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureGE 0 P ↔ ∀ x, IsVertex C x →
      (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ)) ∨
        ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) :=
  curvatureGE_zero_iff_circle_or_segment h hC hdim hpure hfin

/-- **Theorem 4.2.14 (2)** (p. 112): a polyhedral space of dimension at most two is nonpositively
curved if and only if the link of no vertex contains a subspace isometric to a circle of length less
than `2π`. -/
theorem theorem_4_2_14_2 [MetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureLE 0 P ↔ ∀ x, IsVertex C x → ∀ ℓ > 0, ℓ < 2 * π →
      ∀ f : AddCircle ℓ → C.Link (fun t => ConeCharts.euclidean (E t)) x, ¬ Isometry f :=
  curvatureLE_zero_iff_isVertex_addCircle h hC hdim hfin

end MetricGeometry
