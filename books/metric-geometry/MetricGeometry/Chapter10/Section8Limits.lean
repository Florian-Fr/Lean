module

public import TopComb.AlexandrovLimits.DimensionLimits

/-!
# Chapter 10, Section 8: the dimension of limits

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 390: 10.8.25.

Alexandrov spaces of curvature at least `k` are the spaces with `IsAlexandrov k X`. Convergence in
the sense of Gromov and Hausdorff means that `Metric.correspondenceEGHDist (X i) Y` tends to `0`,
and convergence of pointed spaces is `TendstoPointed p l q`.
-/

@[expose] public section

open Set Filter Metric TopComb.AlexandrovSpaces TopComb.PointedConvergence TopComb.AlexandrovLimits
open scoped Topology ENNReal

namespace MetricGeometry

universe u

variable {k : ℝ} {n : ℕ} {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {Y : Type*} [MetricSpace Y]
  [CompleteSpace Y]

/-- **Corollary 10.8.25** (p. 390): a complete Gromov–Hausdorff limit of compact Alexandrov spaces
of curvature at least `k` and dimension at most `n` is a compact Alexandrov space of curvature at
least `k` and dimension at most `n`. -/
theorem corollary_10_8_25 [∀ i, CompactSpace (X i)] [hX : ∀ i, IsAlexandrov k (X i)]
    (hn : ∀ i, dimH (univ : Set (X i)) ≤ n)
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) atTop (𝓝 0)) :
    CompactSpace Y ∧ IsAlexandrov k Y ∧ dimH (univ : Set Y) ≤ n :=
  ⟨compactSpace_of_tendsto h (.of_forall fun _ => inferInstance),
    (isAlexandrov_and_dimH_le_of_tendsto (k := fun _ => k) h tendsto_const_nhds
      (.of_forall fun i => ⟨hX i, hn i⟩)).2⟩

/-- **Corollary 10.8.25** (p. 390) for pointed spaces: a complete limit of pointed Alexandrov spaces
of curvature at least `k` and dimension at most `n` is an Alexandrov space of curvature at least `k`
and dimension at most `n`. The spaces need not be compact, and the limit is proper. -/
theorem corollary_10_8_25_pointed [hX : ∀ i, IsAlexandrov k (X i)]
    (hn : ∀ i, dimH (univ : Set (X i)) ≤ n) {p : ∀ i, X i} {q : Y}
    (h : TendstoPointed p atTop q) :
    ProperSpace Y ∧ IsAlexandrov k Y ∧ dimH (univ : Set Y) ≤ n :=
  isAlexandrov_and_dimH_le_of_tendstoPointed (k := fun _ => k) h tendsto_const_nhds
    (.of_forall fun i => ⟨hX i, hn i⟩)

end MetricGeometry
