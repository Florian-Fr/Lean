module

public import TopComb.FiberPolytopes.MonotonePathVertices

/-!
# Lecture 9: monotone path polytopes

G. M. Ziegler, *Lectures on Polytopes*, Definition 9.7, pp. 300–301.

The monotone path polytope of `P` and a linear functional `a` is the fiber polytope of the
projection `a` to the interval `a (P)`. A path is a sequence `v 0, …, v n` of points of `P` with
`min a = a (v 0) < … < a (v n) = max a` (`IsIncreasingPath`). The permutohedron as the monotone path
polytope of the cube (Example 9.8) is in `LecturesOnPolytopes.Lecture9.MonotonePaths`.
-/

public section

open MeasureTheory Module Set Convex TopComb.FiberPolytopes

namespace LecturesOnPolytopes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V}
  {a : V →ₗ[ℝ] ℝ} {n : ℕ} {v : Fin (n + 1) → V}

/-- **Definition 9.7, the monotone path polytope** (p. 300). For a linear functional `a` that is not
constant on `P` it is a polytope of the dimension `dim P - 1`. -/
theorem definition_9_7 (hP : IsPolytope P) (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y) :
    IsPolytope (fiberPolytope volume P a) ∧
      affineDim (fiberPolytope volume P a) = affineDim P - 1 := by
  obtain ⟨s, hs⟩ := exists_family hP
  subst hs
  have hspan := affineSpan_range_eq_top ha
  have h1 := affineDim_fiberPolytope volume hspan
  rw [finrank_self] at h1
  exact ⟨isPolytope_fiberPolytope volume hspan, by omega⟩

omit [FiniteDimensional ℝ V] in
/-- **The section of a path** (p. 300). The map `γ` with
`γ ((1 - t) a (v i) + t a (v (i + 1))) = (1 - t) v i + t v (i + 1)` for `0 ≤ t ≤ 1` is a section of
the projection. -/
theorem page_300_section (hP : IsPolytope P) (h : IsIncreasingPath P a v) :
    IsSection P a (pathSection a v) ∧ ∀ (i : Fin n), ∀ t ∈ Icc (0 : ℝ) 1,
      pathSection a v (AffineMap.lineMap (a (v i.castSucc)) (a (v i.succ)) t) =
        AffineMap.lineMap (v i.castSucc) (v i.succ) t :=
  ⟨h.isSection hP.convex, fun i _ ht => pathSection_eq_lineMap h.strictMono i ht⟩

/-- **The point of a path** (p. 300): the average of the section of the path is
`(a (v n) - a (v 0))⁻¹ ∑ i, (a (v (i + 1)) - a (v i)) (v i + v (i + 1)) / 2`. It belongs to the
monotone path polytope. -/
theorem page_300_formula (hP : IsPolytope P) (h : IsIncreasingPath P a v) :
    ⨍ x in a '' P, pathSection a v x = (a (v (Fin.last n)) - a (v 0))⁻¹ •
        ∑ i : Fin n, (a (v i.succ) - a (v i.castSucc)) • (1 / 2 : ℝ) • (v i.castSucc + v i.succ) ∧
      ⨍ x in a '' P, pathSection a v x ∈ fiberPolytope volume P a := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact ⟨h.setAverage_pathSection hP.convex, _, h.isSection hP.convex, rfl⟩

/-- **Which paths give vertices** (pp. 300–301). Let `v 0, …, v n` be a path of vertices of `P`. Its
point is a vertex of the monotone path polytope if and only if the segments `[v i, v (i + 1)]` are
edges of `P` and the path is coherent: some linear functional has its unique minimum on every fiber
at the point of the path. -/
theorem page_301_vertex_iff (hP : IsPolytope P) (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y)
    (h : IsIncreasingPath P a v) (hv : ∀ i, v i ∈ P.extremePoints ℝ) :
    ⨍ x in a '' P, pathSection a v x ∈ (fiberPolytope volume P a).extremePoints ℝ ↔
      (∀ i : Fin n, IsFace P (segment ℝ (v i.castSucc) (v i.succ))) ∧
        ∃ c : V →ₗ[ℝ] ℝ, ∀ y ∈ P, c y ≤ c (pathSection a v (a y)) → y = pathSection a v (a y) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  rw [h.setAverage_pathSection hP.convex, pathPoint_mem_extremePoints_iff hP ha h hv]
  exact ⟨fun h' => ⟨h'.1.isFace_segment, h'.2⟩, fun h' => ⟨⟨h, hv, h'.1⟩, h'.2⟩⟩

/-- **The vertices of the monotone path polytope** (pp. 300–301) correspond to the coherent monotone
edge paths of `P`: the map that sends a path to its point is a bijection. -/
theorem page_300_vertices (hP : IsPolytope P) (ha : ∃ x ∈ P, ∃ y ∈ P, a x ≠ a y) :
    BijOn (fun φ : Σ n, Fin (n + 1) → V => ⨍ x in a '' P, pathSection a φ.2 x)
      {φ | IsMonotoneEdgePath P a φ.2 ∧ IsCoherentPath P a φ.2}
      ((fiberPolytope volume P a).extremePoints ℝ) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact (bijOn_pathPoint hP ha).congr fun φ hφ =>
    (hφ.1.toIsIncreasingPath.setAverage_pathSection hP.convex).symm

end LecturesOnPolytopes
