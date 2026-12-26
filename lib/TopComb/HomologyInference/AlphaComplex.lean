module

public import TopComb.Examples.BallComplexes
public import TopComb.HomologyInference.UnionBalls
public import TopComb.Persistence.GeometricComplexes
public import TopComb.Subdivisions.Delaunay
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Alpha complexes and Delaunay complexes

Let `c i` be finitely many points of a Euclidean space `E`. The alpha complex at the scale `r` is
the nerve of the intersections of the closed balls of radius `r` with the Voronoi regions of the
points. The module `TopComb.Examples.BallComplexes` has alpha complexes `TopComb.alphaComplex` for
balls with different radii, with the squared radius as parameter. This module treats equal radii,
with the radius as the parameter, and the relation to the Delaunay subdivision.

* `alphaFiltration c r`: the alpha complex at the scale `r`; `mem_alphaFiltration` describes its
  simplices, and `mem_alphaFiltration_iff_sphere` characterizes them by empty spheres of radius at
  most `r`. It increases with `r` (`monotone_alphaFiltration`) and is contained in the Čech complex
  (`alphaFiltration_le_nerve`).
* `nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration`: **the alpha complex is homotopy
  equivalent to the union of the balls** of radius `r ≥ 0`; for a sample of a set `X` of positive
  reach it is homotopy equivalent to `X` (`nonempty_homotopyEquiv_alphaFiltration_sample`).
* `mem_delaunayComplex_iff_subset_cell`: the simplices of the Delaunay complex are the nonempty sets
  of points that are contained in a cell of the Delaunay subdivision. So the alpha complexes lie in
  the Delaunay complex (`alphaFiltration_le_delaunayComplex`).
* `card_le_of_mem_delaunayComplex`: **general position.** If no sphere contains `d + 2` of the
  points, then the simplices of the Delaunay complex and of the alpha complexes have at most `d + 1`
  vertices, so these complexes have dimension at most `d`.
* `convexHull_inter_convexHull`: if the points of every cell of the Delaunay subdivision are
  affinely independent, then the simplices with vertices `c i`, for the faces of the Delaunay
  complex, form a geometric simplicial complex in `E`.

## References

* H. Edelsbrunner, J. Harer, *Computational Topology. An introduction* (2010).
* H. Edelsbrunner, *The union of balls and its dual shape*, Discrete Comput. Geom. 13 (1995).
-/

@[expose] public section

noncomputable section

open Set Metric TopComb.Nerve TopComb.Persistence TopComb.Subdivisions
open scoped ContinuousMap

namespace TopComb.HomologyInference

/-! ### Alpha complexes for equal radii -/

section Metric

variable {ι M : Type*} [PseudoMetricSpace M] (c : ι → M)

/-- **The alpha complex** of the points `c i` at the scale `r`: the nerve of the intersections of
the closed balls of radius `r` with the Voronoi regions. It is empty for `r < 0`. -/
def alphaFiltration (r : ℝ) : PreAbstractSimplicialComplex ι :=
  PreAbstractSimplicialComplex.nerve univ fun i => closedBall (c i) r ∩ voronoiRegion c i

variable {c}

theorem mem_alphaFiltration {r : ℝ} {σ : Finset ι} : σ ∈ alphaFiltration c r ↔
    σ.Nonempty ∧ ∃ x, ∀ i ∈ σ, dist x (c i) ≤ r ∧ ∀ j, dist x (c i) ≤ dist x (c j) := by
  rw [alphaFiltration, PreAbstractSimplicialComplex.mem_nerve_iff, and_iff_right (subset_univ _)]
  exact and_congr_right fun _ => exists_congr fun x => mem_iInter₂

/-- **Empty spheres.** The simplices of the alpha complex at the scale `r` are the nonempty sets of
points on a sphere of radius `ρ ≤ r` that has no point of the family inside. -/
theorem mem_alphaFiltration_iff_sphere {r : ℝ} {σ : Finset ι} : σ ∈ alphaFiltration c r ↔
    σ.Nonempty ∧ ∃ x, ∃ ρ ≤ r, (∀ j, ρ ≤ dist x (c j)) ∧ ∀ i ∈ σ, dist x (c i) = ρ := by
  rw [mem_alphaFiltration]
  refine and_congr_right fun ⟨i₀, hi₀⟩ => exists_congr fun x => ⟨fun h => ?_, ?_⟩
  · exact ⟨dist x (c i₀), (h i₀ hi₀).1, (h i₀ hi₀).2,
      fun i hi => ((h i hi).2 i₀).antisymm ((h i₀ hi₀).2 i)⟩
  · rintro ⟨ρ, hρ, hj, hσ⟩ i hi
    exact ⟨(hσ i hi).trans_le hρ, fun j => (hσ i hi).trans_le (hj j)⟩

variable (c)

/-- For `r ≥ 0`, the alpha complex at the scale `r` is the alpha complex of the balls of radius `0`
for the parameter `r ^ 2`. -/
theorem alphaFiltration_eq_alphaComplex {r : ℝ} (hr : 0 ≤ r) :
    alphaFiltration c r = alphaComplex c (fun _ => 0) (r ^ 2) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_alphaFiltration, mem_alphaComplex]
  refine and_congr_right fun _ => exists_congr fun x => forall₂_congr fun i _ => ?_
  rw [powerCell_const, zero_add, pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero]
  rfl

/-- The alpha complexes form a filtration. -/
theorem monotone_alphaFiltration : Monotone (alphaFiltration c) := fun _ _ h _ hσ => by
  obtain ⟨hne, x, hx⟩ := mem_alphaFiltration.1 hσ
  exact mem_alphaFiltration.2 ⟨hne, x, fun i hi => ⟨(hx i hi).1.trans h, (hx i hi).2⟩⟩

/-- The alpha complex is contained in the Čech complex, the nerve of the balls. -/
theorem alphaFiltration_le_nerve (r : ℝ) : alphaFiltration c r ≤
    PreAbstractSimplicialComplex.nerve univ fun i => closedBall (c i) r :=
  PreAbstractSimplicialComplex.nerve_mono_cover fun _ _ => inter_subset_left

/-- The alpha complex is contained in the Delaunay complex, the nerve of the Voronoi regions. -/
theorem alphaFiltration_le_delaunayComplex (r : ℝ) : alphaFiltration c r ≤ delaunayComplex c :=
  PreAbstractSimplicialComplex.nerve_mono_cover fun _ _ => inter_subset_right

/-- The intersections of the balls with the Voronoi regions cover the union of the balls. -/
theorem iUnion_closedBall_inter_voronoiRegion [Finite ι] (r : ℝ) :
    ⋃ i, closedBall (c i) r ∩ voronoiRegion c i = ⋃ i, closedBall (c i) r := by
  refine subset_antisymm (iUnion_mono fun _ => inter_subset_left) (iUnion_subset fun i x hx => ?_)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => dist x (c j)
  exact mem_iUnion.2 ⟨j, (hj i).trans hx, hj⟩

theorem isClosed_voronoiRegion (i : ι) : IsClosed (voronoiRegion c i) := by
  rw [← powerCell_const 0]
  exact isClosed_powerCell i

end Metric

section Euclidean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ι → E}

theorem convex_voronoiRegion (i : ι) : Convex ℝ (voronoiRegion c i) := by
  rw [← powerCell_const 0]
  exact convex_powerCell i

variable (c) [FiniteDimensional ℝ E]

/-- **The nerve theorem for alpha complexes.** The union of the closed balls of radius `r` about
finitely many points of a Euclidean space is homotopy equivalent to the alpha complex at the scale
`r`. -/
theorem nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration [Finite ι] (r : ℝ) :
    Nonempty (↥(⋃ i, closedBall (c i) r) ≃ₕ Poly (alphaFiltration c r)) := by
  rw [← iUnion_closedBall_inter_voronoiRegion c r]
  exact nonempty_homotopyEquiv_iUnion_of_convex
    (fun i => isClosed_closedBall.inter (isClosed_voronoiRegion c i))
    fun i => (convex_closedBall _ _).inter (convex_voronoiRegion i)

end Euclidean

/-- **The alpha complex of a sample.** Under the conditions of
`deformsOnto_iUnion_closedBall_sample` the alpha complex at the scale `r` of a finite sample `S` of
a set `X` of reach at least `τ` is homotopy equivalent to `X`. -/
theorem nonempty_homotopyEquiv_alphaFiltration_sample {d : ℕ}
    {X S : Set (EuclideanSpace ℝ (Fin d))} {τ ε η r : ℝ} (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hrτ : r < τ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hητ : η ≤ τ) (hfin : S.Finite)
    (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η)
    (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    Nonempty (Poly (alphaFiltration (fun s : S => (s : EuclideanSpace ℝ (Fin d))) r) ≃ₕ X) := by
  have := hfin.to_subtype
  obtain ⟨e⟩ := nonempty_homotopyEquiv_iUnion_closedBall_alphaFiltration
    (fun s : S => (s : EuclideanSpace ℝ (Fin d))) r
  have hD := deformsOnto_iUnion_closedBall_sample h hr hrτ hε hη hητ hX hS hc
  rw [biUnion_eq_iUnion] at hD
  exact hD.nonempty_homotopyEquiv.map e.symm.trans

/-! ### The Delaunay subdivision -/

section Delaunay

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : ι → E}

/-- **The Delaunay complex and the Delaunay subdivision.** A nonempty set of points is a simplex of
the Delaunay complex, the nerve of the Voronoi regions, if and only if it is contained in a cell of
the Delaunay subdivision. -/
theorem mem_delaunayComplex_iff_subset_cell {σ : Finset ι} : σ ∈ delaunayComplex c ↔
    σ.Nonempty ∧ ∃ C ∈ (delaunaySubdivision c).cells, σ ⊆ C := by
  classical
  rw [mem_delaunayComplex]
  refine and_congr_right fun ⟨i₀, hi₀⟩ => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨C, hC, hσ⟩ => ?_⟩
  · have h (i : ι) (hi : i ∈ σ) : dist (c i) x = dist (c i₀) x := by
      rw [dist_comm, dist_comm (c i₀)]
      exact (hx i hi i₀).antisymm (hx i₀ hi₀ i)
    refine ⟨Finset.univ.filter fun i => dist (c i) x = dist (c i₀) x,
      mem_delaunaySubdivision_iff.2 ⟨⟨i₀, by simp⟩, x, dist (c i₀) x, fun i => ?_, fun i => by
      simp⟩, fun i hi => by simpa using h i hi⟩
    rw [dist_comm, dist_comm (c i)]
    exact hx i₀ hi₀ i
  · obtain ⟨-, x, r, hr, hC⟩ := mem_delaunaySubdivision_iff.1 hC
    refine ⟨x, fun i hi j => ?_⟩
    rw [dist_comm, dist_comm x, (hC i).1 (hσ hi)]
    exact hr j

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- **Dimension in general position.** Let `c i` be points of a Euclidean space of
dimension `d`, such that no sphere contains the points of `d + 2` indices. Then the simplices of the
Delaunay complex have at most `d + 1` vertices: its dimension is at most `d`. By
`alphaFiltration_le_delaunayComplex` this holds also for the alpha complexes. -/
theorem card_le_of_mem_delaunayComplex
    (hc : ∀ σ : Finset ι, σ.card = Module.finrank ℝ E + 2 →
      ¬ EuclideanGeometry.Cospherical (c '' (σ : Set ι)))
    {σ : Finset ι} (hσ : σ ∈ delaunayComplex c) : σ.card ≤ Module.finrank ℝ E + 1 := by
  by_contra! hlt
  obtain ⟨ρ, hρσ, hρ⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  obtain ⟨⟨i₀, hi₀⟩, x, hx⟩ := mem_delaunayComplex.1 hσ
  refine hc ρ hρ ⟨x, dist x (c i₀), ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  rw [dist_comm]
  exact (hx i (hρσ hi) i₀).antisymm (hx i₀ hi₀ i)

/-- If the points of every cell of the Delaunay subdivision are affinely independent, then the cells
are the simplices of the Delaunay complex. -/
theorem mem_delaunayComplex_iff_mem_cells (hT : (delaunaySubdivision c).IsTriangulation)
    {σ : Finset ι} : σ ∈ delaunayComplex c ↔ σ ∈ (delaunaySubdivision c).cells := by
  rw [mem_delaunayComplex_iff_subset_cell]
  exact ⟨fun ⟨hne, C, hC, h⟩ => hT.mem_of_subset hC h hne,
    fun h => ⟨(delaunaySubdivision c).nonempty h, σ, h, Finset.Subset.rfl⟩⟩

/-- **The Delaunay triangulation is a geometric simplicial complex.** If the points of every cell of
the Delaunay subdivision are affinely independent, then two simplices of the Delaunay complex meet
in the simplex of their common vertices. This holds in particular for the alpha complexes. -/
theorem convexHull_inter_convexHull [DecidableEq ι]
    (hT : (delaunaySubdivision c).IsTriangulation) {σ τ : Finset ι} (hσ : σ ∈ delaunayComplex c)
    (hτ : τ ∈ delaunayComplex c) :
    convexHull ℝ (c '' (σ : Set ι)) ∩ convexHull ℝ (c '' (τ : Set ι)) =
      convexHull ℝ (c '' ((σ ∩ τ : Finset ι) : Set ι)) := by
  rw [mem_delaunayComplex_iff_mem_cells hT] at hσ hτ
  refine subset_antisymm (fun x hx => ?_) (subset_inter ?_ ?_)
  · obtain ⟨w, hw, hwσ⟩ := mem_convexHull_image_iff.1 hx.1
    obtain ⟨w', hw', hwτ⟩ := mem_convexHull_image_iff.1 hx.2
    obtain rfl := hT.isRep_unique hσ hτ hw hwσ hw' hwτ
    exact mem_convexHull_image_iff.2 ⟨w, hw, fun i hi =>
      Finset.mem_inter.2 ⟨hwσ i hi, hwτ i hi⟩⟩
  · exact convexHull_mono (image_mono (Finset.coe_subset.2 Finset.inter_subset_left))
  · exact convexHull_mono (image_mono (Finset.coe_subset.2 Finset.inter_subset_right))

end Delaunay

end TopComb.HomologyInference
