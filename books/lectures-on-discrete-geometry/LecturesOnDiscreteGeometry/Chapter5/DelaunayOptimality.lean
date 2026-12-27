module

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TopComb.VoronoiDiagrams.DelaunayOptimality
public import TopComb.VoronoiDiagrams.SpanningTrees
public import LecturesOnDiscreteGeometry.Chapter5.VoronoiDiagrams

/-!
# Chapter 5: Optimal angles and spanning trees of Delaunay triangulations

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.7, pp. 120 and 122.

A `Subdivision p` of the convex hull of the points `p_i` is given by its cells, which are sets of
indices. For a triangulation `T` of points in the plane `triangleAngles T` is the set of the angles
of the triangles of `T`, and `circumradii T` is the set of the radii of the circles through the
vertices of the triangles of `T`.
-/

public section

open Set TopComb.Subdivisions TopComb.VoronoiDiagrams

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} [Fintype ι]

/-- **Optimality of the Delaunay triangulation** (p. 120). Let `p` be a finite family of different
points in the plane that do not lie on a line and of which no four lie on a circle, and let `T` be a
triangulation with all points as vertices. The smallest angle of a triangle of `T` is at most the
smallest angle of a triangle of the Delaunay triangulation, and the greatest circumradius of a
triangle of `T` is at least the greatest circumradius of a triangle of the Delaunay triangulation.
-/
theorem page_120_optimality {p : ι → EuclideanSpace ℝ (Fin 2)} (hp : Function.Injective p)
    (hspan : affineSpan ℝ (range p) = ⊤)
    (h4 : ∀ C : Finset ι, C.card = 4 → ¬ EuclideanGeometry.Cospherical (p '' C))
    {T : Subdivision p} (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells) :
    (∃ θ θ', IsLeast (triangleAngles T) θ ∧
      IsLeast (triangleAngles (delaunaySubdivision p)) θ' ∧ θ ≤ θ') ∧
    ∃ ρ ρ', IsGreatest (circumradii T) ρ ∧
      IsGreatest (circumradii (delaunaySubdivision p)) ρ' ∧ ρ' ≤ ρ := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hD := (page_121_local_flips hp hspan h4).1
  exact ⟨exists_isLeast_triangleAngles_le hd hp hspan hD hT hfull,
    exists_isGreatest_circumradii_le hd hp hspan hD hT hfull⟩

/-- **The Delaunay triangulation contains the minimum spanning trees** (p. 122). For a finite
nonempty family of points in `ℝ^d` there is a spanning tree of the smallest total length of the
edges. If the points are different, then for every edge of every such tree the two end points form a
cell of the Delaunay subdivision. -/
theorem page_122_spanning_tree [DecidableEq ι] {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ G : SimpleGraph ι, IsMinSpanningTree p G ↔
      G.IsTree ∧ ∀ H : SimpleGraph ι, H.IsTree → graphLength p G ≤ graphLength p H) ∧
    (Nonempty ι → ∃ G, IsMinSpanningTree p G) ∧
    (Function.Injective p → ∀ G, IsMinSpanningTree p G → ∀ i j, G.Adj i j →
      {i, j} ∈ (delaunaySubdivision p).cells) :=
  ⟨fun _ => ⟨fun h => ⟨h.isTree, fun _ => h.le_of_isTree⟩, fun h => ⟨h.1, fun {_} => h.2 _⟩⟩,
    fun _ => exists_isMinSpanningTree p,
    fun hp _ hG _ _ hij => hG.pair_mem_delaunaySubdivision hp hij⟩

end LecturesOnDiscreteGeometry
