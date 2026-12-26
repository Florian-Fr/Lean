module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.PolyhedralSpheres.VertexLinks

/-!
# Section 11: links of vertices in triangulated spheres and manifolds

A. Björner, *Topological methods*, the remark on links after Theorem 11.4, p. 1855.

A finite simplicial complex is a `PreAbstractSimplicialComplex ι` on a finite set `ι`,
`Nerve.Poly K` is its geometric realization, and `link K {v}` is the link of the vertex `v`. The unit sphere of
`ℝ^d` is the sphere of dimension `d - 1`; it is empty for `d = 0`.
-/

public section

open TopComb ContinuousMap PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopologicalMethods

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **After Theorem 11.4** (p. 1855), manifolds: if `K` is a triangulation of a closed topological
manifold `M` of dimension `d`, then the link of every vertex of `K` is homotopy equivalent to the
sphere of dimension `d - 1`. -/
theorem section_11_vertex_link_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (e : Nerve.Poly K ≃ₜ M) {v : ι} (hv : {v} ∈ K) :
    Nonempty (Nerve.Poly (link K {v}) ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  LocalHomology.nonempty_link_homotopyEquiv_sphere e hv

/-- **After Theorem 11.4** (p. 1855): if `K` is a triangulation of the `d`-sphere, then the link of
every vertex of `K` is homotopy equivalent to the sphere of dimension `d - 1`. -/
theorem section_11_vertex_link_sphere
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {v : ι}
    (hv : {v} ∈ K) :
    Nonempty (Nerve.Poly (link K {v}) ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact LocalHomology.nonempty_link_homotopyEquiv_sphere e hv

end TopologicalMethods
