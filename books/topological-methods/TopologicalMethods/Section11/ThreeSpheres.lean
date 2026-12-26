module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.PolyhedralSpheres.LowDimensions

/-!
# Section 11: triangulations of the sphere of dimension three

A. Björner, *Topological methods*, 11.10 (ii), p. 1857.

A finite simplicial complex is a `PreAbstractSimplicialComplex ι` on a finite set `ι`,
`Nerve.Poly K` is its geometric realization, and `link K σ` is the link of the face `σ`. PL spheres are given by
`IsCombinatorialSphere`: stellar subdivisions and their inverses transform the complex into the
boundary of a simplex, up to the names of the vertices. By `theorem_11_4_realization` this holds
if and only if the polyhedron is a PL sphere. In a combinatorial manifold,
`IsCombinatorialManifold`, the links of the vertices are PL balls or PL spheres.

The chapter states that every triangulation of the 3-sphere is PL. The statements here concern the
links of the faces, and the triangulations of spheres of dimension at most two.
-/

public section

open TopComb PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopologicalMethods

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- **11.10** (ii) (p. 1857), triangulations of the 3-sphere, the links: every triangulation `K` of
the 3-sphere is a combinatorial manifold, and the link of a nonempty face `σ` with at most three
vertices is a PL sphere of dimension `3 - |σ|`. In particular the links of the vertices are PL
spheres of dimension two. -/
theorem item_11_10_ii_threeSphere_links
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCombinatorialManifold K 3 ∧
      ∀ σ ∈ K, σ.card ≤ 3 → IsCombinatorialSphere (link K σ) (3 - σ.card) :=
  ⟨isCombinatorialManifold_of_homeomorph_sphere e le_rfl,
    fun _ hσ hc => isCombinatorialSphere_link_of_homeomorph_sphere e le_rfl hσ hc⟩

/-- **11.10** (ii) (p. 1857): every triangulation of the 3-sphere is homotopy-CM. -/
theorem item_11_10_ii_threeSphere_homotopyCM
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsHomotopyCohenMacaulay K :=
  isHomotopyCohenMacaulay_of_homeomorph_sphere_of_le_three e le_rfl

/-- **11.10** (ii) (p. 1857), dimension at most two: every triangulation of the sphere of dimension
`d ≤ 2` is a PL sphere. -/
theorem item_11_10_ii_PL_of_le_two {d : ℕ} (hd : d ≤ 2)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsCombinatorialSphere K d :=
  isCombinatorialSphere_of_homeomorph_sphere_of_le_two e hd

end TopologicalMethods
