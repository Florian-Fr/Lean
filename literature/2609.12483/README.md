# The affine Tverberg theorem revisited

Sergey Avvakumov, Roman Karasev, *The affine Tverberg theorem revisited*, preprint (2026).

Source: arXiv:2609.12483 — https://arxiv.org/abs/2609.12483

Formalized in this collection; the authors of the paper were not involved.

The paper proves the conjecture of Bárány, Kalai and Tverberg: for every affine map from a convex
polytope of dimension N = (d + 1)(r − 1), r ≥ 2, to ℝ^d there are r pairwise disjoint proper faces
whose images have a common point, and the same holds for a simplicial ball of dimension N and a map
that is affine on every face, with faces of the boundary. The proof follows Sarkaria: a test map on
the r-fold deleted join of the polytope has a zero. The two ingredients are the acyclicity of the
deleted join below degree N − 1 and a subset of the incidence space whose fibres over the sphere are
acyclic, obtained from bad-vertex triangulations and shellings. Theorem 1.1 in the polytopal and in
the simplicial-ball case for every r ≥ 2, Remark 1.2, Theorem 2.1 in both cases, and the lemmas and
claims of Sections 3 and 5 to 7 in the form used for them.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, polytopal case | `TopComb.PolytopeTverberg.exists_disjoint_proper_faces` | proved | For d ≥ 1, r ≥ 2, a polytope P of dimension (d + 1)(r − 1) and an affine map φ to a space of dimension d, there are r pairwise disjoint faces of P, all different from P, whose images under φ have a common point. |
| Theorem 1.1, simplicial-ball case | `TopComb.PolytopeTverberg.exists_disjoint_boundary_faces` | proved | For r ≥ 2, a finite geometric simplicial complex P with a homeomorphism h from its space to the unit ball of dimension (d + 1)(r − 1), and a map φ to a space of dimension d that is affine on every face of P, there are r faces of the boundary ∂P with pairwise disjoint convex hulls whose images under φ have a common point. The case d = 0 is included. |
| Remark 1.2 | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere` | proved | The same for a finite geometric simplicial complex whose space is homeomorphic to the sphere of dimension (d + 1)(r − 1) − 1. |
| Theorem 1.1, r = 2, simplicial balls | `TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces` | proved | For a simplicial ball of dimension d + 1 and a map to a space of dimension at most d that is continuous on ∂P, two disjoint faces of ∂P have intersecting images. The paper takes the case r = 2 from Hell, Kalai, Tancer and Tverberg (2023). |
| Theorem 1.1, r = 2, simplicial spheres | `TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere` | proved | The topological Radon theorem for finite geometric triangulations of the sphere of dimension d and continuous maps to a space of dimension at most d. |
| Theorem 2.1, polytopal case | `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin` | proved | An affine map Φ from the join of r ≥ 2 copies of a polytope P with dim P ≥ 2 to a space of dimension dim P, with Φ₁(x) + ⋯ + Φ_r(x) = 0 for x ∈ P, has a zero on the deleted join. The paper has dim P = (d + 1)(r − 1). |
| Theorem 2.1, simplicial-ball case | `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary` | proved | For r ≥ 3, every map that is affine on the faces of the deleted join of ∂P and satisfies the diagonal relation at the vertices of ∂P has a zero on the deleted join. The paper states this for the map (1). |
| Theorem 2.1, simplicial spheres | `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere` | proved | The same for a triangulated sphere. |
| (2.1) | `TopComb.PolytopeTverberg.sum_tensorTestMap` | proved | The test map satisfies Φ₁(x) + ⋯ + Φ_r(x) = 0. |
| Deduction of Theorem 1.1 from Theorem 2.1 | `TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem` | proved | A zero of the test map on the deleted join gives r disjoint faces with a common point of their images. |
| Lemma 3.2, polytopal case | `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin` | proved | The deleted join of P has the Čech cohomology of a point in degrees below N − 1, over a field. |
| Lemma 3.2, simplicial-ball case | `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere` | proved | The same for the deleted join of a triangulated sphere, r ≥ 3. |
| Lemma 3.3 (II), polytopal case | `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace` | proved | The fibres of the subset Y of the incidence space over the sphere have the Čech cohomology of a point in degrees up to N − 2, for every affine Φ. |
| Lemma 3.3 (II), simplicial-ball case | `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace` | proved | The same for the incidence space of one top simplex. |
| Claim 5.1 | `TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower` | proved | The dimension of the lifted image of the join. |
| Claim 5.2 | `TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion` | proved | The fibres of Y as unions of faces. |
| Claim 5.3 | `TopComb.PolytopeTverberg.nonempty_fibre_contactSpace` | proved | The fibres of Y are nonempty. |
| Claim 5.4 | `TopComb.PolytopeTverberg.isClosed_contactSpace` | proved | Y is closed. |
| Claim 5.6 | `TopComb.PolytopeTverberg.contactSpace_subset_incidenceSpace` | proved | Y lies in the incidence space. |
| (5.1) and (5.2) | `TopComb.PolytopeTverberg.fibreMaxSet_eq_preimage` | proved | The set of maximizers of a fibre. |
| Lemma 6.1 | `TopComb.PolytopeTverberg.exists_isBadVertexTriangulation` | proved | Bad-vertex triangulations, for face families. |
| Lemma 6.2 | `TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex` | proved | Local acyclicity, in simplicial homology. |
| Lemma 6.2, Čech cohomology | `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_inter` | proved | Local acyclicity, in Čech cohomology. |
| Lemma 7.1 | `TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup` | proved | Acyclic gluing over a shellable complex, without the assumption that the space is a ball. |
| Section 8, the subdivision | `TopComb.PolytopeTverberg.isShellable_fibreMaxComplex` | proved | The subdivision 𝒮_y is shellable, by the theorem on regular subdivisions in the library, in place of Lemma 7.2. |
| Section 6, removal of bad vertices | `TopComb.IsAcyclicBelow.of_links_of_card_le` | proved | Removing a set of vertices whose faces have at most c elements and acyclic links lowers the acyclicity by at most c; used for Lemma 6.2. |
| Simplicial balls, the boundary | `TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph` | proved | The faces that h maps to the unit sphere form a complex whose space is homeomorphic to the sphere. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolytopeTverberg.exists_disjoint_proper_faces` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/PolytopalTheorem.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_boundary_faces` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialBalls.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialBalls.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialBalls.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialRadon.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/PolytopalTheorem.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialBalls.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialBalls.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.sum_tensorTestMap` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/TestMaps.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/TestMaps.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/LocalAcyclicity.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialSpheres.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/PolytopalTheorem.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/SimplicialFibres.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/ContactSpaces.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/ContactSpaces.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.nonempty_fibre_contactSpace` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/ContactSpaces.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.isClosed_contactSpace` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/ContactSpaces.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.contactSpace_subset_incidenceSpace` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/ContactSpaces.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.fibreMaxSet_eq_preimage` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/LiftedPolytopes.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.exists_isBadVertexTriangulation` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/BadVertexTriangulations.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/LocalAcyclicity.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_inter` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/LocalAcyclicity.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |
| `TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup` | [Lean file](../../lib/TopComb/HomologicalConnectivity/ShellableGluing.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.PolytopeTverberg.isShellable_fibreMaxComplex` | [Lean file](../../lib/TopComb/PolytopeTverberg/Affine/FibreMaxSubdivisions.lean) | [Audit](../../lib/Audit/AffineTverberg.lean) |
| `TopComb.IsAcyclicBelow.of_links_of_card_le` | [Lean file](../../lib/TopComb/HomologicalConnectivity/Basic.lean) | [Audit](../../lib/Audit/HomologicalConnectivity.lean) |
| `TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph` | [Lean file](../../lib/TopComb/LocalHomology/BallBoundary.lean) | [Audit](../../lib/Audit/AffineTverbergTriangulation.lean) |

## Differences from the paper

The case r = 2 of Theorem 1.1 for simplicial balls, which the paper takes from Hell, Kalai, Tancer
and Tverberg (2023), is proved here, for continuous maps on ∂P, by a topological Radon theorem for
triangulated spheres: the positive parts of the differences of the barycentric coordinates at
antipodal points and the Borsuk–Ulam theorem give two disjoint faces. Remark 1.2 is proved directly
for triangulated spheres, not through the cone.

Stronger forms: Theorem 2.1 in the polytopal case for every polytope with dim P ≥ 2 and a target of
dimension dim P; Theorem 2.1 in the simplicial-ball case for every map that is affine on the faces
of the deleted join of ∂P and satisfies the diagonal relation at the vertices; Theorem 1.1 in the
simplicial-ball case and Remark 1.2 also for d = 0, with P in any real normed space.

A simplicial ball is a finite geometric simplicial complex with a homeomorphism h from its space to
the unit ball; ∂P consists of the faces that h maps to the unit sphere, and local homology shows
that it triangulates the sphere. P need not be a combinatorial ball. The maps φ and Φ of the
polytopal case are affine maps of the whole space.

Čech cohomology with field coefficients and the theorem of Vietoris and Begle in the library replace
Lemma 3.1, so no set has to be semialgebraic and Claim 5.5 is not needed. Lemma 6.1 is stated for
face families. Lemma 6.2 is proved with an algebraic lemma on the removal of bad vertices in place
of general position. Lemma 3.2 in the simplicial-ball case uses a statement on faces with free
facets in homology spheres in place of Alexander duality. The simplicial-ball case of Theorem 2.1
uses the incidence space of one top simplex as Y.

The authors have a Lean formalization of their proof, which assumes r ≥ 3 in the simplicial-ball
case; it has no licence and was not used.


## Not formalized

- The first part of Lemma 3.3, that Y is semialgebraic; the proof uses only that Y is closed. The
  surjectivity of the projection in the simplicial-ball case is not a separate statement.
- Remark 1.3 on the theorem of Grünbaum on refinements of a simplex.

## Sources consulted

- arXiv:2609.12483v1 (full text)
