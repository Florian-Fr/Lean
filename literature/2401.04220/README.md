# Reconstructing a shellable sphere from its facet-ridge graph

Yirong Yang, *Reconstructing a shellable sphere from its facet-ridge graph*, arXiv (2024).

Source: arXiv:2401.04220 — https://arxiv.org/abs/2401.04220

Formalized in this collection; the authors of the paper were not involved.

The facet-ridge graph of a simplicial sphere has the facets as vertices, and two facets are adjacent
if they share a ridge. The paper shows that a shellable simplicial sphere is determined by this
graph, in analogy to the theorem of Blind and Mani on simple polytopes and the proof of Kalai. All
main results are formalized: the results on good acyclic orientations and on frames, Lemmas 4.5 and
5.1 for compatible families of star-like systems, and Theorem 1.2 in every dimension, with the
uniqueness of the isomorphism of face posets. Claim 5.1.2 in the proof of Lemma 5.1 does not hold
for a shellable 3-sphere with nine vertices; the formal proof of Lemma 5.1 does not use it. Theorem
1.2, Propositions 3.1, 3.2, 3.4 and 4.1, Lemmas 4.5, 4.7 and 5.1, a relative form of Lemma 5.2,
Example 5.3 and an example for Claim 5.1.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 3.1 | `TopComb.SphereReconstruction.Shells.good` | proved | A shelling gives a good acyclic orientation of the facet-ridge graph: every star has exactly one sink. |
| Proposition 3.2 | `TopComb.SphereReconstruction.Good.shells` | proved | Conversely, every order of the facets that decreases along the edges of a good acyclic orientation is a shelling. |
| Proposition 3.4 | `TopComb.SphereReconstruction.Shells.minimum` | proved | The least value of the sum of Kalai over all acyclic orientations is the number of faces with the empty face, and it is attained exactly by the good orientations. |
| Proposition 4.1 | `TopComb.SphereReconstruction.Good.principal_frames` | proved | For a good orientation the faces of codimension k correspond bijectively to the stars with k edges that are all directed to the center. |
| Lemma 4.7, systems | `TopComb.SphereReconstruction.IsStarSystem.isFrameSystem` | proved | The vertex sets of the stars of the faces of codimension k are regular of degree k, and each choice of k edges at a vertex lies in exactly one of them. |
| Lemma 4.7, orientations | `TopComb.SphereReconstruction.Good.transfer` | proved | If two shellable complexes have the same facet-ridge graph, an orientation that is good for one of them is good for the other. |
| Lemma 5.2, relative form | `TopComb.SphereReconstruction.IsStarSystem.through_first` | proved | Inside of a common star, two systems of stars that agree on the stars without the first facet agree on all stars. |
| Theorem 1.2, reduction | `TopComb.SphereReconstruction.IsStarSystem.eq_of_restrictions` | proved | Two systems of stars with a common shelling order are equal if at each facet the star of the restriction face is determined by the stars that begin later. |
| Examples 2.5 and 5.3 | `TopComb.SphereReconstruction.lifts_of_dimension_le_two` | proved | For two shellable simplicial spheres, the first of dimension at most two, every isomorphism of the facet-ridge graphs comes from an isomorphism of the face posets. |
| Theorem 1.2 | `TopComb.SphereReconstruction.lifts_of_shellable_spheres` | proved | For two shellable simplicial spheres of any dimensions, every isomorphism of their facet-ridge graphs comes from an isomorphism of the face posets with the empty face that preserves the incidences between faces and facets. |
| Theorem 1.2, uniqueness | `TopComb.SphereReconstruction.unique_lift` | proved | This isomorphism of the face posets is unique. |
| Theorem 1.2, combinatorial form | `TopComb.SphereReconstruction.lifts_of_twoFacets` | proved | The same holds for nonempty shellable complexes in which every ridge lies in exactly two facets. |
| Proof of Theorem 1.2, polygons | `TopComb.SphereReconstruction.IsFacetGraph.common_polygons` | proved | For two complexes with the same facet-ridge graph and a common shelling order, the sets of facets around the faces of codimension two agree. |
| Proof of Theorem 1.2, stars | `TopComb.SphereReconstruction.IsFacetGraph.eq_stars` | proved | Once these sets agree, all stars agree; the two complexes may have different shelling orders. |
| Lemma 4.5 | `TopComb.SphereReconstruction.StarLike.principal_frames` | proved | For a fixed good orientation, every member of a star-like system in a compatible family contains exactly one principal frame. |
| Lemma 5.1 | `TopComb.SphereReconstruction.Compatible.eq_restriction` | proved | In a compatible family of star-like systems, the member that contains the principal frame of a restriction face of the shelling is the star of this face, in every rank from 2 to d − 1. |
| Section 5, all members | `TopComb.SphereReconstruction.Compatible.unique` | proved | Every compatible family of star-like systems consists of the stars of the faces, in every rank from 2 to d − 1. |
| Claim 5.1.2, a shellable 3-sphere | `TopComb.SphereReconstruction.Example.nonempty_homeomorph_sphere` | proved | A complex with nine vertices and 24 tetrahedra in a given shelling order is homeomorphic to the 3-sphere. |
| Claim 5.1.2, the example | `TopComb.SphereReconstruction.Example.not_prunable` | proved | For this shelling, at the eighth facet the union of the later stars has no free vertex and is larger than the star of the restriction face. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SphereReconstruction.Shells.good` | [Lean file](../../lib/TopComb/SphereReconstruction/Systems.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.Good.shells` | [Lean file](../../lib/TopComb/SphereReconstruction/Systems.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.Shells.minimum` | [Lean file](../../lib/TopComb/SphereReconstruction/Counts.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.Good.principal_frames` | [Lean file](../../lib/TopComb/SphereReconstruction/Counts.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.IsStarSystem.isFrameSystem` | [Lean file](../../lib/TopComb/SphereReconstruction/Systems.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.Good.transfer` | [Lean file](../../lib/TopComb/SphereReconstruction/Systems.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.IsStarSystem.through_first` | [Lean file](../../lib/TopComb/SphereReconstruction/FirstFacet.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.IsStarSystem.eq_of_restrictions` | [Lean file](../../lib/TopComb/SphereReconstruction/Restrictions.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.lifts_of_dimension_le_two` | [Lean file](../../lib/TopComb/SphereReconstruction/Main.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.lifts_of_shellable_spheres` | [Lean file](../../lib/TopComb/SphereReconstruction/Reconstruction.lean) | [Audit](../../lib/Audit/ReconstructionCompletion.lean) |
| `TopComb.SphereReconstruction.unique_lift` | [Lean file](../../lib/TopComb/SphereReconstruction/Reconstruction.lean) | [Audit](../../lib/Audit/ReconstructionCompletion.lean) |
| `TopComb.SphereReconstruction.lifts_of_twoFacets` | [Lean file](../../lib/TopComb/SphereReconstruction/Reconstruction.lean) | [Audit](../../lib/Audit/ReconstructionCompletion.lean) |
| `TopComb.SphereReconstruction.IsFacetGraph.common_polygons` | [Lean file](../../lib/TopComb/SphereReconstruction/ShellingCuts.lean) | [Audit](../../lib/Audit/ReconstructionCompletion.lean) |
| `TopComb.SphereReconstruction.IsFacetGraph.eq_stars` | [Lean file](../../lib/TopComb/SphereReconstruction/ShellingCuts.lean) | [Audit](../../lib/Audit/ReconstructionCompletion.lean) |
| `TopComb.SphereReconstruction.StarLike.principal_frames` | [Lean file](../../lib/TopComb/SphereReconstruction/FamilyReconstruction.lean) | [Audit](../../lib/Audit/CompatibleSystems.lean) |
| `TopComb.SphereReconstruction.Compatible.eq_restriction` | [Lean file](../../lib/TopComb/SphereReconstruction/FamilyReconstruction.lean) | [Audit](../../lib/Audit/CompatibleSystems.lean) |
| `TopComb.SphereReconstruction.Compatible.unique` | [Lean file](../../lib/TopComb/SphereReconstruction/FamilyReconstruction.lean) | [Audit](../../lib/Audit/CompatibleSystems.lean) |
| `TopComb.SphereReconstruction.Example.nonempty_homeomorph_sphere` | [Lean file](../../lib/TopComb/SphereReconstruction/Example.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |
| `TopComb.SphereReconstruction.Example.not_prunable` | [Lean file](../../lib/TopComb/SphereReconstruction/Obstruction.lean) | [Audit](../../lib/Audit/SphereReconstruction.lean) |

## Differences from the paper

Theorem 1.2 is new in the paper; it extends the theorem of Blind and Mani for simple polytopes.

The formal statements compare two shellable spheres and show that a given isomorphism of the graphs
lifts to the face posets, with the empty face and with the incidences between faces and facets. The
paper says that the sphere is determined by its graph; the formal statement also gives that the lift
is unique.

Claim 5.1.2 says that the removal of free vertices reduces the union of the later stars to the star
of the restriction face. For a shellable 3-sphere with nine vertices and 24 facets, at the eighth
facet of the shelling the union has no free vertex and is larger than this star. Theorem 1.2 holds
for this sphere. The formal proof of Lemma 5.1 and Theorem 1.2 does not remove facets. It goes
backward along the shelling and compares the cycles of facets around the faces of codimension two by
colorings with two colors that change exactly along the edges where given vertices are dropped.

In Definition 4.6 the formal condition of compatibility asks for inclusion when frames of successive
ranks have the same root. For ranks from 2 to d − 1 this is equivalent to the printed condition,
because each member is regular of its rank.

In dimension two the formal proof of Example 5.3 follows another route: a cycle in the graph gives a
coloring of the vertices with two colors, which identifies the cycle as the star of a vertex.

The combinatorial form of Theorem 1.2 needs a shelling of both complexes and two facets at each
ridge. For spheres the second condition follows from the homeomorphism.


## Not formalized

- Lemma 5.2 and Claims 5.2.1 and 5.2.2 as separate statements for general systems; the formal proof
  covers their conclusions through Compatible.unique.
- Propositions 2.1 and 2.2 and Corollaries 2.3 and 2.4, which are background results on shellable
  complexes, and the numerical Examples 3.3 and 4.3.

## Sources consulted

- arXiv:2401.04220v2 (full text)
