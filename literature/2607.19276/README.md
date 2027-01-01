# A Chain-Level Borsuk–Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture

Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk–Ulam Obstruction Proof of Norine's Antipodal-Coloring
Conjecture*, preprint (2026).

Source: arXiv:2607.19276 — https://arxiv.org/abs/2607.19276

Formalized in this collection; the authors of the paper were not involved.

Norine's conjecture says that every red–blue colouring of the edges of the n-dimensional cube in
which antipodal edges have opposite colours has a monochromatic path from some vertex to its
antipode. The paper proves it for n ≥ 2. A counterexample would give a rook labelling of a cube, and
from it an antipodally equivariant, augmentation-preserving chain map from the cellular chains of
the boundary of a cube to chains on a sphere of one dimension less; a chain-level Borsuk–Ulam lemma
over 𝔽₂ rules out such a map. Theorem 1.1 for every n, Lemma 2.2, Theorem 2.3, Lemma 3.1 with the
remark after it, Lemmas 5.1 to 5.4 and 5.6, Corollary 5.5 and Proposition 5.7, with the chain
complex of Section 4 replaced by the cellular chains of an arrangement of root hyperplanes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.CubeColorings.exists_monochromatic_path_antipode` | proved | For every n and every antipodal red–blue edge colouring of Q_n there is a vertex x and a monochromatic path from x to its antipode. The paper has n ≥ 2. |
| Theorem 1.1, n = 1 | `TopComb.CubeColorings.not_isAntipodal_of_unique` | proved | Q_1 has no antipodal colouring: its only edge is its own antipode. |
| Lemma 2.2 | `TopComb.CubeColorings.exists_isRookLabeling` | proved | An antipodal colouring of Q_n without monochromatic antipodal path, with r red components, gives a rook labelling of Q_K for every K ≥ max{n, r}. |
| Lemma 2.2, the labels | `TopComb.CubeColorings.isRookLabeling_connectedComponent` | proved | The rook labelling with the components as entries. |
| Theorem 2.3 | `TopComb.CubeColorings.not_isRookLabeling` | proved | There is no rook labelling Q_K → Ω_K, for every K (trivially for K ≤ 1). |
| Theorem 2.3, larger cubes | `TopComb.CubeColorings.not_isRookLabeling_of_card_le` | proved | There is no rook labelling of a cube of dimension at least K with labels in Ω_K. |
| Lemma 3.1 | `TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom` | proved | The chain-level Borsuk–Ulam lemma: no equivariant augmentation-preserving chain map from an augmented complex with involution that is exact up to degree d to one with D_i = 0 for i > d and ker(1 + U) = im(1 + U) in degrees up to d. |
| Remark after Lemma 3.1 | `TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff` | proved | The condition ker(1 + U) = im(1 + U) for involutions permuting a basis. |
| Proposition 4.5, for the arrangement | `TopComb.CubeColorings.cellBoundary_cellBoundary` | proved | ∂∂ = 0 for the cellular chains of the arrangement. |
| Proposition 4.6, for the arrangement | `TopComb.CubeColorings.sum_cellBoundary` | proved | The augmentation of a boundary vanishes, for the chains of the arrangement. |
| Lemma 4.7, for the arrangement | `TopComb.CubeColorings.ker_one_add_inv_rootComplex` | proved | ker(1 + U) = im(1 + U) for the antipodal involution on the chains of the root arrangement. |
| Section 4, top degree | `TopComb.CubeColorings.subsingleton_rootComplex` | proved | The root complex has no chains above degree K − 2. |
| Section 5, the boundary of the cube | `TopComb.CubeColorings.ker_d_cubeBoundaryComplex` | proved | Every cycle of the chains of the boundary of the cube of positive degree below the top degree is a boundary. |
| Section 5, augmentation | `TopComb.CubeColorings.ker_aug_cubeBoundaryComplex` | proved | The kernel of the augmentation of the cube chains is the image of the boundary. |
| Section 5, augmentation onto | `TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex` | proved | The augmentation of the cube chains is onto. |
| Lemma 5.1 | `TopComb.CubeColorings.finrank_span_rootVector_add_two_le` | proved | If zero is in the convex hull of the roots of a rook gallery with m terms, the roots have rank at most m − 2. |
| Lemma 5.2 | `TopComb.CubeColorings.hyperplane_inter_hull` | proved | First part: the hyperplane f = 1 meets the positive cone of vectors on which f is positive in the convex hull of the scaled vectors. |
| Lemma 5.3 | `TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage` | proved | For a degenerate affine simplex map and a point outside the images of the faces of codimension two, the number of facet images of full dimension that contain the point is even. |
| Equation (5) | `TopComb.CubeColorings.facetImage_subset_codimTwoImage` | proved | Facet images of low dimension lie in the union of the images of the faces of codimension two. |
| Lemma 5.4 | `TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero` | proved | For linearly dependent vectors of the spanning set whose convex hull avoids 0, the sum of the radial chains of the families with one vector left out is zero. |
| Lemma 5.4, radial chains of roots | `TopComb.CubeColorings.sum_radial_succAbove_eq_zero` | proved | The same for the radial chains of roots. |
| Corollary 5.5 (6) | `TopComb.CubeColorings.cellBoundary_radialChain` | proved | The boundary of a radial chain. |
| Corollary 5.5 (6), roots | `TopComb.CubeColorings.d_radial` | proved | The boundary of a radial chain of roots. |
| Corollary 5.5 (7) | `TopComb.CubeColorings.radialChain_neg` | proved | Radial chains of the negated vectors. |
| Corollary 5.5 (7), roots | `TopComb.CubeColorings.inv_radial` | proved | The involution on radial chains of roots. |
| Lemma 5.6 (10) | `TopComb.CubeColorings.d_faceChain` | proved | The boundary of the chain of a face of the cube. |
| Proposition 5.7 | `TopComb.CubeColorings.rookChainMap` | proved | The equivariant augmentation-preserving chain map from the chains of the boundary of the cube to the root complex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CubeColorings.exists_monochromatic_path_antipode` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.not_isAntipodal_of_unique` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.exists_isRookLabeling` | [Lean file](../../lib/TopComb/CubeColorings/RookLabelings.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.isRookLabeling_connectedComponent` | [Lean file](../../lib/TopComb/CubeColorings/RookLabelings.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.not_isRookLabeling` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.not_isRookLabeling_of_card_le` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom` | [Lean file](../../lib/TopComb/CubeColorings/InvolutiveComplexes.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff` | [Lean file](../../lib/TopComb/CubeColorings/InvolutiveComplexes.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.cellBoundary_cellBoundary` | [Lean file](../../lib/TopComb/CubeColorings/ArrangementChains.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.sum_cellBoundary` | [Lean file](../../lib/TopComb/CubeColorings/ArrangementChains.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.ker_one_add_inv_rootComplex` | [Lean file](../../lib/TopComb/CubeColorings/RootArrangementComplex.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.subsingleton_rootComplex` | [Lean file](../../lib/TopComb/CubeColorings/RootArrangementComplex.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.ker_d_cubeBoundaryComplex` | [Lean file](../../lib/TopComb/CubeColorings/CubeChains.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.ker_aug_cubeBoundaryComplex` | [Lean file](../../lib/TopComb/CubeColorings/CubeChains.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex` | [Lean file](../../lib/TopComb/CubeColorings/CubeChains.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.finrank_span_rootVector_add_two_le` | [Lean file](../../lib/TopComb/CubeColorings/RookGalleries.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.hyperplane_inter_hull` | [Lean file](../../lib/TopComb/CubeColorings/ConeSections.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage` | [Lean file](../../lib/TopComb/CubeColorings/DegenerateSimplexMaps.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.facetImage_subset_codimTwoImage` | [Lean file](../../lib/TopComb/CubeColorings/DegenerateSimplexMaps.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero` | [Lean file](../../lib/TopComb/CubeColorings/RadialChains.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.sum_radial_succAbove_eq_zero` | [Lean file](../../lib/TopComb/CubeColorings/RootArrangementComplex.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.cellBoundary_radialChain` | [Lean file](../../lib/TopComb/CubeColorings/RadialBoundaries.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.d_radial` | [Lean file](../../lib/TopComb/CubeColorings/RootArrangementComplex.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.radialChain_neg` | [Lean file](../../lib/TopComb/CubeColorings/RadialChains.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.inv_radial` | [Lean file](../../lib/TopComb/CubeColorings/RootArrangementComplex.lean) | [Audit](../../lib/Audit/RootArrangements.lean) |
| `TopComb.CubeColorings.d_faceChain` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |
| `TopComb.CubeColorings.rookChainMap` | [Lean file](../../lib/TopComb/CubeColorings/NorineConjecture.lean) | [Audit](../../lib/Audit/AntipodalCubeColorings.lean) |

## Differences from the paper

Theorem 1.1 holds for every n, with no further hypothesis: for n = 0 the vertex is its own antipode,
and for n = 1 there is no antipodal colouring. The paper states n ≥ 2.

Section 4 is replaced. The target of the chain map is the cellular chain complex over 𝔽₂ of the fan
of the hyperplanes of W_K = {z ∈ ℝ^K : Σz_i = 0} spanned by roots e_a − e_b, with the antipodal
involution. The chain of a simplex is the sum of the cells of full dimension in the cone spanned by
the roots of its labels, in place of the class of a spherical polytope modulo subdivision.
Propositions 4.5 and 4.6 and Lemma 4.7 are proved for this complex, and no invariance under
subdivision is needed, since the cones on independent roots are subcomplexes of the fan.

Lemma 5.4 and equation (6) of Corollary 5.5 are proved for vectors of the spanning set of the
arrangement, here the roots; the paper allows any nonzero vectors of W_K. This suffices for the
proof. Lemma 5.4 is proved without a generic point. In Lemmas 5.3 and 5.4 and equation (6) the index
j of the formal statements is j − 1 of the paper.

The exactness of the chains of the boundary of the cube is proved with chain homotopies, one for
each coordinate, not quoted from the homology of the sphere. The arrangement complex is defined for
every finite central arrangement with trivial common kernel.

The proof of Lemma 5.6 cites "Corollary 5.1"; this is read as Lemma 5.1.


## Not formalized

- Lemmas 4.1 to 4.4 on spherical polytopes and the complex C^poly with the independence of its
  boundary map from subdivisions; Propositions 4.5 to 4.7 as printed for C^poly. No main statement
  depends on them.

## Sources consulted

- arXiv:2607.19276v1 (full text)
