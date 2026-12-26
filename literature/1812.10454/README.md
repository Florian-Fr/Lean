# Combinatorial Lefschetz theorems beyond positivity

Karim Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv preprint (2018).

Source: arXiv:1812.10454 — https://arxiv.org/abs/1812.10454

Formalized in this collection; the authors of the paper were not involved.

The hard Lefschetz theorem for face rings of spheres, with applications to face numbers, Betti
numbers and embeddings. Theorems I and II, for all triangulated spheres, the characterization of
their face numbers (g-theorem), Kühnel’s bounds for the Betti numbers of closed topological
manifolds, the bound for the number of faces of subcomplexes of spheres and manifolds and of
complexes embedded in Euclidean space, and the inequality for the number of crossings.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem I | `TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere` | proved | The generic Lefschetz property and the Hall–Laman relations for PL spheres, for all parameters in an open dense set and all linear forms in an open dense set. |
| Theorem I for triangulated spheres | `TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere` | proved | The same for every triangulation of a sphere. |
| Theorem II | `TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere` | proved | Biased Poincaré duality for PL spheres: for all parameters in an open dense set the pairing restricted to a squarefree monomial ideal is nondegenerate in the first factor. |
| Theorem II for triangulated spheres | `TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere` | proved | The same for every triangulation of a sphere. |
| Theorem 9.1 (compare) | `TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar` | proved-weaker | The generic Lefschetz property and the Hall–Laman relations for homology spheres modulo two. The paper has the Lefschetz property for rational homology spheres. |
| Section 1.6 (1), g-theorem for spheres | `TopComb.GTheorem.gTheorem` | proved | The conditions of P. McMullen characterize the h-numbers of triangulated spheres. The existence part is due to L. J. Billera and C. W. Lee. |
| Section 1.6 (1), g-theorem for homology spheres (compare) | `TopComb.GTheorem.tfae_gNumbers` | proved-weaker | The same conditions for PL spheres, triangulated spheres and homology spheres modulo two. |
| Section 1.6 (1), necessary conditions for manifolds (compare) | `TopComb.ManifoldFaceNumbers.exists_isMSequence_of_isHomologyManifold` | proved-weaker | The differences of the numbers h″ of a closed homology manifold over a field of characteristic two form an M-sequence. |
| Section 1.6 (1), Kühnel’s bounds, topological manifolds | `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le_of_charZero` | proved | The bounds for the rational Betti numbers of a triangulated closed topological manifold. |
| Section 1.6 (1), Kühnel’s bounds, homology manifolds (compare) | `TopComb.KuehnelBounds.choose_mul_finrank_le_of_charZero` | proved-weaker | The bounds for the rational Betti numbers of closed homology manifolds over a field of characteristic two. |
| Corollary 4.8 and Section 1.6 (3), subcomplexes | `TopComb.SubcomplexBounds.faceCount_le_of_homeomorph_sphere` | proved | A subcomplex of a triangulated sphere of dimension 2k has at most k + 2 times as many faces of dimension k as faces of dimension k − 1. |
| Section 1.6 (3), number of vertices | `TopComb.SubcomplexBounds.faceCount_le_mul_choose_of_homeomorph_sphere` | proved | The resulting bound (k + 2) binom(n, k) for a subcomplex with n vertices. |
| Section 1.6 (3), piecewise linear embeddings | `TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds` | proved | The bound f_k ≤ (k + 2) f_{k−1} for a finite complex with a piecewise linear embedding in Euclidean space of dimension 2k, k ≥ 1. The step from embeddings to subcomplexes of spheres is due to K. Adiprasito and Z. Patáková (arXiv:2404.12265). |
| Section 1.6 (3), topological embeddings (addition) | `TopComb.EmbeddedComplexes.faceCount_le_of_injective` | proved | The same bound for a complex with a continuous injective map to Euclidean space of dimension 2k, k ≥ 3. |
| Section 1.6 (3), crossings, affine maps (compare) | `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap` | proved-weaker | If f_k ≥ (k + 3) f_{k−1}, then at least f_k^{k+2} / ((k + 3)^{k+2} f_{k−1}^{k+1}) unordered pairs of disjoint k-faces have images with a common point, for k ≥ 1 and maps that are affine on every face. |
| Section 1.6 (3), crossings, continuous maps | `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs` | proved | The same bound for all continuous maps, k ≥ 3. |
| Observation 4.3, dual form | `TopComb.SubcomplexBounds.exists_mul_eq_of_le` | proved | Surjectivity of the multiplication by a linear form passes to subcomplexes. |
| Remark 4.9, subcomplexes of manifolds (compare) | `TopComb.KuehnelBounds.faceCount_le_middle_of_chartedSpace` | proved-weaker | The bound for subcomplexes of a triangulated closed manifold of dimension 2k, with an additional term that contains the k-th Betti number in characteristic two. |
| Remark 4.9, complete complexes (compare) | `TopComb.KuehnelBounds.choose_le_middle_of_chartedSpace` | proved-weaker | If all sets of k + 1 of the n given vertices are faces of a triangulated closed manifold of dimension 2k, then binom(n − k − 2, k + 1) is at most binom(2k + 1, k + 1) times the k-th Betti number in characteristic two. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere` | [Lean file](../../lib/TopComb/GenericLefschetz/Spheres.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/GenericLefschetz/Spheres.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere` | [Lean file](../../lib/TopComb/GenericLefschetz/Spheres.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/GenericLefschetz/Spheres.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar` | [Lean file](../../lib/TopComb/GenericLefschetz/Spheres.lean) | [Audit](../../lib/Audit/GenericLefschetz.lean) |
| `TopComb.GTheorem.gTheorem` | [Lean file](../../lib/TopComb/GTheorem/Sufficiency.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.tfae_gNumbers` | [Lean file](../../lib/TopComb/GTheorem/Sufficiency.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.ManifoldFaceNumbers.exists_isMSequence_of_isHomologyManifold` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/Lefschetz.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.KuehnelBounds.choose_mul_finrank_singularHomology_le_of_charZero` | [Lean file](../../lib/TopComb/KuehnelBounds/Bounds.lean) | [Audit](../../lib/Audit/KuehnelBounds.lean) |
| `TopComb.KuehnelBounds.choose_mul_finrank_le_of_charZero` | [Lean file](../../lib/TopComb/KuehnelBounds/Bounds.lean) | [Audit](../../lib/Audit/KuehnelBounds.lean) |
| `TopComb.SubcomplexBounds.faceCount_le_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/SubcomplexBounds/Subcomplexes.lean) | [Audit](../../lib/Audit/SubcomplexBounds.lean) |
| `TopComb.SubcomplexBounds.faceCount_le_mul_choose_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/SubcomplexBounds/Subcomplexes.lean) | [Audit](../../lib/Audit/SubcomplexBounds.lean) |
| `TopComb.EmbeddedComplexes.faceCount_le_of_plEmbeds` | [Lean file](../../lib/TopComb/EmbeddedComplexes/PLEmbedding.lean) | [Audit](../../lib/Audit/EmbeddedComplexes.lean) |
| `TopComb.EmbeddedComplexes.faceCount_le_of_injective` | [Lean file](../../lib/TopComb/EmbeddedComplexes/AlmostEmbedding.lean) | [Audit](../../lib/Audit/EmbeddedComplexes.lean) |
| `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs_affMap` | [Lean file](../../lib/TopComb/EmbeddedComplexes/CrossingNumber.lean) | [Audit](../../lib/Audit/EmbeddedComplexes.lean) |
| `TopComb.EmbeddedComplexes.div_le_ncard_crossingPairs` | [Lean file](../../lib/TopComb/EmbeddedComplexes/CrossingNumber.lean) | [Audit](../../lib/Audit/EmbeddedComplexes.lean) |
| `TopComb.SubcomplexBounds.exists_mul_eq_of_le` | [Lean file](../../lib/TopComb/SubcomplexBounds/Subcomplexes.lean) | [Audit](../../lib/Audit/SubcomplexBounds.lean) |
| `TopComb.KuehnelBounds.faceCount_le_middle_of_chartedSpace` | [Lean file](../../lib/TopComb/KuehnelBounds/Subcomplexes.lean) | [Audit](../../lib/Audit/KuehnelBounds.lean) |
| `TopComb.KuehnelBounds.choose_le_middle_of_chartedSpace` | [Lean file](../../lib/TopComb/KuehnelBounds/CompleteSkeleton.lean) | [Audit](../../lib/Audit/KuehnelBounds.lean) |

## Differences from the paper

The proofs in Lean are different ones. They use the anisotropy theorem of S. Papadakis and V.
Petrotou in characteristic two and the specialization argument of K. Karu and E. Xiao for
characteristic zero.

The hypothesis on homology spheres and manifolds in Lean is over the field with two elements. This
includes all triangulated spheres and all triangulated closed topological manifolds. Rational
homology spheres and manifolds without this property are not included.

Theorems I and II are for PL spheres in the paper, with extensions in Section 9. Lean has them for
all triangulated spheres.

Remark 4.9 prints the binomial coefficient binom(n − k − 1, k + 1) and uses rational Betti numbers.
The formal statement has binom(n − k − 2, k + 1) and Betti numbers in characteristic two.

The bounds for Betti numbers use reduced Betti numbers in degree zero.


## Not formalized

- Theorem 9.1 for all rational homology spheres and Theorem 9.2 for rational manifolds, and with
  them the g-theorem and Kühnel’s bounds in this generality.
- Corollary III on toric varieties.
- Section 1.6 (2): the bounds for the homology of induced subcomplexes.
- The inequality for the number of crossings of a piecewise linear map to Euclidean space of
  dimension 2k that is not affine on every face, for k ≤ 2.
- The first part of Remark 4.9 on algebraic shifting (G. Kalai).

## Sources consulted

- https://arxiv.org/abs/1812.10454v4 (Sections 1, 4.3, 4.6 and 9; Theorems I, II, 9.1 and 9.2,
  Corollaries III and 4.8, Observation 4.3, Remarks 1.1 and 4.9)
