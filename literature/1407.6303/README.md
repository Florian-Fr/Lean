# Expansion of building-like complexes

Alexander Lubotzky, Roy Meshulam, Shahar Mozes, *Expansion of building-like complexes*, arXiv
preprint (2014).

Source: arXiv:1407.6303 — https://arxiv.org/abs/1407.6303

Formalized in this collection; the authors of the paper were not involved.

Finite spherical buildings are coboundary expanders, with constants that depend only on the
dimension. The lower bound for building-like complexes (Theorem 1.3) with its corollaries for
matroids, partition matroids and buildings, and the overlap theorem for maps to Euclidean space.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.Expansion.isExpanding_of_acyclicCarriers` | proved | The lower bound for the expansion constant of a complex with a transitive group and acyclic carriers. |
| Corollary 3.1 | `TopComb.Expansion.isExpanding_matroid` | proved | The complex of the independent sets of a matroid whose automorphisms are transitive on the bases. |
| Section 3.1, vector spaces | `TopComb.Expansion.isExpanding_linearIndepOn` | proved | The complex of the linearly independent sets of a finite vector space. |
| Theorem 3.3 | `TopComb.Expansion.isExpanding_multipartite` | proved | The bound for the partition matroid with n + 1 classes of m elements. |
| Theorem 3.3, the octahedral sphere | `TopComb.Expansion.isExpanding_octahedral` | proved | For m = 2 the constant is at least 1. |
| Corollary 3.6, groups with a BN-pair | `TopComb.Expansion.isExpanding_bruhatDecomposition` | proved | The building of a finite group with a Bruhat decomposition. |
| Corollary 3.6, buildings | `TopComb.Expansion.isExpanding_building` | proved | A finite building of spherical type with a group that is transitive on the chambers. |
| Example after Corollary 3.6 | `TopComb.Expansion.isExpanding_glBuilding` | proved | The building of the general linear group over a finite field. The constant does not depend on the field. |
| Theorem 4.1 (M. Gromov, compare) | `TopComb.Expansion.topological_overlap` | proved-weaker | The overlap theorem for maps to Euclidean space, with hypotheses on cofilling and cosystoles in place of expansion. |
| Corollary 4.2 | `TopComb.Expansion.overlap_of_acyclicCarriers` | proved-weaker | The overlap property of building-like complexes for maps to Euclidean space of the same dimension. |
| Corollary 4.2, buildings | `TopComb.Expansion.overlap_building` | proved-weaker | The overlap property of finite buildings for maps to Euclidean space. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Expansion.isExpanding_of_acyclicCarriers` | [Lean file](../../lib/TopComb/Expansion/BuildingLike.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_matroid` | [Lean file](../../lib/TopComb/Expansion/Matroid.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_linearIndepOn` | [Lean file](../../lib/TopComb/Expansion/Matroid.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_multipartite` | [Lean file](../../lib/TopComb/Expansion/Multipartite.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_octahedral` | [Lean file](../../lib/TopComb/Expansion/Multipartite.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_bruhatDecomposition` | [Lean file](../../lib/TopComb/Expansion/Building.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_building` | [Lean file](../../lib/TopComb/Expansion/Building.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.isExpanding_glBuilding` | [Lean file](../../lib/TopComb/Expansion/Building.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.topological_overlap` | [Lean file](../../lib/TopComb/Expansion/Overlap.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.overlap_of_acyclicCarriers` | [Lean file](../../lib/TopComb/Expansion/PureOverlap.lean) | [Audit](../../lib/Audit/Expansion.lean) |
| `TopComb.Expansion.overlap_building` | [Lean file](../../lib/TopComb/Expansion/PureOverlap.lean) | [Audit](../../lib/Audit/Expansion.lean) |

## Differences from the paper

The constant for buildings in Lean has the factor C(n + 1, k + 2) once. The constant ε₂ of the paper
has its square and the largest order of a Weyl group of the given rank.

Degrees are counted by the number of vertices.


## Not formalized

- Theorem 4.1 and Corollary 4.2 for maps to manifolds.
- Claim 3.4: an upper bound for the expansion of partition matroids.
- Corollary 4.4 on property testing.

## Sources consulted

- https://arxiv.org/abs/1407.6303v1 (full text; Definitions 1.1 and 1.2, Theorems 1.3, 3.3 and 4.1,
  Corollaries 3.1, 3.6, 4.2 and 4.4, Claim 3.4)
