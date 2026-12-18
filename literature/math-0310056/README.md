# Complexes of graph homomorphisms

Eric Babson, Dmitry N. Kozlov, *Complexes of graph homomorphisms*, Israel Journal of Mathematics
152, 285–312; DOI 10.1007/BF02771988 (2006).

Source: arXiv:math/0310056 — https://arxiv.org/abs/math/0310056

Formalized in this collection; the authors of the paper were not involved.

Hom complexes of graphs give topological lower bounds on chromatic numbers. The Stiefel–Whitney
height bound and connectivity of Hom complexes of complete graphs, including the sphere description
for the two-vertex source.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.7 | `TopComb.HomComplex.HomK.le_chromaticNumber_of_heightGE` | proved | The printed bound is χ(G) ≥ k+m for m≥2 and nonzero w₁^k. Lean writes the source as K_(m+2), k natural, and uses HeightGE, yielding χ(G) ≥ k+m+2. The printed k=-1 boundary is not stated. |
| Theorem 1.7 (coindex consequence) | `TopComb.HomComplex.HomK.le_chromaticNumber_of_coindexGE` | proved | Consequence via coindex ≤ height. |
| Proposition 4.3 | `TopComb.HomComplex.HomK.sphereHomeomorph` | proved-weaker | Two-vertex source and d+2 target vertices give a homeomorphism Hom(K₂, K_{d+2}) ≅ S^d; the printed proposition is an isomorphism of cell complexes with the boundary complex of M_n^*, and the cell structure is not part of the Lean statement. |
| Proposition 4.5 (connectivity) | `TopComb.HomComplex.HomK.conn_complete` | proved-weaker | For K_(m+2) and K_(m+d+2) the connectivity is exactly d−1; the printed proposition additionally gives a wedge of d-spheres. |
| Proposition 4.3 (flip is the antipodal map) | `TopComb.HomComplex.HomK.sphereHomeomorph_neg_one_smul` | proved-weaker | The homeomorphism Hom(K₂, K_{d+2}) ≅ S^d takes the exchange of the two vertices of K₂ to the antipodal map. The paper’s cell-complex isomorphism with the boundary of M_n^* is not part of the Lean statement. |
| Consequence of Proposition 4.5 (index) | `TopComb.HomComplex.HomK.ind_complete` | proved | ind Hom(K_{m+2}, K_{m+d+2}) = d, i.e. n − m for Hom(K_m, K_n). Not printed in the paper; it follows from the homotopy type in Proposition 4.5. |
| Consequence of Proposition 4.5 (coindex) | `TopComb.HomComplex.HomK.coind_complete` | proved | coind Hom(K_{m+2}, K_{m+d+2}) = d. Not printed in the paper; it follows from the homotopy type in Proposition 4.5. |
| Consequence of Proposition 4.5 (height) | `TopComb.HomComplex.HomK.ht_complete` | proved | ht Hom(K_{m+2}, K_{m+d+2}) = d (w₁^d ≠ 0, w₁^(d+1) = 0); the height bound is the step “by dimensional reasons” in the proof of Theorem 1.7. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HomComplex.HomK.le_chromaticNumber_of_heightGE` | [Lean file](../../lib/TopComb/Index/HomComplex.lean) | [Audit](../../lib/Audit/HomComplex.lean) |
| `TopComb.HomComplex.HomK.le_chromaticNumber_of_coindexGE` | [Lean file](../../lib/TopComb/Index/HomComplex.lean) | [Audit](../../lib/Audit/HomComplex.lean) |
| `TopComb.HomComplex.HomK.sphereHomeomorph` | [Lean file](../../lib/TopComb/Index/HomComplexConn.lean) | [Audit](../../lib/Audit/HomComplexConn.lean) |
| `TopComb.HomComplex.HomK.conn_complete` | [Lean file](../../lib/TopComb/Index/HomComplexConn.lean) | [Audit](../../lib/Audit/HomComplexConn.lean) |
| `TopComb.HomComplex.HomK.sphereHomeomorph_neg_one_smul` | [Lean file](../../lib/TopComb/Index/HomComplexConn.lean) | [Audit](../../lib/Audit/HomComplexConn.lean) |
| `TopComb.HomComplex.HomK.ind_complete` | [Lean file](../../lib/TopComb/Index/HomComplex.lean) | [Audit](../../lib/Audit/HomComplex.lean) |
| `TopComb.HomComplex.HomK.coind_complete` | [Lean file](../../lib/TopComb/Index/HomComplex.lean) | [Audit](../../lib/Audit/HomComplex.lean) |
| `TopComb.HomComplex.HomK.ht_complete` | [Lean file](../../lib/TopComb/Index/HomComplex.lean) | [Audit](../../lib/Audit/HomComplex.lean) |

## Differences from the paper

Graphs are finite loopless simple graphs; the paper also permits loops. Indices are shifted to use
natural numbers. The connectivity statement concerns m≥2; the trivial m=1 case is not part of the
mapped theorem.

The Hom complex is realized as the space of tuples of probability vectors on V(G) whose supports at
the ends of every edge of K_{m+2} are completely joined in G (the geometric realization of the
paper’s polyhedral complex). The hypothesis w₁^k ≠ 0 is Z2.HeightGE (HomK m G) k for the double
cover given by exchanging the vertices 0 and 1. The coindex form (an equivariant map S^k →
Hom(K_{m+2}, G)) gives the remark after Theorem 1.7 (Conjecture 1.6 for T = K_m).

Proposition 4.3 is stated up to homeomorphism; Proposition 4.5 as conn Hom(K_{m+2}, K_{m+d+2}) = d −
1, i.e. (n−m−1)-connected together with sharpness (not (n−m)-connected).


## Not formalized

- Wedge-of-spheres type for m≥3, enumeration (Proposition 4.6), general folds and forest/complement
  results (§5) are not established by these declarations.
- Hom(K₂, G) ≃ N(G) (Proposition 4.2) and the results of Section 2 are not formalized.

## Sources consulted

- https://arxiv.org/pdf/math/0310056 (v4, Theorem 1.7, Propositions 4.3, 4.5, 4.6; section 5)
- https://arxiv.org/abs/math/0310056v4 (numbers used for the comparison)
