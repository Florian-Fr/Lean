# Combinatorics and topology of complements of hyperplanes

Peter Orlik, Louis Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent.
Math. 56 (1980), 167–189.

Source: doi:10.1007/BF01392549 — https://doi.org/10.1007/BF01392549

Formalized in this collection; the authors of the paper were not involved.

The cohomology ring of the complement of a complex hyperplane arrangement in terms of the lattice of
intersections. The presentation of the cohomology ring and the Poincaré polynomial (Theorems 2.6 and
5.2). The results on group actions are not formalized.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5.2, isomorphism | `TopComb.OrlikSolomon.hyperplaneRingEquiv` | proved | The cohomology ring of the complement of finitely many linear hyperplanes in a complex vector space is the Orlik–Solomon algebra of the matroid of the hyperplanes, over every commutative ring. |
| Theorem 5.2, generators | `TopComb.OrlikSolomon.hyperplaneRingEquiv_generator` | proved | The isomorphism sends the generator of a hyperplane to its class in degree one, the pullback of the generator of the cohomology of the punctured plane along the linear form. |
| Theorem 5.2, grading | `TopComb.OrlikSolomon.map_orlikSolomonPiece_complementRingEquiv` | proved | The isomorphism preserves the degrees. |
| Theorem 5.2, Poincaré polynomial | `TopComb.bettiNumber_hyperplaneComplement_eq_sum` | proved | The Betti number of degree i is the sum of \|μ(X)\| over the elements X of codimension i in the lattice of intersections. |
| Theorem 5.2, characteristic polynomial | `TopComb.OrlikSolomon.finrank_cohomologyGroup_complement` | proved | The rank of the cohomology group of degree i is up to sign a coefficient of the characteristic polynomial of the matroid, over every commutative ring. |
| Theorem 2.6 | `TopComb.OrlikSolomon.finrank_orlikSolomonPiece` | proved | For a finite matroid without loops, the rank of the part of degree i of the algebra is up to the sign (−1)^i a coefficient of the characteristic polynomial. |
| Proposition 2.10 | `TopComb.OrlikSolomon.isInternal_flatPiece` | proved | The algebra is the direct sum of the parts that belong to the flats. |
| (2.11) | `TopComb.OrlikSolomon.elementPiece_eq_iSup_flatPiece` | proved | The part of degree k is the sum of the parts for the flats of rank k. |
| Lemma 2.17 | `TopComb.OrlikSolomon.natAbs_mu_eq_finrank` | proved | The rank of the part for a flat F is \|μ(0, F)\|. |
| Consequence of Theorem 5.2 | `TopComb.OrlikSolomon.intersectionLatticeRingEquiv` | proved | An isomorphism of the lattices of intersections of two arrangements gives an isomorphism of the cohomology rings of the complements. |
| Introduction, the presentation of V. I. Arnold | `TopComb.OrlikSolomon.arnoldRingEquiv` | proved | The cohomology ring of the space of n distinct points in the plane is the quotient of the exterior algebra by the relations of Arnold. |
| (1.1) | `TopComb.bettiNumber_braidArrangement_eq_coeff` | proved | The Betti numbers of this space are the absolute values of the coefficients of t(t − 1)⋯(t − n + 1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OrlikSolomon.hyperplaneRingEquiv` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/Invariance.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.hyperplaneRingEquiv_generator` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/Invariance.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.map_orlikSolomonPiece_complementRingEquiv` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/ComplementRing.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.bettiNumber_hyperplaneComplement_eq_sum` | [Lean file](../../lib/TopComb/Arrangement/Poincare/ComplexComplement.lean) | [Audit](../../lib/Audit/HyperplaneArrangements.lean) |
| `TopComb.OrlikSolomon.finrank_cohomologyGroup_complement` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/ComplementRing.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.finrank_orlikSolomonPiece` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/NbcBasis.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.isInternal_flatPiece` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/FlatPieces.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.elementPiece_eq_iSup_flatPiece` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/FlatPieces.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.natAbs_mu_eq_finrank` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/FlatPieces.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.intersectionLatticeRingEquiv` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/Invariance.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.OrlikSolomon.arnoldRingEquiv` | [Lean file](../../lib/TopComb/Arrangement/OrlikSolomonAlgebra/Configuration.lean) | [Audit](../../lib/Audit/OrlikSolomonAlgebras.lean) |
| `TopComb.bettiNumber_braidArrangement_eq_coeff` | [Lean file](../../lib/TopComb/Arrangement/Poincare/ComplexComplement.lean) | [Audit](../../lib/Audit/HyperplaneArrangements.lean) |

## Differences from the paper

The paper works over the complex numbers with de Rham cohomology and the forms dφ/2πiφ. Lean uses
singular cohomology with coefficients in a commutative ring and the pullbacks of a generator of the
cohomology of the punctured plane.

The algebra is defined in the paper for a finite geometric lattice and in Lean for a matroid, with
the flats of rank one as generators. The ideal is generated by the boundaries of the circuits
instead of all dependent sets. This is the same ideal.

The hyperplanes are given in Lean as a finite family, so repetitions are allowed.

The paper deduces Theorem 5.2 from the results of E. Brieskorn. The Lean proof of the ring
isomorphism contains the topological part as well.


## Not formalized

- Theorem 3.7: the isomorphic algebra ℬ that is spanned by chains in the lattice, with the shuffle
  product.
- Theorem 4.8 and Corollary 5.7: the character of the action of a group of automorphisms of the
  lattice on the algebra and on the cohomology of the complement, and the Poincaré polynomial of the
  orbit space.
- Theorems 4.3 and 4.4 and Corollary 5.8 on the representations of the group.
- Theorem 3.14 of K. Baclawski and Corollary 5.6 on the homology of geometric lattices.
- Proposition 5.11: the interpretation of the boundary map by a vector field.

## Sources consulted

- Invent. Math. 56 (1980), 167–189 (full text; Theorems 2.6, 3.7, 4.4, 4.8 and 5.2, Proposition
  2.10, Corollaries 5.6–5.8)
