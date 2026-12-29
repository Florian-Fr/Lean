# LC reductions yield isomorphic simplicial complexes

Jiří Matoušek, *LC reductions yield isomorphic simplicial complexes*, Contributions to Discrete
Mathematics 3 (2008), no. 2, 37–39.

Formalized in this collection; the authors of the paper were not involved.

A vertex of a simplicial complex whose link is a cone can be deleted. All complexes without such
vertices that are reached from a finite complex by successive deletions are isomorphic. This answers
a question of Y. Civan and E. Yalçın. Theorem 1.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.FacetNerve.exists_iso_of_strongCollapse` | proved | Two complexes without dominated vertices that are reached from the same complex by deletions of dominated vertices, one after the other, are isomorphic. The complex may be infinite. |
| Introduction, LC-reductions by linear colorings | `TopComb.LinearColoring.lcReducesTo_iff_strongCollapse` | proved | For a finite complex the LC-reductions defined by linear colorings are the sequences of deletions of dominated vertices. |
| Existence of a reduced complex | `TopComb.FacetNerve.exists_isIrreducible_strongCollapse` | proved | Every finite complex reduces to a complex without dominated vertices. |
| Form for strong homotopy types | `TopComb.FacetNerve.exists_iso_of_sameStrongHomotopyType` | proved | Two complexes without dominated vertices and with the same strong homotopy type are isomorphic. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FacetNerve.exists_iso_of_strongCollapse` | [Lean file](../../lib/TopComb/Nerve/StrongCoreUnique.lean) | [Audit](../../lib/Audit/StrongCoreUnique.lean) |
| `TopComb.LinearColoring.lcReducesTo_iff_strongCollapse` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.FacetNerve.exists_isIrreducible_strongCollapse` | [Lean file](../../lib/TopComb/Nerve/StrongCoreUnique.lean) | [Audit](../../lib/Audit/StrongCoreUnique.lean) |
| `TopComb.FacetNerve.exists_iso_of_sameStrongHomotopyType` | [Lean file](../../lib/TopComb/Nerve/StrongCoreUnique.lean) | [Audit](../../lib/Audit/StrongCoreUnique.lean) |

## Differences from the paper

The paper deletes a vertex if its link is a cone. In Lean a vertex v is deleted if there is another
vertex w such that every face with v remains a face after adding w. The two conditions agree.

Lean allows infinite complexes in the uniqueness theorem.

The paper derives the theorem from Lemma 1.2 by induction. The proof in Lean uses contiguity classes
of simplicial maps.


## Not formalized

- Lemma 1.2 as a separate statement: the deletions of two such vertices can be reduced to isomorphic
  complexes.

## Sources consulted

- Contributions to Discrete Mathematics 3 (2008), no. 2, 37–39 (the printed paper; read in full)
