# Embedding up to homotopy type in Euclidean space

A. N. Dranišnikov, D. Repovš, *Embedding up to homotopy type in Euclidean space*, Bulletin of the
Australian Mathematical Society 47(1), 145–148 (1993).

Source: doi:10.1017/S0004972700012338 — https://doi.org/10.1017/S0004972700012338

Formalized in this collection; the authors of the paper were not involved.

Constructs embeddings up to homotopy in twice the dimension and applies this to realization of
finitely presented groups. The existence part of the unnumbered Corollary.

Formalization: TopComb library and papers/1602.04131 (EuclideanRips).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary (existence) | `EuclideanRips.dranishnikov_repovs` | proved | Every finitely presented group is isomorphic to the fundamental group at each base point of a path-connected finite geometric polyhedron in ℝ⁴ with faces of size at most 3. |
| Corollary (existence; library form) | `TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented` | proved | Same existence theorem, phrased for realization of the abstract vertex complex of a finite geometric complex. |
| Corollary (existence; for a given finite presentation) | `TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup` | proved | For a list of relators in a free group on finitely many generators, there is a finite geometric simplicial complex in ℝ⁴ with faces of at most three vertices whose polyhedron is path-connected with fundamental group at every point isomorphic to the presented group. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `EuclideanRips.dranishnikov_repovs` | [Lean file](../../papers/1602.04131/EuclideanRips/TheoremIII.lean) | [Audit](../../papers/1602.04131/Audit.lean) |
| `TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented` | [Lean file](../../lib/TopComb/Simplicial/PresentationR4.lean) | [Audit](../../papers/1602.04131/Audit.lean) |
| `TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup` | [Lean file](../../lib/TopComb/Simplicial/PresentationR4.lean) | [Audit](../../lib/Audit/PresentationR4.lean) |

## Differences from the paper

The corollary additionally permits a realization of minimal Euler characteristic. Lean makes no
minimality assertion and uses dimension at most two rather than insisting on exactly two.

The polyhedron is the abstract realization Nerve.Poly (vertexComplex L) of a finite geometric
complex L in EuclideanSpace ℝ (Fin 4); the library relates it to the union of the simplices of L in
PLMfd/Geometric.lean. The construction is explicit: the grid of the presentation complex lies in a
plane of ℝ⁴ and the cones over the relator cycles above it, rather than using general position.


## Not formalized

- General Stallings embedding-up-to-homotopy theorem for every finite n-dimensional CW complex and
  the minimal Euler characteristic condition of the Corollary.

## Sources consulted

- https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/embedding-up-to-homotopy-type-in-euclidean-space/3F82F7BCD77CD94F5C17F90A70BD9766
- https://www.researchgate.net/publication/232019504_Embedding_up_to_homotopy_type_in_Euclidean_space
  (full text, Corollary)
- M. Adamaszek, F. Frick, A. Vakili, On homotopy types of Euclidean Rips complexes,
  arXiv:1602.04131, proof of Theorem III (where the statement is cited)
