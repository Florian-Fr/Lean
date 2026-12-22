# On the imbedding of systems of compacta in simplicial complexes

Karol Borsuk, *On the imbedding of systems of compacta in simplicial complexes*, Fundamenta
Mathematicae 35, 217–234 (1948).

Source: doi:10.4064/fm-35-1-217-234 — https://doi.org/10.4064/fm-35-1-217-234

Formalized in this collection; the authors of the paper were not involved.

A finite-dimensional compactum with a regular decomposition has the homotopy type of the nerve.
Corollary 3 on p. 234 for finite simplicial complexes covered by subcomplexes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 3, p. 234, simplicial case | `TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve` | proved-weaker | The realization of a finite simplicial complex with a finite subcomplex cover having contractible nonempty intersections is homotopy equivalent to the realization of the nerve. |
| Corollary 3, p. 234, book formulation | `UsingBorsukUlam.theorem_4_4_4` | proved-weaker | Matoušek’s statement for a finite simplicial complex covered by finitely many subcomplexes whose intersections are empty or contractible; empty members are allowed and are not vertices of the nerve. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.nonempty_homotopyEquiv_realization_nerve` | [Lean file](../../lib/TopComb/Nerve/NerveLemma.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `UsingBorsukUlam.theorem_4_4_4` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter4.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter4.lean) |

## Differences from the paper

Borsuk works throughout with metric spaces. A decomposition in §4 is a finite sequence of closed
sets covering the space. The regularity condition used in the introduction and the proof of Theorem
2 is that every nonempty intersection of one or more members is an absolute retract. The conclusion
of Corollary 3 is homotopy equivalence, even though the preceding sentence mentions homotopy groups.

A finite complex and its subcomplexes give compact polyhedra. Each nonempty intersection is a finite
polyhedron, hence an absolute neighborhood retract. Contractibility makes it an absolute retract.
This identifies the classical specialization. The Lean proof works directly with subcomplexes and
needs no comparison of retract notions.

The library requires nonempty members. The book formulation discards empty members when forming the
nerve, as in the construction on p. 233.


## Not formalized

- General regular decompositions, the realization theorem for arbitrary finite closed decompositions
  (Theorem 1) and the deformation-retract construction of Theorem 2.

## Sources consulted

- https://matwbn.icm.edu.pl/ksiazki/fm/fm35/fm35119.pdf (IMPAN scan, pp. 217–218, §4 p. 224, §8 p.
  230 and pp. 233–234, Corollary 3)
- https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/35/0/93646/on-the-imbedding-of-systems-of-compacta-in-simplicial-complexes
  (publisher download)
