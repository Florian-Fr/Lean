# Strong homotopy types, nerves and collapses

Jonathan Ariel Barmak, Elias Gabriel Minian, *Strong homotopy types, nerves and collapses*, Discrete
& Computational Geometry 47(2), 301–328 (2012).

Source: arXiv:0907.2954 — https://arxiv.org/abs/0907.2954

Formalized in this collection; the authors of the paper were not involved.

Strong homotopy types of simplicial complexes; the nerve of the facets and its iterates detect cores
and strong collapsibility. Proposition 3.4, Lemma 3.6, Proposition 3.7 and Theorem 3.8.

Formalization: TopComb library (lib/TopComb/Nerve/FacetNerve.lean,
lib/TopComb/Nerve/StrongCore.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 3.4 | `TopComb.FacetNerve.strongCollapse_double` | proved | A finite simplicial complex strong-collapses to an embedded copy of the double nerve N²(K) of its facets. |
| Lemma 3.6 | `TopComb.FacetNerve.minimal_iff_double_iso` | proved | K is minimal (no dominated vertex) iff N²(K) ≅ K; the converse needs only a bijection of vertex sets. |
| Proposition 3.7 | `TopComb.FacetNerve.Complex.exists_positive_iterate_core` | proved | Some iterate Nⁿ(K), n ≥ 1, is a core of K (minimal, and reached by strong collapse onto an injective copy). |
| Theorem 3.8 | `TopComb.FacetNerve.Complex.stronglyCollapsible_iff_iterate_point` | proved | K is strong collapsible iff some iterate Nⁿ(K), n ≥ 1, is a point. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FacetNerve.strongCollapse_double` | [Lean file](../../lib/TopComb/Nerve/FacetNerve.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FacetNerve.minimal_iff_double_iso` | [Lean file](../../lib/TopComb/Nerve/StrongCore.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FacetNerve.Complex.exists_positive_iterate_core` | [Lean file](../../lib/TopComb/Nerve/StrongCore.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FacetNerve.Complex.stronglyCollapsible_iff_iterate_point` | [Lean file](../../lib/TopComb/Nerve/StrongCore.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

In Theorem 3.8, “strongly collapsible” is the vendored PaperLib notion (the identity is contiguous
to a constant map, i.e. K has the strong homotopy type of a point); the paper means K ↘↘ * by
elementary strong collapses. The two agree by §2 of the paper (Theorem 2.11 and Corollary 2.8), and
in Lean this follows from exists_even_iterate_core and card_one_of_minimal, but is not stated as a
separate theorem.

Cores are “minimal and reached by strong collapse onto an injective copy”, Definition 2.10 with the
isomorphism explicit. The empty complex is allowed (both sides of Theorem 3.8 are false).

Proposition 3.4 also gives ordinary collapse and strong homotopy equivalence (collapsesTo_double,
sameStrongHomotopyType_double).


## Not formalized

- The results of §2 (strong homotopy types, uniqueness of cores) and of §4 onward are not formalized
  as such.

## Sources consulted

- https://arxiv.org/abs/0907.2954 (TeX e-print: Definition 2.10, Remark 2.2, Lemma 3.3, Proposition
  3.4, Lemma 3.6, Proposition 3.7 and Theorem 3.8; read on 2026-12-21)
- Bibliography of arXiv:2512.23108 (journal reference)
