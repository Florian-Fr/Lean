# A certain combinatorial inequality

V. L. Dol'nikov, *A certain combinatorial inequality*, Siberian Mathematical Journal 29(3), 375–379
(Russian original 53–58) (1988).

Source: doi:10.1007/BF00969645 — https://doi.org/10.1007/BF00969645

Formalized in this collection; the authors of the paper were not involved.

Lower-bounds the chromatic number of the Kneser graph of a set system by its 2-colorability defect.
Theorem 1 for finite hypergraphs without empty edges, with a box-complex strengthening and a
comparison of defect conventions.

Formalization: TopComb and IntersectionPatterns (papers/1607.01003).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 53, (1), at r = 2 | `TopComb.colorabilityDefect_le_familyChromatic` | proved | Take r=2 in cd_r(F)≤(r−1)χ(KG^r(F)); F consists of nonempty subsets of a finite ground set. |
| Theorem 1, p. 53, (1), graph form | `IntersectionPatterns.dolnikov` | proved | Direct graph statement: krizWidth 2 G≤(kneserGraph G).chromaticNumber, with hG that each generator is nonempty. Proof rewrites width as colorability defect. |
| Theorem 1, coindex strengthening | `TopComb.BoxComplex.coindexGE_kneserGraph` | proved | For a family F of nonempty subsets of a finite type with e + 1 ≤ cd₂(F), a ℤ₂-map Sᵉ → B₀(KG(F)); so the coindex of the box complex is at least cd₂(F) − 1, and the chromatic bound follows from χ(G) ≥ coind B₀(G) + 1. A stronger form. |
| Definition of λ(G), p. 53 | `TopComb.isGreatest_card_union_colorabilityDefect` | proved | n − cd₂(F) is the largest size of A ∪ B over all sets A, B (not necessarily disjoint) containing no member of F, so cd₂(F) is the least number of elements whose removal leaves F 2-colorable, as in the quoted definition. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.colorabilityDefect_le_familyChromatic` | [Lean file](../../lib/TopComb/Kneser/Product.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `IntersectionPatterns.dolnikov` | [Lean file](../../papers/1607.01003/IntersectionPatterns/Kriz.lean) | [Audit](../../papers/1607.01003/Audit.lean) |
| `TopComb.BoxComplex.coindexGE_kneserGraph` | [Lean file](../../lib/TopComb/Index/KneserBoxComplex.lean) | [Audit](../../lib/Audit/KneserBoxComplex.lean) |
| `TopComb.isGreatest_card_union_colorabilityDefect` | [Lean file](../../lib/TopComb/Index/KneserBoxComplex.lean) | [Audit](../../lib/Audit/KneserBoxComplex.lean) |

## Differences from the paper

Dol’nikov assumes λ(G) < ∞ and proves γ(G) ≥ λ(G). Here λ is the minimum number of vertices deleted
to obtain a 2-colorable induced hypergraph, and γ is the chromatic number of the complement of the
intersection graph of its edges. Lean uses a finite ground set throughout. Finiteness of the defect
alone does not impose that restriction.

Uses an explicit nonempty-set convention and preservation under finite-ground-set relabeling. The
first endpoint generalizes to all r≥2.

colorabilityDefect 2 F is defined as n minus the largest total size of two disjoint sets that
contain no member of F; isGreatest_card_union_colorabilityDefect identifies it with the quoted
definition (sets not necessarily disjoint).

In the library the Kneser graph is encoded by its colorings (TopComb.FamilyColorable 2), and
colorabilityDefect_le_familyChromatic with r = 2 is the case r = 2 of Kříž's bound;
IntersectionPatterns.dolnikov states the bound for the chromatic number of the graph
TopComb.kneserGraph F itself, for F on {0, …, N}.


## Not formalized

- Infinite hypergraphs with finite defect and the subsequent bounds and applications.

## Sources consulted

- https://www.mathnet.ru/links/9bf0df58519b83557d28d97a34fcdbfd/smj7437.pdf (Russian original, p.
  53, definitions, Theorem 1 and equation (1))
