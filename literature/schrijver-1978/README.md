# Vertex-critical subgraphs of Kneser graphs

A. Schrijver, *Vertex-critical subgraphs of Kneser graphs*, Nieuw Archief voor Wiskunde (3) 26,
454–461 (1978).

Source: https://ir.cwi.nl/pub/9898/9898D.pdf — https://ir.cwi.nl/pub/9898/9898D.pdf

Formalized in this collection; the authors of the paper were not involved.

Stable n-subsets in a cyclically ordered set induce a Kneser subgraph with the same chromatic number
as Kneser graphs, and this induced subgraph is vertex-critical. Theorems 2–3. Theorem 1 supplies the
Gale-type geometric ingredient through vendored PaperLib.

Formalization: TopComb; Theorem 1 uses vendored PaperLib..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.Lovasz.le_chromaticNumber_schrijverGraph` | proved | For a stable k-set graph on d+2k cyclic vertices, k≥1, χ≥d+2, so no partition into d+1 pairwise-intersecting classes. |
| Theorem 2 | `TopComb.familyChromatic_two_stable_kSets` | proved | The stronger uniformity-r statement for cyclically 2-stable families specializes at r=2 to the exact equality d+2. |
| Theorem 3 | `TopComb.familyColorable_stable_ne` | proved | For every stable n-subset S of a (2n+k)-cycle, colors the remaining stable n-sets with k+1 colors; together with Theorem 2 establishes vertex-criticality. |
| Theorem 3 (any cycle length) | `TopComb.familyColorable_isStable_ne` | proved | For a 2-stable n-subset S of ℤ/m (n ≥ 1, m ≥ 2), the other 2-stable n-subsets have a coloring with m + 1 − 2n colors in which no two disjoint sets get the same color; with m = 2n + k this is familyColorable_stable_ne. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Lovasz.le_chromaticNumber_schrijverGraph` | [Lean file](../../lib/TopComb/Index/SchrijverBoxComplex.lean) | [Audit](../../lib/Audit/SchrijverBoxComplex.lean) |
| `TopComb.familyChromatic_two_stable_kSets` | [Lean file](../../lib/TopComb/Kneser/StableBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.familyColorable_stable_ne` | [Lean file](../../lib/TopComb/Kneser/SchrijverCritical.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.familyColorable_isStable_ne` | [Lean file](../../lib/TopComb/Kneser/SchrijverCritical.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

Cyclic stability is IsStable 2 on Fin; vertex-criticality is expressed by a proper coloring after
deletion of any vertex together with the chromatic lower bound.

The paper's KG'_{n,k} has as vertices the stable n-subsets of {1, …, 2n+k}; in Lean
SimpleGraph.schrijverGraph m k has the k-subsets of ℤ/m with no two cyclically consecutive elements,
so KG'_{n,k} is schrijverGraph (2n+k) n.

Theorem 2 is proved through the coindex of Matoušek's box complex and the stable form of Gale's
lemma (exists_cyclicallyStable_in_open_hemisphere, vendored code); the coloring with m − 2k + 2
colors (the upper bound) is vendored code. The combination of Theorems 2 and 3 into
vertex-criticality has no separate name.


## Not formalized

- Theorem 1 (particular Gale point configuration) is proved in vendored PaperLib, not counted as an
  independent nonvendored result under D4.

## Sources consulted

- https://ir.cwi.nl/pub/9898/9898D.pdf (Theorems 1–3, pp. 458–460)
- https://research.tue.nl/en/publications/vertex-critical-subgraphs-of-kneser-graphs/
- catalogue/data/entries/schrijver.z2.ind.yaml (Theorems 2 and 3, p. 459, recorded as checked)
- https://arxiv.org/abs/math/0103146 (Ziegler, Theorem 8.1)
- J. Matoušek, Using the Borsuk–Ulam Theorem, Theorem 3.5.3
