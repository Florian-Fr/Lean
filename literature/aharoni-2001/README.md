# Ryser's conjecture for tripartite 3-graphs

Ron Aharoni, *Ryser's conjecture for tripartite 3-graphs*, Combinatorica 21(1), 1–4 (2001).

Source: doi:10.1007/s004930170001 — https://doi.org/10.1007/s004930170001

Formalized in this collection; the authors of the paper were not involved.

The case r = 3 of Ryser’s conjecture: in a tripartite 3-graph the least size of a cover is at most
twice the largest size of a matching. The proof uses a deficiency form of a theorem on disjoint
representatives. All numbered statements of the paper, for hypergraphs with finite vertex set.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.3 | `TopComb.ryser_tripartite` | proved | A hypergraph with finite vertex set, divided into three classes such that each edge has exactly one vertex in each class, has a vertex cover of size at most twice the size of a largest matching. |
| Theorem 2.3, case r = 3 of the conjecture | `TopComb.ryserConjectureFor_three` | proved | The case r = 3 of the statement Hypergraph.RyserConjectureFor of the vendored PaperLib library. |
| Theorem 2.2 | `TopComb.MatchingWidth.exists_partial_representatives` | proved | If the matching width of the union of any subfamily is at least its size minus the deficiency, all but that many members of the family have disjoint representatives. |
| Theorem 1.3 (Aharoni and Haxell) | `TopComb.MatchingWidth.exists_disjoint_representatives` | proved | If the matching width of the union of every subfamily is at least its size, the family has a system of disjoint representatives. |
| Lemma 1.1 | `TopComb.MatchingWidth.of_matching_card` | proved | The matching width of a hypergraph with edges of size at most r is at least the size of a matching divided by r. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ryser_tripartite` | [Lean file](../../lib/TopComb/Combinatorics/Ryser.lean) | [Audit](../../lib/Audit/Ryser.lean) |
| `TopComb.ryserConjectureFor_three` | [Lean file](../../lib/TopComb/Combinatorics/Ryser.lean) | [Audit](../../lib/Audit/Ryser.lean) |
| `TopComb.MatchingWidth.exists_partial_representatives` | [Lean file](../../lib/TopComb/Combinatorics/MatchingWidthPartial.lean) | [Audit](../../lib/Audit/MatchingWidth.lean) |
| `TopComb.MatchingWidth.exists_disjoint_representatives` | [Lean file](../../lib/TopComb/Combinatorics/MatchingWidth.lean) | [Audit](../../lib/Audit/MatchingWidth.lean) |
| `TopComb.MatchingWidth.of_matching_card` | [Lean file](../../lib/TopComb/Combinatorics/MatchingWidthPartial.lean) | [Audit](../../lib/Audit/MatchingWidth.lean) |

## Differences from the paper

The cover number and the matching number are extended natural numbers in Lean, and the vertex set is
finite.

The Lean proof has the structure of the paper: matchings in the links of the vertices of one class,
and the deficiency form of the theorem on disjoint representatives.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Combinatorica 21 (1) (2001), 1–4 (proof of the journal article, complete)
- https://doi.org/10.1007/s004930170001 (bibliographic data)
