# Perfect matchings in r-partite r-graphs

Ron Aharoni, Agelos Georgakopoulos, Philipp Sprüssel, *Perfect matchings in r-partite r-graphs*,
European Journal of Combinatorics 30, 39–42 (2009).

Source: arXiv:0911.4008 — https://arxiv.org/abs/0911.4008

Formalized in this collection; the authors of the paper were not involved.

Let H be an r-partite r-graph whose sides have n vertices each. If for each of two sides every legal
(r - 1)-tuple that avoids the side lies in more than n/2 edges, then H has a perfect matching. This
answers a question of Kühn and Osthus. A degree condition for complementary sets of sides gives a
perfect fractional matching. Theorem 2, the statement of the abstract, both parts of Example 1, and
Theorem 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.PartiteHypergraph.exists_isPerfectMatching` | proved | For two different sides, let every legal (r - 1)-tuple that avoids the first side have degree greater than n/2, and let every legal (r - 1)-tuple that avoids the second side have degree at least n/2. Then H has a perfect matching. |
| Abstract | `TopComb.PartiteHypergraph.exists_isPerfectMatching_of_lt` | proved | If for each of two different sides every legal (r - 1)-tuple that avoids the side has degree greater than n/2, then H has a perfect matching. |
| Example 1, first part (Kühn and Osthus) | `TopComb.PartiteHypergraph.exists_degree_eq_half` | proved | If r is odd and n is even but not divisible by 4, then some H without a perfect matching has degree exactly n/2 at every legal (r - 1)-tuple. |
| Example 1, second part | `TopComb.PartiteHypergraph.exists_half_le_degree_add_one` | proved | For all r, n ≥ 1 some H without a perfect matching has degree at least n/2 - 1 at every legal (r - 1)-tuple. |
| Theorem 3 | `TopComb.PartiteHypergraph.exists_isPerfectFractionalMatching` | proved | Let a set of sides be given. If the relative degrees of the restrictions of z to this set and to its complement add up to at least 1 for every legal r-tuple z that is not an edge, then H has a perfect fractional matching. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PartiteHypergraph.exists_isPerfectMatching` | [Lean file](../../lib/TopComb/Combinatorics/PartitePerfectMatching.lean) | [Audit](../../lib/Audit/PartitePerfectMatching.lean) |
| `TopComb.PartiteHypergraph.exists_isPerfectMatching_of_lt` | [Lean file](../../lib/TopComb/Combinatorics/PartitePerfectMatching.lean) | [Audit](../../lib/Audit/PartitePerfectMatching.lean) |
| `TopComb.PartiteHypergraph.exists_degree_eq_half` | [Lean file](../../lib/TopComb/Combinatorics/PartitePerfectMatching.lean) | [Audit](../../lib/Audit/PartitePerfectMatching.lean) |
| `TopComb.PartiteHypergraph.exists_half_le_degree_add_one` | [Lean file](../../lib/TopComb/Combinatorics/PartitePerfectMatching.lean) | [Audit](../../lib/Audit/PartitePerfectMatching.lean) |
| `TopComb.PartiteHypergraph.exists_isPerfectFractionalMatching` | [Lean file](../../lib/TopComb/Combinatorics/PartiteFractionalMatching.lean) | [Audit](../../lib/Audit/PartitePerfectMatching.lean) |

## Differences from the paper

Theorem 2 is stated for any two different sides, so r ≥ 2. The paper has the first and the last
side. For r = 1 these coincide, and the condition only says that H has more than n/2 edges, which is
not sufficient, for example for n = 3 and two edges.

The conditions with n/2 are stated as inequalities between natural numbers, for example n < 2d.

A legal (r - 1)-tuple is given by a tuple of r vertices and the side that is left out.

The second part of Example 1 is proved for all r, n ≥ 1. The paper states it for the values that the
first part does not cover.

Theorem 3 includes the empty set and the set of all sides.

Theorem 2 is proved by induction in place of a counterexample with the most edges; the exchange of
edges is the one of the paper. In Theorem 3 an average over all tuples replaces the partition of the
complete multipartite hypergraph into perfect matchings.


## Not formalized

- Theorem 1 (Kühn and Osthus), which the paper cites, is not stated separately. For r ≥ 2 its
  condition implies the condition of Theorem 2.
- Theorem 4 (Aharoni, Berger and Ziv), which the paper cites.
- The conjectures, Problem 2 and the remark that its bound would be asymptotically tight.

## Sources consulted

- arXiv:0911.4008v1 (full text)
