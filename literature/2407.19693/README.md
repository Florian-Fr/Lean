# Transversal numbers of simplicial polytopes, spheres, and pure complexes

Isabella Novik, Hailun Zheng, *Transversal numbers of simplicial polytopes, spheres, and pure
complexes*, SIAM J. Discrete Math., to appear (2025).

Source: arXiv:2407.19693 — https://arxiv.org/abs/2407.19693

Formalized in this collection; the authors of the paper were not involved.

A transversal of a pure simplicial complex is a set of vertices that meets every facet. The paper
bounds the smallest size of a transversal by the numbers of vertices and facets, constructs pure
complexes near this bound, and then constructs polytopes and spheres in which a transversal needs a
large share of the vertices: 2/5 for simplicial polytopes of odd dimension at least five, and 4/7,
1/2 and 6/11 for spheres of dimensions 3, 4 and 5. The formal part has the bound for pure complexes,
the first construction, and all lower bounds for polytopes and spheres. The sphere bounds are proved
with boundaries of simplicial polytopes, which is stronger than the printed statements. Theorems
3.1, 3.6 and 4.12, Definition 3.5, Lemma 5.2 and Theorems 5.5, 5.6 and 5.7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.1 | `TopComb.FacetTransversals.transversalNumber_le` | proved | A pure complex with n vertices and m facets of size d ≥ 2 has a transversal with at most n + 1 − (1/e) n m^(−1/d) vertices, for every n. |
| Theorem 3.1, stronger form | `TopComb.FacetTransversals.transversalNumber_le_sub_rpow` | proved | The bound holds with the factor 1 in place of 1/e, and for d ≥ 1. |
| Theorem 3.1, counting | `TopComb.FacetTransversals.pow_card_le_mul_pow` | proved | If there is a facet and t is the smallest size of a transversal, then n^d ≤ m (n + 1 − t)^d. |
| Theorem 3.6, even case | `TopComb.FacetTransversals.evenFacets_bounds` | proved | For facets of k pairs with equal distances at most s, the smallest size of a transversal is between n(1 − 1/(s + 1)) − ks and n − ⌊n/(s + 1)⌋. |
| Theorem 3.6, odd case | `TopComb.FacetTransversals.oddFacets_bounds` | proved | With one further vertex at distance at most s in each facet, the smallest size of a transversal is between n(1 − 2/(s + 2)) − 2ks and n − ⌊n/(s + 1)⌋. |
| Theorem 3.6, transversal in the even case | `TopComb.FacetTransversals.isTransversal_evenFacets` | proved | The numbers from 1 to n that are not multiples of s + 1 form a transversal in the even case. |
| Theorem 3.6, transversal in the odd case | `TopComb.FacetTransversals.isTransversal_oddFacets` | proved | The same set is a transversal in the odd case. |
| Theorem 3.6, size of the transversal | `TopComb.FacetTransversals.card_periodicTransversal` | proved | This set has n − ⌊n/(s + 1)⌋ elements. |
| Definition 3.5, even case | `TopComb.FacetTransversals.uniform_evenFacets` | proved | The facets in the even case are sets of 2k numbers from 1 to n. |
| Definition 3.5, odd case | `TopComb.FacetTransversals.uniform_oddFacets` | proved | The facets in the odd case are sets of 2k + 1 numbers from 1 to n. |
| Definition 3.5, vertices in the even case | `TopComb.FacetTransversals.exists_evenFacet_mem` | proved | Every number from 1 to n lies in a facet if n ≥ 2k and k, s ≥ 1. |
| Definition 3.5, vertices in the odd case | `TopComb.FacetTransversals.exists_oddFacet_mem` | proved | Every number from 1 to n lies in a facet if n ≥ 2k + 1 and k, s ≥ 1. |
| Section 2.4 | `TopComb.FacetTransversals.exists_min_transversal` | proved | The smallest size of a transversal is attained if the facets are nonempty. |
| Theorem 4.12, even dimensions | `TopComb.FacetTransversals.polytopeRatio_even` | proved | For k ≥ 2 there are simplicial 2k-polytopes with arbitrarily many vertices in which every transversal of the boundary contains a share of the vertices of at least 1/2 − ε, for every ε > 0. |
| Theorem 4.12, odd dimensions | `TopComb.FacetTransversals.polytopeRatio_odd` | proved | For k ≥ 2 the same holds for simplicial (2k + 1)-polytopes with the share 2/5. |
| Theorem 4.12, stronger bound in even dimensions | `TopComb.FacetTransversals.polytopeRatio_even_blocks` | proved | For k ≥ 2 the share 2k/(4k − 1) is attained in the same sense by simplicial 2k-polytopes. |
| Theorem 4.12, stronger bound in odd dimensions | `TopComb.FacetTransversals.polytopeRatio_odd_half` | proved | For k ≥ 2 the share 1/2 is attained in the same sense by simplicial (2k + 1)-polytopes. |
| Lemma 5.2, lower bound | `TopComb.FacetTransversals.block_lower` | proved | In blocks of 2d − 1 consecutive vertices, if every block contains a transversal vertex at an even position and every choice of k pairs of consecutive vertices from different blocks is hit, then at least (m − k + 1) d vertices are needed for m blocks. |
| Lemma 5.2, both bounds | `TopComb.FacetTransversals.replacement_bounds` | proved | For the cyclic facets outside the full blocks together with any local list that contains the alternating facet of each block, the transversal number is between (m + 1 − k) 2k and (m + 1) 2k + 4k − 1, with a final partial block allowed. |
| Theorem 5.5 | `TopComb.FacetTransversals.lambda_sphere` | proved | For n > 7 the complex Λ_n, obtained from the boundary of the cyclic 4-polytope with n vertices by replacing the facets in each full block of seven consecutive vertices by the ball L₇, is the boundary complex of a simplicial 4-polytope. |
| Theorem 5.5, limit | `TopComb.FacetTransversals.lambda_limit` | proved | The transversal ratio of Λ_n tends to 4/7. |
| Theorem 5.5, consequence | `TopComb.FacetTransversals.sphereRatio_four` | proved | τ^S₄ ≥ 4/7. |
| Theorem 5.6 | `TopComb.FacetTransversals.pi_sphere` | proved | For n > 11 the complex Π_n, obtained in the same way from the cyclic 6-polytope with blocks of eleven vertices and the ball L₁₁, is the boundary complex of a simplicial 6-polytope. |
| Theorem 5.6, limit | `TopComb.FacetTransversals.pi_limit` | proved | The transversal ratio of Π_n tends to 6/11. |
| Theorem 5.6, consequence | `TopComb.FacetTransversals.sphereRatio_six` | proved | τ^S₆ ≥ 6/11. |
| Theorem 5.7 | `TopComb.FacetTransversals.sphereRatio_five` | proved | τ^S₅ ≥ 1/2, witnessed by boundaries of simplicial 5-polytopes. |
| Section 5.2, the ball L₇ | `TopComb.FacetTransversals.seven_lower` | proved | The facets of L₇ are exactly the lower facets of seven points at the given heights over the moment curve in general position. |
| Section 5.2, the ball L₁₁ | `TopComb.FacetTransversals.eleven_lower` | proved | The same for L₁₁ with eleven points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FacetTransversals.transversalNumber_le` | [Lean file](../../lib/TopComb/FacetTransversals/General.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.transversalNumber_le_sub_rpow` | [Lean file](../../lib/TopComb/FacetTransversals/General.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.pow_card_le_mul_pow` | [Lean file](../../lib/TopComb/FacetTransversals/General.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.evenFacets_bounds` | [Lean file](../../lib/TopComb/FacetTransversals/Bounds.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.oddFacets_bounds` | [Lean file](../../lib/TopComb/FacetTransversals/Bounds.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.isTransversal_evenFacets` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.isTransversal_oddFacets` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.card_periodicTransversal` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.uniform_evenFacets` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.uniform_oddFacets` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.exists_evenFacet_mem` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.exists_oddFacet_mem` | [Lean file](../../lib/TopComb/FacetTransversals/Families.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.exists_min_transversal` | [Lean file](../../lib/TopComb/FacetTransversals/Basic.lean) | [Audit](../../lib/Audit/FacetTransversals.lean) |
| `TopComb.FacetTransversals.polytopeRatio_even` | [Lean file](../../lib/TopComb/FacetTransversals/EvenPolytopes.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.polytopeRatio_odd` | [Lean file](../../lib/TopComb/FacetTransversals/OddPolytopes.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.polytopeRatio_even_blocks` | [Lean file](../../lib/TopComb/FacetTransversals/EvenPolytopes.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.polytopeRatio_odd_half` | [Lean file](../../lib/TopComb/FacetTransversals/Profile.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.block_lower` | [Lean file](../../lib/TopComb/FacetTransversals/Counting.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.replacement_bounds` | [Lean file](../../lib/TopComb/FacetTransversals/PatchedBounds.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.lambda_sphere` | [Lean file](../../lib/TopComb/FacetTransversals/Limits.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.lambda_limit` | [Lean file](../../lib/TopComb/FacetTransversals/Limits.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.sphereRatio_four` | [Lean file](../../lib/TopComb/FacetTransversals/EvenPolytopes.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.pi_sphere` | [Lean file](../../lib/TopComb/FacetTransversals/Limits.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.pi_limit` | [Lean file](../../lib/TopComb/FacetTransversals/Limits.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.sphereRatio_six` | [Lean file](../../lib/TopComb/FacetTransversals/EvenPolytopes.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.sphereRatio_five` | [Lean file](../../lib/TopComb/FacetTransversals/Profile.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.seven_lower` | [Lean file](../../lib/TopComb/FacetTransversals/LowerLists.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |
| `TopComb.FacetTransversals.eleven_lower` | [Lean file](../../lib/TopComb/FacetTransversals/Eleven.lean) | [Audit](../../lib/Audit/FacetTransversalsCompletion.lean) |

## Differences from the paper

Theorems 3.1, 3.6, 4.12, 5.5, 5.6 and 5.7 are presented as new in the paper.

The paper proves Theorem 3.1 by deleting vertices in the largest number of facets one after the
other. The formal proof counts pairs of a facet and a vertex set of size n + 1 − t that contains it.
This gives the factor 1 in place of 1/e and no condition on n.

In Theorem 3.6 the formal proof uses the distances of consecutive vertices outside a transversal, as
in the paper. It counts them for both parities of the index, where the paper chooses one parity. The
bounds hold for all n and s, without the conditions s = o(n) and n large from Definition 3.5.

A complex is given by its vertex set and the family of its facets, as in Section 2.4. In Theorem 3.1
a vertex outside all facets is allowed.

The formal results on polytopes and spheres are stronger than printed. Theorems 5.5 and 5.6 state
that Λ_n and Π_n are PL spheres; the formal statements realize them as boundary complexes of
simplicial polytopes. The bounds τ^P₄ ≥ 4/7, τ^P₆ ≥ 6/11 and τ^P₅ ≥ 1/2 for polytopes follow, while
the paper states them for spheres and asks in Question 5.4 about related completions. Theorem 4.12
is also proved with the larger shares 2k/(4k − 1) for dimension 2k and 1/2 for dimension 2k + 1.

The formal proofs use a different geometric construction from the sewing of Section 4 and the
bistellar flips of Section 5.3. Points on a moment curve of one dimension lower are lifted to
heights; signs of divided differences decide which sets are lower facets, and strict tests survive a
small perturbation to general position. The siblings D(n, d) of the cyclic polytopes are not used.

The lower bound τ^P_d ≥ c is expressed by simplicial d-polytopes with arbitrarily many vertices
whose transversal ratio is at least c − ε, for every ε > 0, which is the limit superior of the
paper. A transversal is tested on all faces with d vertices of the boundary, which are its facets.

In Theorems 5.5 and 5.6 the formal statements require n > 7 and n > 11, so that each replaced block
is a proper interval of [1, n] as required in Section 5.1. The lists L₇ and L₁₁ are those of the
paper with labels starting at zero. A final incomplete block of the cyclic polytope is kept, and the
limits are taken over all numbers of vertices.


## Not formalized

- The siblings of the cyclic polytopes in Section 4: Definitions 4.1, 4.3 and 4.6 and Lemmas 4.2,
  4.4, 4.5 and 4.7 to 4.11.
- Lemma 5.1 on local retriangulations of PL spheres, Remark 5.3 with the ball L₈ and the ratio 9/16,
  and the bistellar flips of Section 5.3 with Definition 5.8 and Lemmas 5.9 and 5.10.
- Corollary 3.3 on Eulerian complexes, with the cited upper bound theorem of Klee (Theorem 3.2).
- The number of facets in Definition 3.5, Corollary 3.7 on its growth, and Proposition 3.8 on
  disjoint unions.
- The pseudomanifolds of Definition 3.9 with Lemma 3.10, Proposition 3.11 and Corollary 3.12.
- The background in Section 2: Theorems 2.1 and 2.2, Lemma 2.3 and Corollaries 2.4 and 2.5.

## Sources consulted

- arXiv:2407.19693v2 (full text)
