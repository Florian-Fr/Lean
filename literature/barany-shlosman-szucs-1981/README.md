# On a Topological Generalization of a Theorem of Tverberg

I. Bárány, S. B. Shlosman, A. Szűcs, *On a Topological Generalization of a Theorem of Tverberg*,
Journal of the London Mathematical Society s2-23(1), 158–164 (1981).

Source: doi:10.1112/jlms/s2-23.1.158 — https://doi.org/10.1112/jlms/s2-23.1.158

Formalized in this collection; the authors of the paper were not involved.

Topological Tverberg for prime multiplicities, using connectivity of the deleted Cartesian product.
Main unnumbered theorem and deleted product connectivity lemma.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (p. 158) | `TopComb.topological_tverberg` | proved | For prime-power r and any natural d, a continuous map of the simplex of dimension (r−1)(d+1) has r nonempty pairwise disjoint faces whose images meet. Includes printed prime p and d≥1. |
| Theorem (p. 158), as in Matoušek, Theorem 6.4.2 | `UsingBorsukUlam.theorem_6_4_2` | proved | For p prime, d ≥ 1 and N = (d+1)(p−1), every map continuous on Δ_N has p nonempty, pairwise disjoint faces whose images meet: the printed range. |
| Lemma 1 | `TopComb.DeletedProduct.connGE_DP` | proved | For finite vertex/color sets V,C with \|C\|≤\|V\|, deleted product DP(V,C) has connectivity ≥\|V\|−\|C\|−1 = N−p for \|V\|=N+1, \|C\|=p. Strengthens the printed vanishing homotopy group range. |
| Lemma 1 (catalogue statement) | `TopBounds.DeletedProduct.connGE` | proved | For r ≤ N+1, the r-fold deleted product (Δ_N)^{×r}_Δ (r-tuples of points of Δ_N with pairwise disjoint supports) is (N−r)-connected (ConnGE); the paper has r = p prime and N ≥ p+1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.topological_tverberg` | [Lean file](../../lib/TopComb/Tverberg/Tverberg.lean) | [Audit](../../lib/Audit/Tverberg.lean) |
| `UsingBorsukUlam.theorem_6_4_2` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter6.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter6.lean) |
| `TopComb.DeletedProduct.connGE_DP` | [Lean file](../../lib/TopComb/Connectivity/DeletedProduct.lean) | [Audit](../../lib/Audit/Connectivity.lean) |
| `TopBounds.DeletedProduct.connGE` | [Lean file](../../catalogue/TopBounds/DeletedProduct.lean) | [Audit](../../catalogue/Audit.lean) |

## Differences from the paper

Theorem allows prime powers rather than only primes and also d=0. Lemma 1 is expressed with ConnGE
and includes more low-dimensional cases.

The library proves the theorem through Özaydin's theorem for prime powers (no 𝔖_r-equivariant map
from the deleted join to the sphere of W_r^{⊕(d+1)}), proved from Volovikov's lemma, not through the
paper's deleted-product argument.


## Not formalized

- The special CW-complex argument (Statements A′, B′) and degree lemma (Lemma 2) are not separately
  mapped.
- The dimension of the deleted product is not stated.

## Sources consulted

- https://users.renyi.hu/~barany/cikkek/5.pdf (unnumbered THEOREM p. 158 and Lemma 1 p. 160; Lemma 2
  p. 163)
- https://academic.oup.com/jlms/article-abstract/s2-23/1/158/928451
- J. Matoušek, Using the Borsuk–Ulam Theorem, Theorem 6.4.2 (attributed to this paper)
- catalogue/data/entries/deleted-product.sym.conn.yaml (Lemma 1, p. 160, recorded as checked)
