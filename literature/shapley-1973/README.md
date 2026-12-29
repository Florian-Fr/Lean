# On balanced games without side payments

Lloyd S. Shapley, *On balanced games without side payments*, Mathematical Programming (T. C. Hu and
S. M. Robinson, eds.), Academic Press, New York, 261–290 (1973).

Source: https://www.sciencedirect.com/science/article/pii/B9780123583505500129 — https://www.sciencedirect.com/science/article/pii/B9780123583505500129

Formalized in this collection; the authors of the paper were not involved.

A labeling theorem for triangulations of the simplex that generalizes Sperner’s lemma, the KKMS
covering theorem that follows from it, and a proof that every balanced game without side payments
has a nonempty core. The labeling theorem and the KKMS theorem for general weights, and the core
theorem for games in which all players together can achieve exactly the feasible vectors and those
below them.

Formalization: Paper package 1710.07722 (ColorfulKomiya).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 7.2, generalized Sperner lemma | `TopComb.Polytope.exists_mem_convexHull_image` | proved | For a triangulation of a polytope P and a map g that sends every vertex into the smallest face containing it, every point of P lies in the convex hull of the images of the vertices of some simplex. Theorem 7.2 is the case in which P is the simplex, the point is its barycenter, and g sends a vertex with label S to the point m_S(π) in the interior of the face S: a cell is π-balanced exactly if the barycenter lies in the convex hull of the points of its labels. Lean gives a simplex of any dimension; it is contained in a cell of full dimension, which then is π-balanced too. |
| Theorem 7.3, KKMS theorem, general weights π | `TopComb.Polytope.colorful_komiya` | proved | The colorful theorem for polytopes, with an arbitrary point in every face. Theorem 7.3 is the case in which P is the simplex, all colors have the same closed sets, the face S has the point m_S(π), and the target is the barycenter. |
| Theorem 7.3, KKMS theorem, with weights on all coalitions | `ColorfulKomiya.closed_kkms` | proved | The case of ordinary balance. If closed sets A_T, one for every nonempty T, satisfy the covering condition (7.2) on the standard simplex, there are a point x and nonnegative weights with sum 1 over the coalitions containing any given player, such that x lies in A_T whenever T has positive weight. |
| Theorem 7.3, KKMS theorem, balanced subfamily | `ColorfulKomiya.closed_kkms_balanced_subfamily` | proved | The coalitions of positive weight form a balanced family with a common point of the sets A_T; the family has at most as many members as there are players. |
| Theorem 3.1, a balanced game has a nonempty core | `ColorfulKomiya.core_nonempty_of_isBalancedGame` | proved | A game is given by closed comprehensive sets V(S), the closures of the open sets D(S) of the paper; V(S) depends only on the coordinates of S, each player alone has a largest payoff, and the individually rational payoffs of each coalition are bounded. If the game is balanced, some vector of V(N) cannot be improved by any coalition for all its members. This is Theorem 3.1 with the condition (2.4), that the closure of D(N) is the comprehensive hull of the feasible set F. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.exists_mem_convexHull_image` | [Lean file](../../lib/TopComb/Polytope/ColorfulKomiya.lean) | [Audit](../../lib/Audit/PolytopeKomiya.lean) |
| `TopComb.Polytope.colorful_komiya` | [Lean file](../../lib/TopComb/Polytope/ColorfulKomiya.lean) | [Audit](../../lib/Audit/PolytopeKomiya.lean) |
| `ColorfulKomiya.closed_kkms` | [Lean file](../../papers/1710.07722/ColorfulKomiya/BalancedCoalitions.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.closed_kkms_balanced_subfamily` | [Lean file](../../papers/1710.07722/ColorfulKomiya/BalancedCoalitions.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.core_nonempty_of_isBalancedGame` | [Lean file](../../papers/1710.07722/ColorfulKomiya/BalancedGames.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The paper assumes of the feasible set F only that it is closed and that D(N) lies in its
comprehensive hull F̂; it mentions the condition (2.4), closure of D(N) = F̂, but does not assume
it. Theorem 3.1 needs that F̂ is closed, which follows from (2.4). Without it the core can be empty:
for two players with D({i}) = {a : aᵢ < 0} and D(N) = {a : a₁ + a₂ < 0}, let F be the union of the
curves {(−t, 1/t) : t > 0} and {(1/t, −t) : t > 0}. The game satisfies (2.1)–(2.3) and is balanced,
and every point of F lies in D({1}) or in D({2}).

The core in Lean is a subset of V(N) = F̂. A vector of F above a vector of this core is in the core
of the paper.

Balance is stated in Lean with positive weights whose sum over the coalitions containing any given
player is one, as in (3.1); the paper allows weight zero and also gives the form with barycenters.

The bound on the number of members of the balanced family is an addition.

The Lean proof of the labeling theorem uses that a map preserving the faces of a polytope is onto,
not the path-following argument of the paper.


## Not formalized

- Theorem 7.1: for weights π in general position the number of π-balanced cells is odd.
- Theorem 8.1: every π-balanced game has a nonempty core.
- Theorem 4.1: the game of an exchange economy with production, with compact convex sets of holdings
  and productions and continuous quasi-concave utilities, is balanced.
- The path-following algorithm of Section 9 and the notation for iterated barycentric subdivisions
  of the appendix.

## Sources consulted

- L. S. Shapley, On balanced games without side payments, Technical Report P-4910, The RAND
  Corporation, September 1972, with its correction sheet of May 1973 (complete; the numbering in
  this record is that of the report)
- https://www.sciencedirect.com/science/article/pii/B9780123583505500129 (bibliographic data of the
  chapter of 1973)
