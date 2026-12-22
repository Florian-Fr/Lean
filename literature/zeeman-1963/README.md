# Seminar on Combinatorial Topology, Chapter IV. Unknotting

E. C. Zeeman, *Seminar on Combinatorial Topology, Chapter IV. Unknotting*, Institut des Hautes
Études Scientifiques, seminar notes, Chapter IV, p. IV-1 (1963).

Source: https://math.ucr.edu/~res/zeeman/Zeeman%20-%20Combinatorial%20Topology%201.pdf — https://math.ucr.edu/~res/zeeman/Zeeman%20-%20Combinatorial%20Topology%201.pdf#page=62

Formalized in this collection; the authors of the paper were not involved.

Proper PL balls and sphere pairs in codimension at least three are equivalent to standard pairs.
Theorem 9 on p. IV-1 of the 1963 seminar, both ball pairs and sphere pairs.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Seminar Ch. IV, Theorem 9 (ball pairs) | `TopComb.MW.unknotBallStmt_all'` | proved | In every finite-dimensional real normed space a proper (q,n)-ball pair with q ≥ n+3 is standard. The declaration proves UnknotBallStmt n for every n. |
| Seminar Ch. IV, Theorem 9 (sphere pairs) | `TopComb.unknotSphereStmt_of_succ` | proved | The ball statement in dimension n+1 implies the sphere statement in dimension n for q ≥ n+3. The preceding declaration discharges this premise. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MW.unknotBallStmt_all'` | [Lean file](../../lib/TopComb/MW/Main/Unknotting.lean) | [Audit](../../lib/Audit/MW.lean) |
| `TopComb.unknotSphereStmt_of_succ` | [Lean file](../../lib/TopComb/Unknot/ConeTrick.lean) | [Audit](../../lib/Audit/Unknot.lean) |

## Differences from the paper

Theorem 9 of the seminar uses a proper ball pair and models the standard pair by iterated
suspensions of a simplex. Its sphere pair is the boundary of the next ball pair. Lean uses
finite-dimensional real normed ambient spaces, cross-polytopes and the coordinate subpair. The
models agree up to PL equivalence, by taking a PL identification of the central ball with a
cross-polytope and suspending it.

UnknotBallStmt n is a statement (a Prop) proved for every n, not a hypothesis. The sphere statement
for every n is the composition of unknotSphereStmt_of_succ with unknotBallStmt_all' (n+1), which has
no separate name.


## Not formalized

- The relative ambient-isotopy form is outside this mapping.

## Sources consulted

- https://math.ucr.edu/~res/zeeman/Zeeman%20-%20Combinatorial%20Topology%201.pdf#page=62 (1963
  seminar, chapter IV, p. IV-1, definitions and Theorem 9)
- https://www.lms.ac.uk/content/unknotting-combinatorial-balls (separate article, Unknotting
  combinatorial balls, Annals of Mathematics 78 (1963), 501–526, DOI 10.2307/1970538)
