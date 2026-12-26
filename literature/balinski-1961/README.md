# On the graph structure of convex polyhedra in n-space

Michel L. Balinski, *On the graph structure of convex polyhedra in n-space*, Pacific J. Math. 11
(1961), no. 2, 431–434.

Source: https://msp.org/pjm/1961/11-2/pjm-v11-n2-p03-p.pdf — https://msp.org/pjm/1961/11-2/pjm-v11-n2-p03-p.pdf

Formalized in this collection; the authors of the paper were not involved.

The graph of a polytope of dimension n is n-connected. The theorem: the connectivity of the graph of
a polytope.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, p. 432 | `TopComb.Polytopes.isVertexConnected_graph` | proved | The graph of a nonempty polytope of dimension d has more than d vertices and stays connected after fewer than d vertices are removed. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.isVertexConnected_graph` | [Lean file](../../lib/TopComb/Polytopes/Graph.lean) | [Audit](../../lib/Audit/PolytopeGraphs.lean) |

## Differences from the paper

The paper considers a bounded polyhedron in n-space that does not lie in a hyperplane. In Lean the
polytope may lie in a space of larger dimension, and d is the dimension of its affine hull.


## Not formalized

- The corollary: any two vertices are joined by n disjoint paths. The paper derives it from the
  theorem of H. Whitney on n-connected graphs, for which it gives a proof with the max-flow min-cut
  theorem.

## Sources consulted

- https://msp.org/pjm/1961/11-2/pjm-v11-n2-p03-p.pdf (full text; the theorem on p. 432 and the
  corollary in Section 3)
