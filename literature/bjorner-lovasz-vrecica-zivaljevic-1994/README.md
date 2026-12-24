# Chessboard Complexes and Matching Complexes

A. Björner, L. Lovász, S. T. Vrećica, R. T. Živaljević, *Chessboard Complexes and Matching
Complexes*, Journal of the London Mathematical Society 49(1), 25–39 (1994).

Source: doi:10.1112/jlms/49.1.25 — https://doi.org/10.1112/jlms/49.1.25

Formalized in this collection; the authors of the paper were not involved.

Connectivity, homology and related combinatorial properties of complexes of rook placements and
matchings. Theorem 1.1, connectivity of a rectangular chessboard complex, and Theorem 4.1,
connectivity of the matching complexes of complete uniform hypergraphs.

Formalization: TopComb library and catalogue.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Chessboard.isConnBelow_poly_rookPre` | proved | The polyhedron of rook placements on R×C has IsConnBelow(μ−1), i.e. (μ−2)-connected, where μ=min(\|R\|,\|C\|,⌊(\|R\|+\|C\|+1)/3⌋). |
| Theorem 1.1 (catalogue form) | `TopBounds.Chessboard.connGE_general` | proved | Same classical rectangular bound in the catalogue's signed-integer connectivity convention. |
| Theorem 1.1 (full board, integer bound) | `TopComb.connGE_sigmaCx_zero` | proved | For all N and r, the realization of Δ_{N+1,r} (sigmaCx r N 0) is (μ−2)-connected in the integer convention ConnGE, μ = min(N+1, r, ⌊(N+r+2)/3⌋); for μ = 0 the statement is empty. The catalogue form TopBounds.Chessboard.connGE_general restates it. |
| Theorem 4.1 | `TopComb.MatchingConnectivity.connGE_completeUniform` | proved | For 1 ≤ k ≤ n the complex of the nonempty families of pairwise disjoint k-subsets of an n-element set is (⌊(n+2k−3)/(2k−1)⌋−2)-connected. For k = 2 this is the bound ⌊(n+1)/3⌋−2 for the matching complex of the complete graph. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Chessboard.isConnBelow_poly_rookPre` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/Connectivity.lean) | [Audit](../../lib/Audit/Connectivity.lean) |
| `TopBounds.Chessboard.connGE_general` | [Lean file](../../catalogue/TopBounds/Chessboard.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.connGE_sigmaCx_zero` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/Connectivity.lean) | [Audit](../../lib/Audit/Connectivity.lean) |
| `TopComb.MatchingConnectivity.connGE_completeUniform` | [Lean file](../../lib/TopComb/Combinatorics/MatchingConnectivity.lean) | [Audit](../../lib/Audit/MatchingConnectivity.lean) |

## Differences from the paper

Rows and columns are finite sets rather than just intervals; μ≥1 is explicit in the library theorem.
The catalogue general statement handles the indexing of degenerate cases.

In isConnBelow_poly_rookPre the squares are identified with pairs through an equivalence ι ≃ α × β
and the complex of non-attacking rook placements rookPre e R C is taken inside any simplicial
complex containing it; IsConnBelow (μ−1) (nonempty with trivial homotopy groups in degrees < μ−1) is
(μ−2)-connectedness.


## Not formalized

- Higher-dimensional chessboards (Theorem 3.1); the paper's homology, Cohen–Macaulay and depth
  consequences beyond the connectivity theorem are not mapped.

## Sources consulted

- https://academic.oup.com/jlms/article-abstract/49/1/25/887813
- https://www.researchgate.net/publication/245653497_Chessboard_Complexes_and_Matching_Complexes
  (full text, Theorem 1.1)
- J. Shareshian, M. L. Wachs, Torsion in the matching complex and chessboard complex,
  arXiv:math/0409054, Theorem 1.1 (secondary statement of the bound)
- S. Hell, arXiv:0704.2713, Theorem 8 (secondary statement of the bound)
