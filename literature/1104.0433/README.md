# Clique complexes and graph powers

Michał Adamaszek, *Clique complexes and graph powers*, Israel Journal of Mathematics 196, 295–319
(2013); DOI 10.1007/s11856-012-0166-1.

Source: arXiv:1104.0433 — https://arxiv.org/abs/1104.0433

Formalized in this collection; the authors of the paper were not involved.

Computes homotopy types of clique complexes of cycle powers and studies homotopy under graph powers.
The complete sphere/bouquet dichotomy of Corollary 6.7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 6.7 (sphere case) | `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd` | proved | For 2r<n and ℓ/(2ℓ+1)<r/n<(ℓ+1)/(2ℓ+3), the realization is homotopy equivalent to S^(2ℓ+1); the rational comparisons are cross-multiplied. |
| Corollary 6.7 (bouquet case) | `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even` | proved | When r/n=ℓ/(2ℓ+1), the realization is homotopy equivalent to a bouquet of n−2r−1 spheres of dimension 2ℓ. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd` | [Lean file](../../lib/TopComb/Nerve/Circular/Clique.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even` | [Lean file](../../lib/TopComb/Nerve/Circular/Clique.lean) | [Audit](../../lib/Audit/Nerve.lean) |

## Differences from the paper

The paper assumes n≥3; Lean uses n>0 and 2r<n, and represents the cycle power as a graph on Fin n
(so includes degenerate finite cyclic graphs). The two cases use a supplied ℓ rather than
existentially specifying it.

The cycle power C_n^r is cyclePower n k on Fin n (k for r): distinct vertices are adjacent when
their cyclic distance is at most k, and cliqueComplex n k is its clique complex. The bouquet case is
a homotopy equivalence with TopCat.sphereBouquet (n − 2k − 1) (2ℓ); the sphere case is a homotopy
equivalence with the unit sphere Examples.Sphere (2ℓ+1) in ℝ^(2ℓ+2).

The library proves the corollary as Theorem 8.2 of arXiv:1410.4336 (from Theorems 8.5 and 3.6
there), not by the star clusters of the paper.


## Not formalized

- The general results on graph powers, collapses and double suspensions (including Corollary 6.6)
  are not included in this mapping.
- Proposition 2.2, Lemma 2.3 and Corollary 2.4 (powers of graphs of large girth, dismantlable graphs
  and trees), Theorems 3.1 and 3.2, Theorems 4.1 and 4.2 (every finite complex arises up to homotopy
  from clique complexes of graph powers), Theorems 5.1 and 5.2, Propositions 6.1 and 6.2 and
  Corollaries 6.4–6.6 (independence complexes of the circular complete graphs T_{n,k} and the double
  suspension steps) are not formalized.

## Sources consulted

- https://arxiv.org/pdf/1104.0433 (Corollary 6.7, p. 12 of PDF)
- https://math.huji.ac.il/~ijmath/index_pdf/196.pdf
- https://arxiv.org/abs/1104.0433v3 (statements compared: Corollary 6.7 and the list of other
  numbered results)
