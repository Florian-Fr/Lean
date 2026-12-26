# Segre and Rees products of posets, with ring-theoretic applications

Anders Björner, Volkmar Welker, *Segre and Rees products of posets, with ring-theoretic
applications*, arXiv preprint (2003).

Source: arXiv:math/0312516 — https://arxiv.org/abs/math/0312516

Formalized in this collection; the authors of the paper were not involved.

Two product constructions for partially ordered sets that preserve the Cohen–Macaulay property. The
theorems on weighted Segre products (Theorem 1) and on Rees products (Corollary 2), in the
homological and in the homotopical version.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, homology | `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct` | proved | For finite posets P and Q that are Cohen–Macaulay over a commutative ring, P pure with rank function r and g strictly increasing on Q with values among the ranks of P, the pairs with r(p) = g(q) form a Cohen–Macaulay poset. |
| Theorem 1, homotopy | `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct` | proved | The same for homotopy Cohen–Macaulay posets. |
| Theorem 1, general rank sets | `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct_of_image_eq` | proved | A form for a function on P that takes exactly the values of a given finite set on every maximal chain. |
| Corollary 2, homology | `TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct` | proved | The Rees product of two pure Cohen–Macaulay posets is Cohen–Macaulay if the second one is acyclic. |
| Corollary 2, homotopy | `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct` | proved | The Rees product of two pure homotopy Cohen–Macaulay posets is homotopy Cohen–Macaulay if the second one is contractible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct` | [Lean file](../../lib/TopComb/PosetProducts/SegreProduct.lean) | [Audit](../../lib/Audit/PosetProducts.lean) |
| `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct` | [Lean file](../../lib/TopComb/PosetProducts/SegreProduct.lean) | [Audit](../../lib/Audit/PosetProducts.lean) |
| `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct_of_image_eq` | [Lean file](../../lib/TopComb/PosetProducts/SegreProduct.lean) | [Audit](../../lib/Audit/PosetProducts.lean) |
| `TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct` | [Lean file](../../lib/TopComb/PosetProducts/ReesProduct.lean) | [Audit](../../lib/Audit/PosetProducts.lean) |
| `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct` | [Lean file](../../lib/TopComb/PosetProducts/ReesProduct.lean) | [Audit](../../lib/Audit/PosetProducts.lean) |

## Differences from the paper

The paper works over a field. Lean allows every commutative ring.

The paper defines Cohen–Macaulay posets by the homology, or the homotopy type, of open intervals.
Lean uses the links of the faces of the order complex. Both conditions agree for finite posets.

Pure posets are described by a strictly increasing function with values between 0 and the dimension.
On a pure poset of this dimension it is the rank function.


## Not formalized

- Corollaries 3 and 4: weighted Segre products and Rees products of Koszul affine semigroup rings
  are Koszul.
- Theorem 8: the generalization of Theorem 1 to simplicial complexes.

## Sources consulted

- https://arxiv.org/abs/math/0312516v1 (full text; Theorems 1 and 8, Corollaries 2, 3, 4 and 9)
