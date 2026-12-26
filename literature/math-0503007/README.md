# Shellability of noncrossing partition lattices

Christos A. Athanasiadis, Thomas Brady, Colum Watt, *Shellability of noncrossing partition
lattices*, arXiv preprint (2005).

Source: arXiv:math/0503007 — https://arxiv.org/abs/math/0503007

Formalized in this collection; the authors of the paper were not involved.

The lattice of noncrossing partitions of every finite real reflection group is EL-shellable, with a
proof that does not use the classification. The theorem on EL-shellability (Theorem 1.1) with its
topological consequences, for every Coxeter element.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorems 1.1 and 4.2 | `TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel` | proved | The labeling of the covering relations by the reflections, ordered by the root sequence of the Coxeter element, is an EL-labeling. |
| Theorem 1.1, shellability | `TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex` | proved | The order complex of the proper part is shellable, for every Coxeter element of a finite reflection group. |
| Theorem 1.1, abstract Coxeter groups | `TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex` | proved | The same for the absolute order of a finite Coxeter system and the product of its simple reflections in any order. |
| Consequence in the introduction, homotopy type | `TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge` | proved | The proper part is homotopy equivalent to a wedge of spheres of dimension r − 2, where r is the rank. The number of the spheres is the absolute value of the Möbius number. |
| Consequence in the introduction, Cohen–Macaulay property | `TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex` | proved | The proper part is homotopy Cohen–Macaulay. |
| Lattice property (cited) | `TopComb.CoxeterCatalan.IsCoxeterElement.lattice` | proved | The noncrossing partitions form a lattice. The paper cites this from T. Brady and C. Watt. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel` | [Lean file](../../lib/TopComb/CoxeterCatalan/Shelling.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/Shelling.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/AbsolutePoset.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge` | [Lean file](../../lib/TopComb/CoxeterCatalan/Shelling.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/Shelling.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsCoxeterElement.lattice` | [Lean file](../../lib/TopComb/CoxeterCatalan/Lattice.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |

## Differences from the paper

The paper takes a Coxeter element whose simple roots are listed in two orthogonal blocks. Lean
allows every order of the simple roots.

The labels are the positions in the root sequence of the simple roots.


## Not formalized

- Theorem 3.5(ii): the natural labeling of a crystallographic group is an EL-labeling for every
  reflection order that is compatible with the Coxeter element.
- Corollary 3.12: explicit labelings for the types A, B and D.
- Corollary 4.3: the Möbius function as a number of falling chains.

## Sources consulted

- https://arxiv.org/abs/math/0503007v1 (full text; Theorems 1.1, 3.5, 4.1 and 4.2, Corollaries 3.12
  and 4.3)
