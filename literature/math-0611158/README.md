# Simple homotopy types and finite spaces

Jonathan Ariel Barmak, Elias Gabriel Minian, *Simple homotopy types and finite spaces*, arXiv
preprint (2006).

Source: arXiv:math/0611158 — https://arxiv.org/abs/math/0611158

Formalized in this collection; the authors of the paper were not involved.

Simple homotopy theory of finite simplicial complexes in terms of finite topological spaces and the
removal of single points. The First Main Theorem on collapses and simple equivalence of finite
spaces and complexes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| First Main Theorem 1.1(a), simple equivalence | `TopComb.FiniteSpaces.simplyEquivalent_iff_sameSimpleHomotopyType` | proved | Two finite T₀ spaces are simply equivalent if and only if their order complexes have the same simple homotopy type. |
| First Main Theorem 1.1(a), collapses | `TopComb.FiniteSpaces.WeakCollapsesTo.collapsesTo` | proved | A collapse of finite spaces induces a collapse of the order complexes. |
| First Main Theorem 1.1(b), simple equivalence | `TopComb.FiniteSpaces.sameSimpleHomotopyType_iff_simplyEquivalent_face` | proved | Two finite simplicial complexes have the same simple homotopy type if and only if their spaces of faces are simply equivalent. |
| First Main Theorem 1.1(b), collapses | `TopComb.FiniteSpaces.weakCollapsesTo_faces_of_collapsesTo` | proved | A collapse of simplicial complexes induces a collapse of the spaces of faces. |
| Definition 3.1, weak points | `TopComb.FiniteSpaces.isWeakPoint_iff_contractibleSpace` | proved | A point is a weak point if and only if the set of the points below it or the set of the points above it is contractible. |
| Proposition 3.7 | `TopComb.FiniteSpaces.simplyEquivalent_face_orderComplex` | proved | A finite T₀ space and its barycentric subdivision are simply equivalent. |
| Section 3, homotopy equivalent spaces | `TopComb.FiniteSpaces.simplyEquivalent_of_homotopyEquiv` | proved | Homotopy equivalent finite T₀ spaces are simply equivalent. |
| Corollary 3.12 | `TopComb.FiniteSpaces.WeakCollapsesTo.faces_fullSub` | proved | A collapse of finite spaces induces a collapse of the barycentric subdivisions. |
| Example 3.3, the Wallet | `TopComb.FiniteSpaces.weakCollapsesTo_wallet` | proved | The Wallet collapses to a point. |
| Example 3.3, not contractible | `TopComb.FiniteSpaces.not_contractibleSpace_wallet` | proved | The Wallet is not contractible. |
| Theorem 4.5 (compare) | `TopComb.FiniteSpaces.simplyEquivalent_of_isDismantlable_fiber` | proved-weaker | If the preimages of the minimal open sets under a map are contractible, then the two spaces are simply equivalent. The paper shows more: the map induces a simple homotopy equivalence. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FiniteSpaces.simplyEquivalent_iff_sameSimpleHomotopyType` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.WeakCollapsesTo.collapsesTo` | [Lean file](../../lib/TopComb/FiniteSpaces/WeakPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.sameSimpleHomotopyType_iff_simplyEquivalent_face` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.weakCollapsesTo_faces_of_collapsesTo` | [Lean file](../../lib/TopComb/FiniteSpaces/WeakPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.isWeakPoint_iff_contractibleSpace` | [Lean file](../../lib/TopComb/FiniteSpaces/WeakPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.simplyEquivalent_face_orderComplex` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.simplyEquivalent_of_homotopyEquiv` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.WeakCollapsesTo.faces_fullSub` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.weakCollapsesTo_wallet` | [Lean file](../../lib/TopComb/FiniteSpaces/Examples.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.not_contractibleSpace_wallet` | [Lean file](../../lib/TopComb/FiniteSpaces/Examples.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.simplyEquivalent_of_isDismantlable_fiber` | [Lean file](../../lib/TopComb/FiniteSpaces/SimpleTypes.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |

## Differences from the paper

In Lean a sequence of simple equivalences may also contain isomorphisms of posets.


## Not formalized

- Second Main Theorem 1.2: the maps between finite spaces that induce simple homotopy equivalences
  are those of the class generated by distinguished maps.
- Corollary 3.11 on spaces whose fundamental group has a trivial Whitehead group.
- Theorems 4.1 and 4.5 for the induced maps.

## Sources consulted

- https://arxiv.org/abs/math/0611158v2 (full text; First Main Theorem 1.1 and 3.9, Second Main
  Theorem 1.2 and 4.15, Definition 3.4, Proposition 3.7, Corollaries 3.10–3.12, Theorem 4.5)
