# The mapping index through the lens of the cross-index

Vuong Bui, Hamid Reza Daneshpajouh, Roman Karasev, *The mapping index through the lens of the
cross-index*, preprint (2026).

Source: arXiv:2605.12909 — https://arxiv.org/abs/2605.12909

Formalized in this collection; the authors of the paper were not involved.

The cross-index of a poset with an action of a group G is the least n for which there is an
equivariant order-preserving map to the poset Q_n G of n + 1 levels, each a copy of G. It bounds the
simplicial index and the topological index of the order complex from above. The paper studies
whether the cross-index, like the topological index, is subadditive on unions. For face posets of
simplicial complexes and for G of order two it is, with the classical bound xind A + xind B + 1. For
larger groups the best bound is xind A + 2(xind B + 1), and the union of two posets of cross-index
zero can have cross-index two. As consequences, the cross-index equals the simplicial index of the
order complex for G of order two and is at most twice it in general, and the cross-index and the
topological index can differ by an arbitrarily large amount. Theorems 1.3, 1.4, 1.6, 2.10, 3.14,
3.15 and 3.18, Corollary 2.6, Propositions 2.3, 2.4, 2.5, 2.7, 2.11, 3.2 and 3.8, Lemmas 3.4, 3.5,
3.11 and 3.16, Example 3.17, Remarks 3.19 and 3.20, and the inequalities (2.1)–(2.4). Theorem 1.6
and Proposition 3.8 are proved for finite groups G.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.CrossIndexG.xind_face_union_le` | proved | If a simplicial complex X with an action of G is the union of invariant subcomplexes K and L, then the cross-index of its face poset is at most xind F(K) + xind F(L) + 1. |
| Theorem 1.3, empty parts | `TopComb.CrossIndexG.succ_xind_face_union_le` | proved | The same bound in the shifted form, in which the empty poset has cross-index −1. |
| Theorem 1.4 (a) | `TopComb.CrossIndexG.xind_union_le` | proved | If a G-poset P is the union of invariant subposets A and B, then xind P ≤ xind A + 2(xind B + 1). |
| Theorem 1.4 (a), empty parts | `TopComb.CrossIndexG.succ_xind_union_le` | proved | The same bound in the shifted form, in which the empty poset has cross-index −1. |
| Theorem 1.4 (b) | `TopComb.CrossIndexG.xind_union_le_of_card_two` | proved | If G has two elements and P is the union of invariant subposets A and B, then xind P ≤ xind A + xind B + 1. |
| Theorem 1.4 (b), empty parts | `TopComb.CrossIndexG.succ_xind_union_le_of_card_two` | proved | The same bound in the shifted form. |
| Theorem 1.6 | `TopComb.CrossIndexG.exists_xind_eq_gIndex_eq` | proved-weaker | For every finite nontrivial group G and every n ≥ 1 there is a finite free G-poset Q with xind Q = 3n − 1 whose order complex has topological index 2n − 1. |
| Corollary 2.6 (a) | `TopComb.CrossIndexG.xind_eq_sind_of_card_two` | proved | If G has two elements, the cross-index of P equals the simplicial index of its order complex. |
| Corollary 2.6 (b) | `TopComb.CrossIndexG.sind_bounds` | proved | If xind P = a and the simplicial index of the order complex is s, then ⌈a/2⌉ ≤ s ≤ a. |
| Corollary 2.6, infinite values | `TopComb.CrossIndexG.sind_eq_top_iff` | proved | The simplicial index of the order complex is infinite exactly when the cross-index is. |
| Inequality (2.1) | `TopComb.CrossIndexG.sind_orderComplex_le_xind` | proved | The simplicial index of the order complex is at most the cross-index. |
| Inequality (2.2) | `TopComb.CrossIndexG.gIndex_le_sind` | proved | The topological index of the realization of a complex is at most its simplicial index. |
| Inequality (2.3) | `TopComb.CrossIndexG.gIndex_orderComplex_le_xind` | proved | The topological index of the order complex is at most the cross-index. |
| Inequality (2.4) | `TopComb.CrossIndexG.xind_face_le_sind` | proved | The cross-index of the face poset of a complex is at most its simplicial index. |
| Proposition 2.3 | `TopComb.CrossIndexG.sind_graphTimes_eq` | proved | For a finite graph K, the simplicial index of K × G is χ(K) − 1. |
| Proposition 2.3, face posets | `TopComb.CrossIndexG.xind_face_graphTimes_le_one` | proved | The face poset of K × G has cross-index at most 1. |
| Proposition 2.3, gap | `TopComb.CrossIndexG.exists_sind_eq_xind_face_le_one` | proved | For every n there is a free G-complex of simplicial index n whose face poset has cross-index at most 1. |
| Proposition 2.4 | `TopComb.CrossIndexG.sind_orderComplex_le_iff_partition` | proved | The simplicial index of the order complex is at most m exactly when P is the union of m + 1 invariant parts of cross-index at most 0. |
| Proposition 2.5 | `TopComb.CrossIndexG.xind_le_iff_exists_isXPartition` | proved | The cross-index of P is at most m exactly when P has an invariant partition into m + 1 parts such that no element of a part lies above an element of a later part. |
| Proposition 2.7 | `TopComb.CrossIndexG.xind_le_krullDim` | proved | The cross-index of a free G-poset is at most its height. |
| Theorem 2.10 | `TopComb.CrossIndexG.xind_eq_iSup_finite` | proved | For finite G, the cross-index of a free G-poset is the supremum of the cross-indices of its finite invariant subposets. |
| Proposition 2.11 | `TopComb.CrossIndexG.xind_Qn` | proved | For nontrivial G, the cross-index of Q_n G is n. |
| Proposition 3.2 | `TopComb.CrossIndexG.xind_lexSum` | proved | For nontrivial G and nonempty P and Q, the cross-index of the join P * Q is xind P + xind Q + 1. |
| Proposition 3.2, empty parts | `TopComb.CrossIndexG.succ_xind_lexSum` | proved | The same formula in the shifted form, in which the empty poset has cross-index −1. |
| Lemma 3.4 | `TopComb.CrossIndexG.PG.xind_eq_two` | proved | The poset P_G of Example 3.3 has cross-index 2. |
| Lemma 3.5 | `TopComb.CrossIndexG.PG.gIndex_orderComplex_eq_one` | proved | The order complex of P_G has topological index 1. |
| Proposition 3.8 | `TopComb.CrossIndexG.xind_lexSum_Qn_eq_and_gIndex_eq` | proved-weaker | For a finite nontrivial group G and 2 ≤ m < n, if a finite G-poset P with connected order complex has xind P = n − m + 1 and topological index 1, then P * Q_{m−2} G has cross-index n and topological index m. |
| Lemma 3.11 | `TopComb.CrossIndexG.xind_le_of_downClosed` | proved | If P is the union of invariant subposets A and B and A is downward closed, then xind P ≤ xind A + xind B + 1. |
| Theorem 3.14 | `TopComb.CrossIndexG.mu_le_two` | proved | The union of two invariant subposets of cross-index 0 has cross-index at most 2. |
| Theorem 3.15 | `TopComb.CrossIndexG.mu_eq_one` | proved | If G has two elements, the union of two invariant subposets of cross-index 0 has cross-index at most 1, and the bound is attained. |
| Lemma 3.16 | `TopComb.CrossIndexG.exists_levels` | proved | Every G-poset of cross-index k has an invariant partition into levels A_0, …, A_k of cross-index at most 0 such that no element of a level lies above an element of a later level and every element of A_i with i ≥ 1 lies above some element of A_{i−1}. |
| Example 3.17 | `TopComb.CrossIndexG.xind_Qn_eq_lower_add_upper` | proved | Q_n G is the union of a copy of Q_m G and a copy of Q_{n−m−1} G, so the bound of Theorem 1.4 (b) is attained. |
| Theorem 3.18 | `TopComb.CrossIndexG.mu_eq_two` | proved | If G has at least three elements, then the largest cross-index of a union of two invariant subposets of cross-index 0 is 2. |
| Theorem 3.18, sharpness | `TopComb.CrossIndexG.exists_sharp_union` | proved | If G has at least three elements, then for all m ≥ n there is a free G-poset Q that is the union of invariant subposets Q_1 and Q_2 with xind Q_1 = m, xind Q_2 = n and xind Q = m + 2(n + 1). |
| Theorem 3.18, the example | `TopComb.CrossIndexG.UEx.xind_eq_two` | proved | The poset of the proof of Theorem 3.18 has cross-index 2, and its two parts have cross-index 0. |
| Remark 3.19 | `TopComb.CrossIndexG.UEx.gIndex_orderComplex_eq_one` | proved | The order complex of the poset of Theorem 3.18 has topological index 1. |
| Remark 3.20 | `TopComb.CrossIndexG.UEx.sind_orderComplex_eq_one` | proved | The order complex of the poset of Theorem 3.18 has simplicial index 1. |
| Remark 3.20, gap | `TopComb.CrossIndexG.exists_xind_eq_sind_le` | proved | If G has at least three elements, then for every n ≥ 1 there is a free G-poset of cross-index 3n − 1 whose order complex has simplicial index at most 2n − 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CrossIndexG.xind_face_union_le` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialUnions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.succ_xind_face_union_le` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialUnions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.xind_union_le` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.succ_xind_union_le` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.xind_union_le_of_card_two` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.succ_xind_union_le_of_card_two` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.exists_xind_eq_gIndex_eq` | [Lean file](../../lib/TopComb/CrossIndexG/LargeGap.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_eq_sind_of_card_two` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialUnions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.sind_bounds` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialUnions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.sind_eq_top_iff` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialUnions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.sind_orderComplex_le_xind` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialComparison.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.gIndex_le_sind` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialIndex.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.gIndex_orderComplex_le_xind` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialComparison.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_face_le_sind` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialComparison.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.sind_graphTimes_eq` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialPartition.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_face_graphTimes_le_one` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialPartition.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.exists_sind_eq_xind_face_le_one` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialPartition.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.sind_orderComplex_le_iff_partition` | [Lean file](../../lib/TopComb/CrossIndexG/SimplicialPartition.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_le_iff_exists_isXPartition` | [Lean file](../../lib/TopComb/CrossIndexG/Levels.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.xind_le_krullDim` | [Lean file](../../lib/TopComb/CrossIndexG/Bounds.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.xind_eq_iSup_finite` | [Lean file](../../lib/TopComb/CrossIndexG/Bounds.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.xind_Qn` | [Lean file](../../lib/TopComb/CrossIndexG/Bounds.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.xind_lexSum` | [Lean file](../../lib/TopComb/CrossIndexG/Join.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.succ_xind_lexSum` | [Lean file](../../lib/TopComb/CrossIndexG/Join.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.PG.xind_eq_two` | [Lean file](../../lib/TopComb/CrossIndexG/ExamplePG.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.PG.gIndex_orderComplex_eq_one` | [Lean file](../../lib/TopComb/CrossIndexG/ExamplePGIndex.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_lexSum_Qn_eq_and_gIndex_eq` | [Lean file](../../lib/TopComb/CrossIndexG/LargeGap.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.xind_le_of_downClosed` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.mu_le_two` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.mu_eq_one` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.exists_levels` | [Lean file](../../lib/TopComb/CrossIndexG/Levels.lean) | [Audit](../../lib/Audit/CrossIndexGA.lean) |
| `TopComb.CrossIndexG.xind_Qn_eq_lower_add_upper` | [Lean file](../../lib/TopComb/CrossIndexG/Unions.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.mu_eq_two` | [Lean file](../../lib/TopComb/CrossIndexG/UnionExample.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.exists_sharp_union` | [Lean file](../../lib/TopComb/CrossIndexG/UnionSharp.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.UEx.xind_eq_two` | [Lean file](../../lib/TopComb/CrossIndexG/UnionExample.lean) | [Audit](../../lib/Audit/CrossIndexGB.lean) |
| `TopComb.CrossIndexG.UEx.gIndex_orderComplex_eq_one` | [Lean file](../../lib/TopComb/CrossIndexG/LargeGap.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.UEx.sind_orderComplex_eq_one` | [Lean file](../../lib/TopComb/CrossIndexG/LargeGap.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |
| `TopComb.CrossIndexG.exists_xind_eq_sind_le` | [Lean file](../../lib/TopComb/CrossIndexG/LargeGap.lean) | [Audit](../../lib/Audit/CrossIndexGC.lean) |

## Differences from the paper

Theorem 1.6 and Proposition 3.8 are proved for finite groups G, and Proposition 3.8 for finite
posets P. The proofs use that E_m G has topological index m, which holds for finite G. For G = ℤ the
two statements do not hold as printed: by the map of Remark 3.9, every free ℤ-poset has topological
index at most 1, while Theorem 1.6 with n ≥ 2 asks for index 2n − 1 ≥ 3. The finite case appears to
be the intended reading.

Theorem 1.4 (a) is proved for every group, Theorem 1.4 (b) and Theorem 3.15 for every group with two
elements, Corollary 2.6 (b) for every group, and Theorem 1.3, Lemma 3.11 and Theorem 1.4 without
freeness.

For Theorem 1.4 (a) with xind B = 0 the formal proof builds the map to Q_{k+2} G directly, with the
levels of A shifted by one between a bottom and a top level for B; the induction in the printed
proof places the levels of A from value 2 and reaches value xind A + 3 in this step.

The cross-index takes values in the integers extended by −1 for the empty poset and by ∞ for posets
without such a map. Propositions 3.2 and 2.11 assume that G is nontrivial, the standing assumption
of the paper. Theorem 1.3, Theorem 1.4 and Proposition 3.2 are stated for nonempty parts and, in a
shifted form, for all parts.

The height in Proposition 2.7 is the Krull dimension, so that P need not be finite. The quantity
μ(G) is the supremum over posets in the universe of G.

Lemma 3.5 is proved through the bound 1 for the cross-index of the face poset of the order complex,
in place of collapses of free edges. The lower bounds in Proposition 3.8 and Theorem 1.6 use the
theorem of Dold and the connectivity of joins of order complexes. Lemma 3.16 is proved by one
construction of chains in place of successive moves.

In the proofs of Proposition 2.11 and Lemma 3.4 the values are read as 0, …, n, and P in Example 3.3
and Lemma 3.5 as P_G.


## Not formalized

- Proposition 2.2 of Bui and Daneshpajouh, cited, and the combinatorial proof of Corollary 2.8 that
  uses it; Corollary 2.8 itself is in the library as part of the formalization of the book of
  Matoušek.
- Remark 3.9 on free groups, Corollary 3.12 of Schwarz on unions of subcomplexes, the questions and
  Section 4.

## Sources consulted

- arXiv:2605.12909v1 (full text)
