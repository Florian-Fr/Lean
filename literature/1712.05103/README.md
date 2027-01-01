# Volume optimal cycle: Tightest representative cycle of a generator on persistent homology

Ippei Obayashi, *Volume optimal cycle: Tightest representative cycle of a generator on persistent
homology*, arXiv (2017).

Source: arXiv:1712.05103 — https://arxiv.org/abs/1712.05103

Formalized in this collection; the authors of the paper were not involved.

A hole that is born and later filled in a filtration of simplicial complexes can be represented by
many cycles. The paper represents it by the boundary of a chain that fills the hole at its death and
whose other simplices appear between birth and death. Such a chain exists for every finite interval,
and its boundary can replace the given cycle in every basis of persistence cycles; a chain with the
fewest simplices gives a tight representative. For a triangulation of a region in n-dimensional
space and homology of degree n − 1 with two coefficients, the optimal chain is unique, the optimal
chains of different intervals are nested or disjoint, and all of them are computed by a merge-tree
algorithm. All numbered theorems are formalized. Sections 4 and 5: Definitions 2 and 3, Theorems 4
and 5, the linear program with all constraints from Section 4.1, Condition 6, Theorems 7, 8 and 9
and Algorithm 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4 | `TopComb.PersistentVolume.Filtration.exists_volume_of_finite_bar` | proved | Every finite interval in the barcode of a filtration that adds one simplex at a time has a persistent volume, over every field and in every degree. |
| Theorem 4, pairs of simplices | `TopComb.PersistentVolume.Filtration.Paired.exists_volume` | proved | Every pair of a birth simplex and a death simplex has a persistent volume. |
| Theorem 5 | `TopComb.PersistentVolume.Filtration.IsPersistenceBasis.replace` | proved | If one cycle in a basis of persistence cycles is replaced by the boundary of a persistent volume for the same interval, the result is again a basis of persistence cycles. |
| Theorem 5, individual cycle | `TopComb.PersistentVolume.Filtration.IsVolume.isPersistenceCycle` | proved | The boundary of a persistent volume is a persistence cycle for its interval. |
| Definition 3 | `TopComb.PersistentVolume.Filtration.Paired.exists_optimalVolume` | proved | For every finite pair there is a persistent volume with the smallest number of simplices. |
| Theorem 5, all intervals | `TopComb.PersistentVolume.Filtration.exists_optimalPersistenceBasis` | proved | There is a basis of persistence cycles in which every finite interval is represented by a volume optimal cycle. |
| Section 2.1, persistence cycles | `TopComb.PersistentVolume.Filtration.exists_persistenceBasis` | proved | Persistence cycles for all intervals exist, and their classes form a basis of the homology at each time. |
| Section 2.1, remark on (7) | `TopComb.PersistentVolume.Filtration.isPersistenceBasis_of_forall` | proved | The basis condition (7) follows from the conditions on the individual cycles. |
| Section 2.1, equation (4) | `TopComb.PersistentVolume.Filtration.IsPersistenceCycle.birth_decomposition` | proved | The cycles at the time of birth are the direct sum of the earlier cycles and the span of the persistence cycle. |
| Section 2.1, equation (6) | `TopComb.PersistentVolume.Filtration.Paired.death_decomposition` | proved | The boundaries at the time of death are the direct sum of the earlier boundaries and the span of the boundary of the death simplex. |
| Section 2.1, decomposition | `TopComb.PersistentVolume.Filtration.nonempty_intervalDecomposition` | proved | The persistent homology is a direct sum of intervals that are given by the pairs of simplices and by the unpaired birth simplices. |
| Section 2.1, pairs | `TopComb.PersistentVolume.Filtration.finite_bar_iff` | proved | The nonempty finite intervals in every such decomposition are exactly the intervals of the pairs of simplices. |
| Section 2.1, ranks | `TopComb.PersistentVolume.Filtration.rank_transition` | proved | The rank of the homology map from time s to time t is the number of intervals that contain both times. |
| Condition (12) | `TopComb.PersistentVolume.Filtration.Paired.isVolume_iff` | proved | For a pair over the same field, the conditions (10) and (11) already imply condition (12). |
| Section 4.1, linear program | `TopComb.PersistentVolume.Filtration.Paired.exists_oneNorm_minimum` | proved | Over an ordered field there is a persistent volume with the smallest sum of absolute values of the coefficients, together with a dual certificate. |
| Condition 6 | `TopComb.VolumeTree.thin_of_triangulation` | proved | If a complex maps facewise into a geometric simplicial complex of affine dimension q + 1 in a finite-dimensional real normed space, then each q-simplex lies in at most two (q + 1)-simplices. |
| Section 5, dual graph | `TopComb.VolumeTree.Thin.exists_dual` | proved | Under this condition each q-simplex has two ends among the (q + 1)-simplices and the exterior cell, with the boundary formula mod 2. |
| Section 5, incidences | `TopComb.VolumeTree.Dual.incidence` | proved | A q-simplex lies in a (q + 1)-simplex exactly if this simplex is one of its two ends. |
| Theorem 7 | `TopComb.VolumeTree.Dual.unique_volume` | proved | With coefficients in the field with two elements, every pair of a birth q-simplex and a death (q + 1)-simplex has exactly one optimal volume, if each q-simplex lies in at most two (q + 1)-simplices. |
| Theorem 7, the optimal volume | `TopComb.VolumeTree.Dual.optimal_iff` | proved | The optimal volume of a pair is the sum of the (q + 1)-simplices whose root in the merge forest, just before the birth simplex is processed, is the death simplex. |
| Theorem 8 | `TopComb.VolumeTree.Dual.laminar` | proved | The optimal volumes of two different pairs are disjoint or one is strictly contained in the other. |
| Theorem 9 (i) | `TopComb.VolumeTree.Dual.paired_iff` | proved | A birth q-simplex and a death (q + 1)-simplex form a pair exactly if Algorithm 3 adds an edge from the death simplex labeled by the birth simplex. |
| Theorem 9 (i), barcodes | `TopComb.VolumeTree.Dual.finite_bar_iff` | proved | The finite intervals of every interval decomposition of the persistent homology in degree q are exactly the intervals given by the edges of the merge tree. |
| Theorem 9 (ii) | `TopComb.VolumeTree.Dual.support_descendants` | proved | The optimal volume of a pair consists of the descendants of the death simplex in the merge tree, the death simplex included. |
| Theorem 9 (iii) | `TopComb.VolumeTree.Dual.child_iff` | proved | The optimal volume of one pair is an immediate child of that of another pair under strict inclusion exactly if the merge tree has the two consecutive edges σ_(d_i) → σ_(d_j) → σ_s with the labels b_i and b_j. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistentVolume.Filtration.exists_volume_of_finite_bar` | [Lean file](../../lib/TopComb/PersistentVolume/Barcode.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.Paired.exists_volume` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.IsPersistenceBasis.replace` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.IsVolume.isPersistenceCycle` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.Paired.exists_optimalVolume` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.exists_optimalPersistenceBasis` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.exists_persistenceBasis` | [Lean file](../../lib/TopComb/PersistentVolume/Cycles.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.isPersistenceBasis_of_forall` | [Lean file](../../lib/TopComb/PersistentVolume/Cycles.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.IsPersistenceCycle.birth_decomposition` | [Lean file](../../lib/TopComb/PersistentVolume/Cycles.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.Paired.death_decomposition` | [Lean file](../../lib/TopComb/PersistentVolume/Cycles.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.nonempty_intervalDecomposition` | [Lean file](../../lib/TopComb/PersistentVolume/Barcode.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.finite_bar_iff` | [Lean file](../../lib/TopComb/PersistentVolume/Barcode.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.rank_transition` | [Lean file](../../lib/TopComb/PersistentVolume/Rank.lean) | [Audit](../../lib/Audit/PersistentRanks.lean) |
| `TopComb.PersistentVolume.Filtration.Paired.isVolume_iff` | [Lean file](../../lib/TopComb/PersistentVolume/Volume.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.PersistentVolume.Filtration.Paired.exists_oneNorm_minimum` | [Lean file](../../lib/TopComb/PersistentVolume/LinearProgram.lean) | [Audit](../../lib/Audit/PersistentVolume.lean) |
| `TopComb.VolumeTree.thin_of_triangulation` | [Lean file](../../lib/TopComb/VolumeTree/Main.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Thin.exists_dual` | [Lean file](../../lib/TopComb/VolumeTree/Nodes.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.incidence` | [Lean file](../../lib/TopComb/VolumeTree/Main.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.unique_volume` | [Lean file](../../lib/TopComb/VolumeTree/Optimal.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.optimal_iff` | [Lean file](../../lib/TopComb/VolumeTree/Optimal.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.laminar` | [Lean file](../../lib/TopComb/VolumeTree/Trees.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.paired_iff` | [Lean file](../../lib/TopComb/VolumeTree/Pairing.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.finite_bar_iff` | [Lean file](../../lib/TopComb/VolumeTree/Main.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.support_descendants` | [Lean file](../../lib/TopComb/VolumeTree/Optimal.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |
| `TopComb.VolumeTree.Dual.child_iff` | [Lean file](../../lib/TopComb/VolumeTree/Trees.lean) | [Audit](../../lib/Audit/VolumeTree.lean) |

## Differences from the paper

Theorems 4 and 5 are new in the paper for all degrees. Section 5 builds on a thesis cited there,
which defined volume optimal cycles in degree n − 1 as the output of the merge-tree algorithm and
pointed out the tree structure. The formal proof of Theorem 4 follows the paper: a chain with
boundary equal to the cycle is divided into the simplices before and after the birth. For Theorem 5
the conditions on the individual cycles are verified, as in the paper.

In equation (4) of the paper the birth simplex generates the second summand of the cycles. In degree
at least 1 a simplex has a nonzero boundary, and the formal statement uses a cycle whose last
simplex is the birth simplex. The proofs of Theorems 4 and 5 do not use the printed form.

The formal statements show that condition (12) follows from (10) and (11) if the coefficient field
is the same as for the pairing. The paper keeps the condition and describes in Section 4.2, with
Figure 7, a filtration where its omission changes the solution. The chain (β) in this figure has a
nonzero boundary coefficient at the edge that is born at b₂, between b₁ and d₁, so it does not
satisfy (11). The threshold for (12) in Algorithm 2 is then not needed in exact arithmetic.

The index set of the filtration is an arbitrary linear order in place of the numbers 1, …, K.

Section 5 is formalized for a simplexwise filtration of an abstract complex in degree q, with
coefficients in the field with two elements, under the condition that each q-simplex lies in at most
two (q + 1)-simplices. Condition 6 asks for a triangulation of a convex set in ℝⁿ with q = n − 1;
the formal condition follows from any geometric triangulation of affine dimension q + 1, convex or
not, and passes to subcomplexes. A missing (q + 1)-simplex at a q-simplex is represented by the
exterior cell σ_∞.

The paper does not give σ_∞ an index in Algorithm 3. The formal algorithm treats it as the latest
cell, so that it is never part of a volume. The comparison of two roots then uses this order.

The paper proves Theorems 7 to 9 by Alexander duality and the merge-tree algorithm for persistent
cohomology in degree 0. The formal proof works with the boundary matrix directly: a chain of (q +
1)-simplices has zero boundary at all later q-simplices exactly if it is constant on each component
of the merge forest at that time.

Theorem 8 gives strict inclusion for two different pairs. In Theorem 9 (iii) a child is an optimal
volume that is strictly contained in another one with no optimal volume of a finite interval
strictly between them.


## Not formalized

- The theorems of the appendix on Alexander duality and on the merge-tree algorithm for persistent
  cohomology in degree 0, which the formal proof does not use.
- Section 3 on optimal cycles, the restriction to a neighborhood in Algorithm 2 and the integer
  programs.
- The running time of the merge-tree algorithm with union-find in Section 5.1, the comparison of the
  two kinds of cycles in Section 6 and the computations and software in Section 7.

## Sources consulted

- arXiv:1712.05103v1 (full text)
