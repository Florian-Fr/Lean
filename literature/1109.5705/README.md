# Antichain cutsets of strongly connected posets

Stephan Foldes, Russ Woodroofe, *Antichain cutsets of strongly connected posets*, Order 30(2),
351–361 (2013).

Source: arXiv:1109.5705 — https://arxiv.org/abs/1109.5705

Formalized in this collection; the authors of the paper were not involved.

An antichain cutset of a poset is a set that meets every maximal chain in exactly one element. A
poset is strongly connected if any two maximal chains are joined by finitely many exchanges of one
element. The paper shows that distinct antichain cutsets of a strongly connected poset are disjoint,
and that the antichain cutsets are exactly the level sets if the poset is also discrete. This
extends a theorem of Rival and Zaguia on finite Boolean lattices. All numbered theorems,
propositions, lemmas and corollaries: Theorems 1, 2, 5, 6, 22 and 24, Proposition 3, Lemmas 7, 9, 11
and 15, and Corollaries 8, 10, 16, 18 and 23. The theorem on Boolean lattices, subspace lattices and
lattices of flats are included as well.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.AntichainCutsets.IsStronglyConnected.eq_or_disjoint` | proved | Two antichain cutsets of a strongly connected poset are equal or disjoint. |
| Theorem 2 | `TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading_forall_iff` | proved | A discrete strongly connected poset has a grading with values in a set of integers, and its antichain cutsets are exactly the level sets. |
| Theorem 2, all gradings | `TopComb.AntichainCutsets.IsStronglyConnected.isAntichainCutset_iff` | proved | For every grading of a strongly connected poset with values in a total order, the antichain cutsets are exactly the level sets. |
| Theorem 5 | `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.eq_or_disjoint` | proved | If any two elements of a poset lie in a strongly connected interval, two antichain cutsets are equal or disjoint. |
| Theorem 6 | `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff` | proved | If any two elements of a poset lie in a strongly connected interval, then for every grading with values in a total order the antichain cutsets are exactly the level sets. |
| Proposition 3, semimodular lattices | `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isUpperModularLattice` | proved | A semimodular lattice of locally finite height has a grading, and its antichain cutsets are exactly the level sets. |
| Proposition 3, supersolvable lattices | `TopComb.AntichainCutsets.IsSupersolvableLattice.exists_isGrading_forall_iff` | proved | A supersolvable lattice has a grading, and its antichain cutsets are exactly the level sets. |
| Proposition 3, Bruhat orders | `TopComb.AntichainCutsets.BruhatPoset.isAntichainCutset_iff` | proved | The antichain cutsets of the Bruhat order of a Coxeter group are exactly the nonempty sets of all elements of a given length. |
| Proposition 3, EL-shellable posets | `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling` | proved | In a bounded graded poset of finite height with an EL-labeling the antichain cutsets are exactly the level sets. |
| Proposition 3, shellable posets | `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isShellableFamily` | proved | In a graded shellable poset of finite height the antichain cutsets are exactly the level sets. |
| Proposition 3 and Corollary 18, Cohen–Macaulay posets | `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay` | proved | A Cohen–Macaulay poset of finite height has a grading, and its antichain cutsets are exactly the level sets. |
| Corollary 18, pairwise-locally Cohen–Macaulay posets | `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay_Icc` | proved | The same holds if any two elements of the poset lie in a Cohen–Macaulay interval of finite height. |
| Lemma 7 | `TopComb.AntichainCutsets.IsStronglyConnected.ncard_sdiff_eq` | proved | If m and n are maximal chains of a strongly connected poset, then m \ n and n \ m are finite and have the same number of elements. |
| Corollary 8 | `TopComb.AntichainCutsets.isGraded_Icc_of_isStronglyConnected` | proved | If a discrete poset is strongly connected, locally strongly connected or pairwise-locally strongly connected, then every interval is graded of finite height. |
| Lemma 9 | `TopComb.AntichainCutsets.exists_isGrading_of_isGraded_Icc` | proved | A discrete poset with graded intervals, in which any two elements have a common upper bound and a common lower bound, has a grading with values in a set of integers. |
| Corollary 10, strongly connected posets | `TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading` | proved | A discrete strongly connected poset has a grading with values in a set of integers. |
| Corollary 10, pairwise-locally strongly connected posets | `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.exists_isGrading` | proved | A discrete pairwise-locally strongly connected poset has a grading with values in a set of integers. |
| Lemma 11 | `TopComb.AntichainCutsets.isStronglyConnected_of_isConnectedPoset` | proved | A bounded poset of finite height is strongly connected if every open interval of nonzero height is connected. |
| Lemma 15 | `TopComb.AntichainCutsets.isStronglyConnected_of_isELLabeling` | proved | A bounded graded poset of finite height with an EL-labeling is strongly connected. |
| Corollary 16 | `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling_lattice` | proved | In a graded lattice of locally finite height with an EL-labeling the antichain cutsets are exactly the level sets. |
| Theorem 22 | `TopComb.AntichainCutsets.eq_or_disjoint_of_isExchangeConnected` | proved | Two exact transversals of a strongly connected hypergraph are equal or disjoint, if every vertex lies in an edge. |
| Corollary 23, shellable complexes | `TopComb.AntichainCutsets.eq_or_disjoint_of_isShellableFamily` | proved | Let every vertex of a d-uniform hypergraph lie in an edge. If the edges have a shelling, then two exact transversals are equal or disjoint. |
| Corollary 23, Cohen–Macaulay complexes | `TopComb.AntichainCutsets.eq_or_disjoint_of_isCohenMacaulay` | proved | Let every vertex of a d-uniform hypergraph lie in an edge. If the complex generated by the edges is Cohen–Macaulay, then two exact transversals are equal or disjoint. |
| Theorem 24 | `TopComb.AntichainCutsets.isHypergraphExactTransversal_iff_of_coloring` | proved | Let H be a strongly connected d-uniform hypergraph with an edge in which every vertex lies in an edge. For a coloring with d colors such that no edge contains two vertices of the same color, the exact transversals are exactly the color classes. |
| Introduction, Boolean lattices (Rival and Zaguia) | `TopComb.AntichainCutsets.isAntichainCutset_finset_iff` | proved | The antichain cutsets of the lattice of the finite subsets of any set are exactly the nonempty sets of all subsets with a given number of elements. |
| Section 3.4, subspace lattices | `TopComb.AntichainCutsets.isAntichainCutset_submodule_iff` | proved | The antichain cutsets of the lattice of subspaces of a finite-dimensional vector space over any field are exactly the nonempty sets of all subspaces of a given dimension. |
| Example 19, lattices of flats | `TopComb.AntichainCutsets.isAntichainCutset_flats_iff` | proved | The antichain cutsets of the lattice of flats of a matroid of finite rank are exactly the nonempty sets of all flats of a given rank. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AntichainCutsets.IsStronglyConnected.eq_or_disjoint` | [Lean file](../../lib/TopComb/AntichainCutsets/Basic.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading_forall_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/StronglyConnectedGradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsStronglyConnected.isAntichainCutset_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/Basic.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.eq_or_disjoint` | [Lean file](../../lib/TopComb/AntichainCutsets/Basic.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/Basic.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isUpperModularLattice` | [Lean file](../../lib/TopComb/AntichainCutsets/ConnectedIntervals.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsSupersolvableLattice.exists_isGrading_forall_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/EdgeLabelings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.BruhatPoset.isAntichainCutset_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/ShellablePosets.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling` | [Lean file](../../lib/TopComb/AntichainCutsets/EdgeLabelings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isShellableFamily` | [Lean file](../../lib/TopComb/AntichainCutsets/ShellablePosets.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay` | [Lean file](../../lib/TopComb/AntichainCutsets/ShellablePosets.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.exists_isGrading_forall_iff_of_isCohenMacaulay_Icc` | [Lean file](../../lib/TopComb/AntichainCutsets/ShellablePosets.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsStronglyConnected.ncard_sdiff_eq` | [Lean file](../../lib/TopComb/AntichainCutsets/StronglyConnectedGradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isGraded_Icc_of_isStronglyConnected` | [Lean file](../../lib/TopComb/AntichainCutsets/StronglyConnectedGradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.exists_isGrading_of_isGraded_Icc` | [Lean file](../../lib/TopComb/AntichainCutsets/Gradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsStronglyConnected.exists_isGrading` | [Lean file](../../lib/TopComb/AntichainCutsets/StronglyConnectedGradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.IsPairwiseLocallyStronglyConnected.exists_isGrading` | [Lean file](../../lib/TopComb/AntichainCutsets/StronglyConnectedGradings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isStronglyConnected_of_isConnectedPoset` | [Lean file](../../lib/TopComb/AntichainCutsets/ConnectedIntervals.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isStronglyConnected_of_isELLabeling` | [Lean file](../../lib/TopComb/AntichainCutsets/EdgeLabelings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_iff_of_isELLabeling_lattice` | [Lean file](../../lib/TopComb/AntichainCutsets/EdgeLabelings.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.eq_or_disjoint_of_isExchangeConnected` | [Lean file](../../lib/TopComb/AntichainCutsets/Hypergraphs.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.eq_or_disjoint_of_isShellableFamily` | [Lean file](../../lib/TopComb/AntichainCutsets/Hypergraphs.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.eq_or_disjoint_of_isCohenMacaulay` | [Lean file](../../lib/TopComb/AntichainCutsets/Hypergraphs.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isHypergraphExactTransversal_iff_of_coloring` | [Lean file](../../lib/TopComb/AntichainCutsets/Hypergraphs.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_finset_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/SemimodularExamples.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_submodule_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/SemimodularExamples.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |
| `TopComb.AntichainCutsets.isAntichainCutset_flats_iff` | [Lean file](../../lib/TopComb/AntichainCutsets/SemimodularExamples.lean) | [Audit](../../lib/Audit/AntichainCutsets.lean) |

## Differences from the paper

Theorem 5 is stated for distinct antichain cutsets, as Theorem 1 is in the paper. The text of
Theorem 5 does not contain the word distinct.

In Theorems 22 and 24 and Corollary 23 every vertex lies in an edge. A vertex outside all edges
could be added to any exact transversal. For the vertices 1, 2, 3 and the single edge {1, 2} the
sets {1} and {1, 3} are exact transversals.

Theorem 24 has the further condition that there is an edge. It matters only for d = 0.

Theorem 22 is proved for all hypergraphs in which neighboring edges in the sequences have a
symmetric difference with two elements. The edges need not have the same number of elements.

The EL-shellable posets in Proposition 3 are bounded, as in Lemma 15. Two disjoint chains a < b and
c < d have a grading and an EL-labeling, and {a, d} is an antichain cutset that is not a level set.

A poset is Cohen–Macaulay if the reduced homology of the links in its order complex, with
coefficients in a nontrivial commutative ring, vanishes below their dimension. The paper refers to
the literature for the definition. The existence of a grading is a part of the conclusion.

The semimodular lattices and the Bruhat orders are treated with connected open intervals and Lemma
11. The paper uses EL-labelings and shellings of the intervals.

Theorem 2 for posets without common bounds is proved with a direct construction of the grading,
without additional least and greatest elements.


## Not formalized

- Examples 4, 12, 14 and 25, among them the chessboard complexes.
- The lattice of subgroups of ℤ, the lattices of subgroups of finite supersolvable groups, and the
  partition lattices, which the paper mentions as examples in Section 3.4.
- The implications between EL-labelings, shellability and the Cohen–Macaulay property for infinite
  posets. Each class has its own proof of strong connectivity.
- A separate statement on the locally shellable lattices from the abstract. In the graded case they
  are covered by Theorem 6 and the result on shellable posets.

## Sources consulted

- arXiv:1109.5705v2 (full text)
