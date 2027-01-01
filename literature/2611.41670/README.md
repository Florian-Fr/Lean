# Tverberg graphs beyond prime powers

Matija Blagojević, Pavle V. M. Blagojević, *Tverberg graphs beyond prime powers*, preprint (2026).

Source: arXiv:2611.41670 — https://arxiv.org/abs/2611.41670

Formalized in this collection; the authors of the paper were not involved.

A graph H on the vertices of the simplex Δ_n is a Tverberg graph if every map Δ_n → ℝ^d has a
Tverberg partition into r faces that covers all vertices and separates the two ends of every edge of
H. For every r ≥ 3 and n ≥ (d + 1)(r − 1) the paper shows that many graphs are Tverberg graphs for
affine maps without additional vertices, for instance forests of maximum degree at most b(r)/2,
where b(r) is the largest prime power dividing r. For graphs whose blocks are chordal graphs or
cycles the number of additional vertices is bounded by deficits of the components; for prime powers
the results hold for continuous maps and confirm a conjecture of Engström for this class. A local
criterion of Engström is extended to all r. The tools are a refined G-box criterion and bounds on
the connectivity of list colouring complexes. Theorems 1.2, 1.5, 1.7, 2.1, 2.3, 2.6, 3.3 and 3.10,
Corollaries 1.3, 1.4 and 1.6, the lemmas and propositions of Sections 2 and 3, the examples after
Corollary 1.4 and Theorem 1.7, and the column of Theorem 1.5 in Table 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit` | proved | For r ≥ 2, d ≥ 1 and a graph H whose blocks are chordal graphs or cycles, with degrees at most r − 1, H is a Tverberg graph for affine maps Δ_n → ℝ^d if n ≥ N + max{ε_r(H), ε_{b(r)}(H) − 1}. |
| Theorem 1.2, every prime power divisor | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow` | proved | The same with any prime power q dividing r in place of b(r). |
| Corollary 1.3 | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent` | proved | For r ≥ 3 and n ≥ N, a graph whose components are graphs of the class 𝓑 with maximum degree at most (b(r) − 1)/2, trees of maximum degree at most b(r)/2, or stars K_{1,k} with k ≤ b(r) − 2, is a Tverberg graph for affine maps. |
| Corollary 1.4 | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition` | proved | Under the two sum conditions on the colour classes, every affine map has a Tverberg partition into rainbow faces. |
| Corollary 1.4, covering all vertices | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem` | proved | If moreover every colour class has at most r elements, the faces cover all vertices. |
| Corollary 1.4, continuous maps | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_continuousOn` | proved | For a prime power r the same for continuous maps, under the first sum condition, which implies the second when r is a prime power. |
| Corollary 1.4, continuous maps, covering | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem_of_continuousOn` | proved | The covering form for continuous maps. |
| After Corollary 1.4, small colour classes | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_two_mul_card_le` | proved | Colour classes with at most (b(r) + 1)/2 elements. |
| After Corollary 1.4, the theorem of Živaljević and Vrećica | `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_le_card` | proved | d + 1 colour classes with at least 2q − 1 elements each, for a prime power q. |
| Theorem 1.5 | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_small_primePow` | proved | For a prime power q dividing r with r ≥ (d + 2)q, n ≥ N + max{ε_r(H), ε_q(H) − 2, ε_{q, r−dq}(H) − 1} suffices. |
| Table 3, column of Theorem 1.5 | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_completeGraph_of_mem_table` | proved | The complete graphs of Table 3 are Tverberg graphs for affine maps with n = N. |
| Corollary 1.6 | `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit` | proved | For a prime power q and n ≥ N + ε_q(H), H is a Tverberg graph for continuous maps. |
| Corollary 1.6, second statement | `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent` | proved | The components of Corollary 1.3, with b(r) replaced by q ≥ 3, for continuous maps. |
| Theorem 1.7 | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_local` | proved | A graph with \|N²(v)\| + 2\|N(v)\| < b(r) for every vertex is a Tverberg graph for affine maps. |
| Theorem 1.7, prime powers | `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_local` | proved | For a prime power r the same for continuous maps. |
| After Theorem 1.7, bounded degree | `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_degree_le` | proved | Graphs with Δ(Δ + 1) < b(r). |
| After Theorem 1.7, K_{3,3} | `TopComb.TverbergGraphs.isTverbergGraph_completeBipartiteGraph` | proved | K_{3,3} for b(r) ≥ 9. |
| After Theorem 1.7, the 3-cube | `TopComb.TverbergGraphs.isTverbergGraph_cubeGraph` | proved | The graph of the 3-cube for b(r) ≥ 10. |
| After Theorem 1.7, the Petersen graph | `TopComb.TverbergGraphs.isTverbergGraph_petersenGraph` | proved | The Petersen graph for b(r) ≥ 13. |
| Section 1, the class 𝓑 | `TopComb.TverbergGraphs.isBlockChordalOrCycle_iff` | proved | Graphs whose blocks are chordal graphs or cycles. |
| Theorem 2.1 | `TopComb.TverbergCounts.exists_disjoint_faces_of_boxes` | proved | The G-box criterion of arXiv:2610.32086, Theorem 3.6. |
| Lemma 2.2 | `TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq` | proved | If p^α divides r, a subgroup of 𝔖_r isomorphic to (ℤ/p)^α all of whose orbits have p^α elements. |
| Lemma 2.2, orbit sizes | `TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower` | proved | Every elementary abelian subgroup of 𝔖_r has an orbit with at most b(r) elements. |
| Theorem 2.3 | `TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata` | proved | The refined G-box criterion: under (A) L homologically (N − 1)-connected, (B) L[U] connected and homologically (N − 3)-connected for every G-box U ≠ V, and (C) L[U] homologically (N − 2)-connected for every G-box U whose stratum is nonempty and closed, L contains a Tverberg face of every affine map. The hypothesis that G has at least two orbits is not needed. |
| Theorem 2.3, label sets | `TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata` | proved | The same for actions on finite sets of labels. |
| Theorem 2.3, injectivity over the strata | `TopComb.BoxCriterion.injective_borelPullback_of_paths` | proved | The injectivity in degree N − 1 that replaces the Leray spectral sequence. |
| Theorem 2.3, relative fibres | `TopComb.Cech.eq_zero_of_restrict_fibres` | proved | A relative Čech class that vanishes on every fibre vanishes. |
| Lemma 2.4 | `TopComb.TverbergGraphs.isClosed_stratum_iff` | proved | A criterion for closed strata. |
| Lemma 2.4, boxes | `TopComb.TverbergGraphs.isBox_of_stratum_nonempty` | proved | Sets with nonempty strata are G-boxes. |
| Lemma 2.5 | `TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty` | proved | An affine function that is nonpositive on prescribed sets, without the hypothesis m ≥ 2. |
| Theorem 2.6 | `TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum` | proved | For G = 𝔽_p^α acting by translation on 𝔽_p^α × [k], k = r/q, and an affine map whose vertex images span ℝ^d, if the stratum of U is nonempty and closed, every column of U is a union of at least k − d orbits. |
| Theorem 2.6, every group | `TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard` | proved | The count of orbits for every group acting on the labels. |
| Section 3, (D1) | `TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link` | proved | Connectivity from the deletion and the link. |
| Section 3, (D2) | `TopComb.TverbergGraphs.isAcyclicBelow_erase` | proved | Connectivity of the deletion from the complex and the link. |
| Lemma 3.1 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones` | proved | List colouring complexes and cones. |
| Lemma 3.2 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain` | proved | List colouring complexes along chains. |
| Theorem 3.3 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle` | proved | Connectivity of list colouring complexes of graphs in 𝓑. |
| Theorem 3.3, degrees | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt` | proved | The bound in terms of degrees. |
| Proposition 3.4 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph` | proved | Stars. |
| Lemma 3.5 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition` | proved | Lists that are unions of parts. |
| Proposition 3.6 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top` | proved | Complete graphs. |
| Proposition 3.7 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit` | proved | The connectivity bound by the deficit ε_b(H). |
| Proposition 3.7, lists with at least m elements | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard` | proved | The bound by ε_{b,m}(H). |
| Lemma 3.8 | `TopComb.IndCx.isAcyclicBelow_of_clique_nbhd` | proved | Independence complexes and clique neighbourhoods. |
| Lemma 3.9 | `TopComb.TverbergGraphs.exists_mem_forall_notMem_squid` | proved | A vertex outside all squids. |
| Theorem 3.10 | `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_local` | proved | Connectivity of list colouring complexes under the local condition. |
| Theorem 3.10, squids | `TopComb.TverbergGraphs.isAcyclicBelow_fullSub_compl_squids` | proved | The complement of squids. |
| Section 4, the limit argument | `TopComb.TverbergGraphs.exists_isTverbergFace_of_affineSpan_eq_top` | proved | From affine maps whose image spans ℝ^d to all affine maps. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit` | [Lean file](../../lib/TopComb/TverbergGraphs/MainTheorem.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow` | [Lean file](../../lib/TopComb/TverbergGraphs/MainTheorem.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent` | [Lean file](../../lib/TopComb/TverbergGraphs/SmallComponents.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_continuousOn` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_forall_mem_of_continuousOn` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_two_mul_card_le` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.exists_rainbow_tverbergPartition_of_le_card` | [Lean file](../../lib/TopComb/TverbergGraphs/RainbowPartitions.lean) | [Audit](../../lib/Audit/TverbergRainbowPartitions.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_small_primePow` | [Lean file](../../lib/TopComb/TverbergGraphs/SmallPrimePowers.lean) | [Audit](../../lib/Audit/TverbergGraphSmallPrimePowers.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_completeGraph_of_mem_table` | [Lean file](../../lib/TopComb/TverbergGraphs/SmallPrimePowers.lean) | [Audit](../../lib/Audit/TverbergGraphSmallPrimePowers.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit` | [Lean file](../../lib/TopComb/TverbergGraphs/MainTheorem.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent` | [Lean file](../../lib/TopComb/TverbergGraphs/SmallComponents.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_local` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_local` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_degree_le` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_completeBipartiteGraph` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_cubeGraph` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isTverbergGraph_petersenGraph` | [Lean file](../../lib/TopComb/TverbergGraphs/LocalCriterion.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isBlockChordalOrCycle_iff` | [Lean file](../../lib/TopComb/TverbergGraphs/BlockGraphs.lean) | [Audit](../../lib/Audit/TverbergGraphBlocks.lean) |
| `TopComb.TverbergCounts.exists_disjoint_faces_of_boxes` | [Lean file](../../lib/TopComb/TverbergCounts/BoxCriterion.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq` | [Lean file](../../lib/TopComb/TverbergGraphs/Criterion.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower` | [Lean file](../../lib/TopComb/TverbergGraphs/Criterion.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.exists_disjoint_faces_of_closed_strata` | [Lean file](../../lib/TopComb/TverbergGraphs/RefinedCriterion.lean) | [Audit](../../lib/Audit/RefinedBoxCriterion.lean) |
| `TopComb.TverbergGraphs.exists_isTverbergFace_of_closed_strata` | [Lean file](../../lib/TopComb/TverbergGraphs/RefinedCriterion.lean) | [Audit](../../lib/Audit/RefinedBoxCriterion.lean) |
| `TopComb.BoxCriterion.injective_borelPullback_of_paths` | [Lean file](../../lib/TopComb/BoxCriterion/StrataInjectivity.lean) | [Audit](../../lib/Audit/RefinedBoxCriterion.lean) |
| `TopComb.Cech.eq_zero_of_restrict_fibres` | [Lean file](../../lib/TopComb/Cech/RelativeFibres.lean) | [Audit](../../lib/Audit/RefinedBoxCriterion.lean) |
| `TopComb.TverbergGraphs.isClosed_stratum_iff` | [Lean file](../../lib/TopComb/TverbergGraphs/ClosedStrata.lean) | [Audit](../../lib/Audit/TverbergGraphStrata.lean) |
| `TopComb.TverbergGraphs.isBox_of_stratum_nonempty` | [Lean file](../../lib/TopComb/TverbergGraphs/ClosedStrata.lean) | [Audit](../../lib/Audit/TverbergGraphStrata.lean) |
| `TopComb.TverbergGraphs.exists_affineMap_nonpos_of_iInter_eq_empty` | [Lean file](../../lib/TopComb/TverbergGraphs/ConvexSeparation.lean) | [Audit](../../lib/Audit/TverbergGraphStrata.lean) |
| `TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum` | [Lean file](../../lib/TopComb/TverbergGraphs/ClosedStrata.lean) | [Audit](../../lib/Audit/TverbergGraphStrata.lean) |
| `TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard` | [Lean file](../../lib/TopComb/TverbergGraphs/ClosedStrata.lean) | [Audit](../../lib/Audit/TverbergGraphStrata.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link` | [Lean file](../../lib/TopComb/TverbergGraphs/ListColorings.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_erase` | [Lean file](../../lib/TopComb/TverbergGraphs/ListColorings.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones` | [Lean file](../../lib/TopComb/TverbergGraphs/ConnectivityLemmas.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain` | [Lean file](../../lib/TopComb/TverbergGraphs/ConnectivityLemmas.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle` | [Lean file](../../lib/TopComb/TverbergGraphs/RootedColorings.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt` | [Lean file](../../lib/TopComb/TverbergGraphs/RootedColorings.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph` | [Lean file](../../lib/TopComb/TverbergGraphs/ConnectivityLemmas.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition` | [Lean file](../../lib/TopComb/TverbergGraphs/ConnectivityLemmas.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top` | [Lean file](../../lib/TopComb/TverbergGraphs/CompleteGraphs.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit` | [Lean file](../../lib/TopComb/TverbergGraphs/ComponentConnectivity.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard` | [Lean file](../../lib/TopComb/TverbergGraphs/ComponentConnectivity.lean) | [Audit](../../lib/Audit/TverbergGraphs.lean) |
| `TopComb.IndCx.isAcyclicBelow_of_clique_nbhd` | [Lean file](../../lib/TopComb/TverbergGraphs/CliqueNeighborhoods.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.exists_mem_forall_notMem_squid` | [Lean file](../../lib/TopComb/TverbergGraphs/Squids.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_local` | [Lean file](../../lib/TopComb/TverbergGraphs/Squids.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.isAcyclicBelow_fullSub_compl_squids` | [Lean file](../../lib/TopComb/TverbergGraphs/Squids.lean) | [Audit](../../lib/Audit/TverbergGraphSquids.lean) |
| `TopComb.TverbergGraphs.exists_isTverbergFace_of_affineSpan_eq_top` | [Lean file](../../lib/TopComb/TverbergGraphs/SmallPrimePowers.lean) | [Audit](../../lib/Audit/TverbergGraphSmallPrimePowers.lean) |

## Differences from the paper

Theorem 2.3 is proved by a route other than the Leray spectral sequence. It suffices that the
restriction from E ×_G S(E^G) to E ×_G T′ is injective in degree N − 1. A class in the kernel is
treated with the relative Čech cohomology of the simplex on the vertices of the join relative to the
fibres, extended over closed sets of base points by induction on the number of vertices outside
U_{a,y}; a point of a stratum that is not closed is joined by a normalized segment to a point with a
larger set U_{a,y′}, and the map of pairs along this path carries the vanishing from one fibre to
the other. This matches the argument of the paper with maximal sets U, with relative Čech classes in
place of the sheaf. For N = 2 the statement is the criterion of arXiv:2610.32086.

Stronger forms: Theorem 2.3 does not need that G has at least two orbits; for one orbit conditions
(B) and (C) are empty. Lemma 2.4 and the count of orbits in Theorem 2.6 hold for every group acting
on the labels, and Lemma 2.5 without m ≥ 2. The bounds of Section 3 hold over every commutative
ring. Theorem 1.2 holds for every prime power q dividing r in place of b(r), as remarked in the
paper.

Differences such as ε_{b(r)}(H) − 1 are differences of natural numbers; the conditions on n agree
with the printed ones since ε_r(H) ≥ 0, and n ≥ N follows from them. Homologically τ-connected is
acyclicity below τ + 2. L_H[U] is the list colouring complex of H for the lists L_j = U ∩ Q_j. The
continuous forms of Corollary 1.4 state only the first sum condition, which implies the second when
r is a prime power.

The limit argument of Section 4 uses that the affine maps with a Tverberg face among finitely many
faces form a closed set. Lemma 3.8 is proved by adding the neighbours one at a time instead of the
union of the closed stars.


## Not formalized

- The entries of Table 1 as separate statements, that the numbers in Table 3 are the largest ones,
  and the column of Theorem 1.2 in Table 3.
- That K_{3,3}, the graph of the 3-cube and the Petersen graph are not in 𝓑.
- The remarks on Alexander duals after Lemma 2.4 and the comparisons with cited results.

## Sources consulted

- arXiv:2611.41670v2 (full text)
