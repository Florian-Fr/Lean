# Topological Tverberg theorems with tolerance

Minki Kim, Aleksey Lopez, Jaehyeon Seo, Pablo Soberón, *Topological Tverberg theorems with
tolerance*, preprint (2026).

Source: arXiv:2612.30206 — https://arxiv.org/abs/2612.30206

Formalized in this collection; the authors of the paper were not involved.

A Tverberg partition with tolerance t for a continuous map of a simplex to ℝ^d keeps its common
image point after the deletion of any t vertices. If the number r of parts is a prime power and rt ≤
(r − 1)(d + 1), then (t + 1)(r − 1)(d + 1) + 1 vertices suffice, as for affine maps. For fixed r ≥ 2
and d and large t, the least sufficient number of vertices is rt + Θ(t^{1/2 − 1/(2d)}). Both results
have versions for partitions in which every part contains one vertex of every color. Every
continuous map has a universal center by a conjecture of Kim and Lew. The conjecture fails for r = d
= 2 and, for every r, in infinitely many dimensions. Theorems 1.1, 1.2, 1.3, 6.2 and B.1,
Corollaries 1.4, 4.4 and 6.1, Lemma 2.1, Lemmas 3.1, 3.2 and 3.3, Lemmas 4.1, 4.2 and 4.6,
Propositions 4.3 and 4.5, Lemma 5.1 and the estimates of Section 5, Remark A.2, Proposition A.3,
Lemmas B.2, B.3, B.4 and B.7, Proposition B.5 and Proposition D.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1(i) | `TopComb.TolerantTverberg.topNumber_le_of_isPrimePow` | proved | If r is a prime power, d ≥ 1 and rt ≤ (r − 1)(d + 1), then N_top(r, d, t) ≤ (t + 1)(r − 1)(d + 1) + 1. The number N_top is a minimum, which exists for all r, d and t. |
| Theorem 1.1(i), t = 1 | `TopComb.TolerantTverberg.topNumber_one_le` | proved | For every prime power r and every d ≥ 1, 2(r − 1)(d + 1) + 1 vertices suffice for tolerance 1. |
| Theorem 1.1(ii) | `TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_isPrimePow` | proved | If rt ≤ (r − 1)d, then at least (t + 1)(r − 1)d + 1 color classes of r vertices have a rainbow partition that survives the deletion of any t color classes with equal barycentric coefficients. |
| Theorem 1.1(ii), form with permutations | `TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_isPrimePow` | proved | The same statement for the vertex set κ × [r], where a rainbow partition is a family of permutations of [r]. |
| Theorem 1.3, first statement | `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow` | proved | For fixed r ≥ 2 and d ≥ 1, every continuous map of a simplex with n vertices to ℝ^d has one partition into r parts that has tolerance t for all t < n/r − C n^{1/2 − 1/(2d)}. |
| Theorem 1.3, second statement | `TopComb.TolerantTverberg.exists_topNumber_bounds` | proved | For fixed r ≥ 2 and d ≥ 1 there are constants c > 0 and C with rt + c t^{1/2 − 1/(2d)} ≤ N_top(r, d, t) ≤ rt + C t^{1/2 − 1/(2d)} for all t ≥ 1. |
| Theorem 1.3, d = 1 | `TopComb.TolerantTverberg.topNumber_line_le` | proved | N_top(r, 1, t) ≤ rt + 2r − 1. |
| Theorem 1.3, lower bound | `TopComb.TolerantTverberg.exists_linear_forall_not_isTolerant` | proved | Linear maps for which no partition has tolerance t, with the number of vertices of the lower bound. |
| Corollary 1.4, first statement | `TopComb.TolerantTverberg.hypNumber_le_topNumber` | proved | N_hyp(t, d, r) ≤ N_top(r, d, t) for the number of hyperplanes that guarantees a partition whose regression hulls have a common point after the deletion of any t hyperplanes. |
| Corollary 1.4, the number N_hyp | `TopComb.TolerantTverberg.exists_partition_hyperplanes_iff` | proved | A number n of hyperplanes guarantees a partition with tolerance t if and only if n ≥ N_hyp(t, d, r). |
| Corollary 1.4, second statement | `TopComb.TolerantTverberg.exists_hypNumber_le` | proved | For fixed r ≥ 2 and d ≥ 1, N_hyp(t, d, r) ≤ rt + C t^{1/2 − 1/(2d)} for all t ≥ 1. |
| Lemma 2.1 | `TopComb.TolerantTverberg.exists_facet_meets_diagonal` | proved | The equivariant gluing lemma, for a finite commutative group with more than one element in which every element has the same prime as an exponent. |
| Lemma 3.1 | `TopComb.TolerantTverberg.exists_forall_sub_sqrt_le_card_agreements` | proved | A labeling that agrees with every member of a given set of labelings on at least n/r − √(2(n/r) log(2\|F\|)) sites. |
| Lemma 3.2 | `TopComb.Discrepancy.exists_rounding_of_packingCond` | proved | The rounding lemma: under the packing condition (3.1) there is one assignment of r letters to the sites whose discrepancy for every row is O(ρ_n + \|T_g\|/√ρ_n), with corrections in [0, 1] on the marked sets. |
| Lemma 3.3 | `TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes` | proved | An assignment for which the number of hits and of realized partial assignments is at least pn − O(ρ_n) for every test. |
| Lemma 4.1 | `TopComb.TolerantTverberg.exists_isAvoidanceNet_fin` | proved | A family of partial labelings that fully shatters no set of κ + 1 elements has an avoidance net with at most B_{r,κ}(n) members. |
| Estimate (4.1) | `TopComb.TolerantTverberg.log_two_mul_netBound_le` | proved | The bound 2rκ log²(en/κ) for the logarithm of 2B_{r,κ}(n). |
| Lemma 4.2(i) | `TopComb.TolerantTverberg.exists_forall_nonempty_iInter_of_extends` | proved | Every set of (q − 1)(d + 1) + 1 vertices has a labeling all of whose extensions are good, where q ≥ r is a prime power. |
| Lemma 4.2(ii) | `TopComb.TolerantTverberg.exists_isAvoidanceNet_badLabelings` | proved | The bad partial labelings of the vertices have an avoidance net with at most B_{r,κ}(n) members for κ = (q − 1)(d + 1). |
| Proposition 4.3 | `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt` | proved | For n ≥ κ + 1 vertices, κ = (q − 1)(d + 1), one partition has tolerance t for all t < n/r − 2√(nκ) log(en/κ). |
| Proposition 4.3, asymptotic form | `TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log` | proved | For fixed r ≥ 2 and d, N_top(r, d, t) ≤ rt + C√(t + 1) log(t + 2) with one constant for all t ≥ 0. |
| Corollary 4.4 | `TopComb.TolerantTverberg.topNumber_le_ceil_half` | proved | For r, d ≥ 2 and t ≥ ⌈(100r log(100r))²⌉, N_top(r, d, t) ≤ ⌈((r − 1)(d + 1) + r)t/2⌉ + (r − 1)(d + 1) ≤ (t + 1)(r − 1)(d + 1). |
| Section 1, lower bound | `TopComb.TolerantTverberg.mul_le_topNumber` | proved | At least r(t + 1) vertices are necessary, since every part has at least t + 1 vertices. |
| Proposition 4.5 | `TopComb.TolerantTverberg.exists_packingCond_color_fibers` | proved | The color fibers of the words of an avoidance net satisfy the packing condition with exponent d after a maximal family of witnesses has been marked. |
| Lemma 4.6 | `TopComb.TolerantTverberg.exists_forall_isTolerant_of_finitely_many_maps` | proved | For b continuous maps on the same n vertices one partition has tolerance t for each of them for all t < n/r − C n^{1/2 − 1/(2d)}. |
| Lemma 5.1 | `TopComb.VCDimension.half_card_le_sum_card_cleanTraces` | proved | For N separated rows with marked entries of small total weight, the expected number of unmarked traces on a random sample is at least N/2. |
| Section 5.1, product coincidence | `TopComb.TolerantTverberg.exists_coincidence_shared_coordinates` | proved | Two points of one simplex and q points of another, with disjoint supports in both cases, such that all 2q products have the same image under a continuous map. |
| Section 5.1, traces on packets | `TopComb.TolerantTverberg.card_packet_traces_le` | proved | Clean words have O(l^d) constant color patterns on l packets of vertices. |
| Section 5.1, corners | `TopComb.TolerantTverberg.exists_two_small_corners` | proved | For d + 1 pairs of vertices, two corners with few deviating words. |
| Section 5.1, grid | `TopComb.TolerantTverberg.exists_not_isClean_grid` | proved | A grid pattern that no clean word has. |
| Section 5.1, number of profiles | `TopComb.VCDimension.card_le_of_two_small_corners` | proved | A bound for the size of a family of sets by means of two small corners in every set of d + 1 elements. |
| Estimate (5.1) | `TopComb.TolerantTverberg.exists_sum_card_profiles_le` | proved | The expected number of clean profiles of l random words is O(l^{d−1} + l^d ξ^λ) for a λ in (0, 1), with λ ≤ 1/(d − 1) for d ≥ 2. |
| Section 5.2, packets | `TopComb.TolerantTverberg.exists_packets` | proved | Disjoint packets of vertices on which most of the words are constant. |
| Corollary 6.1 | `TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le` | proved | Lemma 3.3 with a polynomial bound for the number of unmarked traces in place of the packing condition. |
| Theorem 6.2(i) | `TopComb.TolerantTverberg.exists_forall_colorNumber_bounds` | proved | For fixed r, d ≥ 2 the least number of color classes for the deletion of any t vertices lies between t + c t^{1/2 − 1/(2d)} and t + C t^{1/2 − 1/(2d)} for all t ≥ 1. |
| Theorem 6.2(ii) | `TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow` | proved | For a prime power r, d ≥ 2 and m = (r − 1)d, rt + C t^{1/2 − 1/(2m)} color classes suffice for the deletion of any t classes with equal coefficients. |
| Theorem 6.2(iii) | `TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow` | proved | For r, d ≥ 2, a prime power q ≥ r and κ = (q − 1)(d + 1), t/p_r + C t^{1/2 − 1/(2κ)} color classes suffice for the deletion of any t classes. |
| Section 6, multiclass trace bound | `TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow` | proved | A bound of the type of Natarajan for the number of words over a finite alphabet without a shattered set of k places. |
| Proposition D.1, whole classes with equal coefficients | `TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_lt` | proved | For a prime power r and N ≥ m + 1 color classes, m = (r − 1)d, a rainbow partition survives the deletion of any t < N/r − 2√(Nm) log(eN/m) classes with equal barycentric coefficients. |
| Proposition D.1, whole classes | `TopComb.TolerantTverberg.exists_rainbow_forall_class_deletion_of_lt` | proved | For r ≥ 2 and rN ≥ κ + 1, a rainbow partition survives the deletion of any t < p_r N − √(Nrκ) log(erN/κ) color classes. |
| Proposition D.1, individual vertices | `TopComb.TolerantTverberg.exists_rainbow_isTolerant_of_lt` | proved | Under the same hypotheses a rainbow partition has tolerance t for all t < N − r√(Nrκ) log(erN/κ). |
| Proposition D.1, asymptotic form for vertices | `TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant` | proved | For fixed r ≥ 2 and d, t + C√(t + 1) log(t + 2) color classes suffice for the deletion of any t vertices. |
| Proposition D.1, asymptotic form for equal coefficients | `TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq` | proved | For a prime power r and d ≥ 1, rt + C√(t + 1) log(t + 2) color classes suffice for the deletion of any t classes with equal coefficients. |
| Proposition D.1, asymptotic form for whole classes | `TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion` | proved | For fixed r ≥ 2 and d, t/p_r + C√(t + 1) log(t + 2) color classes suffice for the deletion of any t classes. |
| Section 1, the number p_r | `TopComb.TolerantTverberg.fixProb_eq` | proved | The number p_r = ∑ (−1)^{j+1}/j! is the probability that a random permutation of r elements has a fixed point. |
| Proposition D.1, lower bound for individual vertices | `TopComb.TolerantTverberg.add_one_le_card_colors` | proved | A rainbow partition with tolerance t for the deletion of vertices needs at least t + 1 color classes. |
| Conjecture A.1, counterexamples | `TopComb.TolerantTverberg.not_centerConjecture` | proved | The conjecture of Kim and Lew on universal centers fails. |
| Theorem 1.2(i) and Proposition A.3 | `TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter` | proved | A continuous map of the simplex with 8 vertices to the plane without a universal center of 3 vertices for r = 2. |
| Theorem 1.2(ii) and Theorem B.1 | `TopComb.TolerantTverberg.exists_not_isUniversalCenter_of_pow_eight_le` | proved | For r, k ≥ 2 with (r, k) ≠ (2, 2), d = rk, s = (r − 1)k and ℓ = s(s + 1)^{r−1}, every simplex with at least ℓ⁸ vertices has a continuous map to ℝ^d without a universal center of (r − 1)(d + 1) vertices. |
| Theorem 1.2(ii), prime powers | `TopComb.TolerantTverberg.infinite_setOf_not_centerConjectureAt` | proved | For every prime power r the conjecture fails in infinitely many dimensions. |
| Appendix A, universal centers and Tverberg centers | `TopComb.TolerantTverberg.isUniversalCenter_iff_exists_isTverbergCenter` | proved | A family of sets that does not contain all vertices is a universal center if and only if its union is a Tverberg center of a partition that extends the family. |
| Remark A.2, affine maps | `TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine` | proved | Every affine map has a universal center of (r − 1)(d + 1) vertices. Vertex images may be repeated. |
| Remark A.2, d = 1 | `TopComb.TolerantTverberg.exists_isUniversalCenter_real` | proved | For d = 1 every continuous map has a universal center of 2(r − 1) vertices. |
| Lemma B.2 | `TopComb.TolerantTverberg.Dimension.IsHalfSpaceMap.isTuple_of_nonempty_interPts` | proved | Pairwise disjoint faces with (r − 1)(d + 1) + 1 vertices in total and a common image point under a half-space map all have s + 1 vertices. |
| Lemma B.3 | `TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_interNum_eq_add` | proved | Piecewise linear maps f_z of the s-skeleton to the half-space whose intersection numbers on balanced tuples are c_0 + ∑ ± z_U. |
| Estimate (B.4) | `TopComb.TolerantTverberg.Dimension.IsConeData.abs_interNum_le` | proved | The intersection numbers of a cone map in general position on balanced tuples are at most (s + 1)^{r−1} in absolute value. |
| Lemma B.4 | `TopComb.LocalLemma.exists_forall_notMem_of_iIndepFun` | proved | The Lovász local lemma for events that are determined by finitely many of a family of independent random variables. |
| Lemma B.4, abstract form | `TopComb.LocalLemma.prod_one_sub_le_measureReal` | proved | The asymmetric local lemma for a probability measure, with the lower bound ∏(1 − x_j) for the probability that no event occurs. |
| Proposition B.5 | `TopComb.TolerantTverberg.Dimension.exists_forall_exists_interNum_eq_zero` | proved | For at least ℓ⁸ vertices there is a z such that every candidate center has an outside vertex whose balanced extension has the intersection number 0 under f_z. |
| Theorem B.6 in a convex open set | `TopComb.TolerantTverberg.Dimension.Region.exists_disjunction` | proved | Two global r-fold points of opposite signs are removed by a change of the map in given open convex sets. |
| Lemma B.7 | `TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_iInter_eq_empty` | proved | A piecewise linear map f to the half-space with f = f_z on L and f⁻¹(H) = L such that the faces of every balanced tuple with intersection number 0 under f_z have disjoint images under f. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TolerantTverberg.topNumber_le_of_isPrimePow` | [Lean file](../../lib/TopComb/TolerantTverberg/ToleranceBound.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.topNumber_one_le` | [Lean file](../../lib/TopComb/TolerantTverberg/ToleranceBound.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_isPrimePow` | [Lean file](../../lib/TopComb/TolerantTverberg/ToleranceBound.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_isPrimePow` | [Lean file](../../lib/TopComb/TolerantTverberg/ToleranceBound.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt_sub_rpow` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Main.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_topNumber_bounds` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Main.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.topNumber_line_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/LineCase.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_linear_forall_not_isTolerant` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/LowerBound.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.hypNumber_le_topNumber` | [Lean file](../../lib/TopComb/TolerantTverberg/Hyperplanes/Main.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_partition_hyperplanes_iff` | [Lean file](../../lib/TopComb/TolerantTverberg/Hyperplanes/Main.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_hypNumber_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Main.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_facet_meets_diagonal` | [Lean file](../../lib/TopComb/TolerantTverberg/Marked/Tolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_sub_sqrt_le_card_agreements` | [Lean file](../../lib/TopComb/TolerantTverberg/Counting.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.Discrepancy.exists_rounding_of_packingCond` | [Lean file](../../lib/TopComb/Discrepancy/Rounding.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.Discrepancy.exists_forall_le_card_hits_add_card_realizes` | [Lean file](../../lib/TopComb/Discrepancy/Layers.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_isAvoidanceNet_fin` | [Lean file](../../lib/TopComb/TolerantTverberg/AvoidanceNet.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.log_two_mul_netBound_le` | [Lean file](../../lib/TopComb/TolerantTverberg/AvoidanceNet.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_nonempty_iInter_of_extends` | [Lean file](../../lib/TopComb/TolerantTverberg/LargeTolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_isAvoidanceNet_badLabelings` | [Lean file](../../lib/TopComb/TolerantTverberg/LargeTolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_isTolerant_of_lt` | [Lean file](../../lib/TopComb/TolerantTverberg/LargeTolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.topNumber_le_mul_add_sqrt_mul_log` | [Lean file](../../lib/TopComb/TolerantTverberg/LargeTolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.topNumber_le_ceil_half` | [Lean file](../../lib/TopComb/TolerantTverberg/LargeTolerance.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.mul_le_topNumber` | [Lean file](../../lib/TopComb/TolerantTverberg/TopNumber.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_packingCond_color_fibers` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/FullPacking.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_forall_isTolerant_of_finitely_many_maps` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/WitnessFamilies.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.VCDimension.half_card_le_sum_card_cleanTraces` | [Lean file](../../lib/TopComb/VCDimension/CleanTraces.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_coincidence_shared_coordinates` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Coincidence.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.card_packet_traces_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Packets.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_two_small_corners` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Corners.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_not_isClean_grid` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/Grid.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.VCDimension.card_le_of_two_small_corners` | [Lean file](../../lib/TopComb/VCDimension/Profiles.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_sum_card_profiles_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/ProfileBound.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_packets` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/GoodPackets.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_layered_of_card_cleanTraces_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/MarkedNets.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_forall_colorNumber_bounds` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/ColorColumns.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/ColorShifts.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow` | [Lean file](../../lib/TopComb/TolerantTverberg/Sharp/PermutationLists.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.VCDimension.card_le_sum_choose_mul_choose_two_pow` | [Lean file](../../lib/TopComb/VCDimension/Natarajan.lean) | [Audit](../../lib/Audit/TolerantTverbergSharp.lean) |
| `TopComb.TolerantTverberg.exists_rainbow_equal_coefficients_of_lt` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_rainbow_forall_class_deletion_of_lt` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_rainbow_isTolerant_of_lt` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_exists_perm_isTolerant` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.fixProb_eq` | [Lean file](../../lib/TopComb/TolerantTverberg/Counting.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.add_one_le_card_colors` | [Lean file](../../lib/TopComb/TolerantTverberg/ColorDeletion.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.not_centerConjecture` | [Lean file](../../lib/TopComb/TolerantTverberg/PlanarExample.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter` | [Lean file](../../lib/TopComb/TolerantTverberg/PlanarExample.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_not_isUniversalCenter_of_pow_eight_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Main.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.infinite_setOf_not_centerConjectureAt` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Main.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.isUniversalCenter_iff_exists_isTverbergCenter` | [Lean file](../../lib/TopComb/TolerantTverberg/Centers.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_isUniversalCenter_of_affine` | [Lean file](../../lib/TopComb/TolerantTverberg/AffineCenters.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.exists_isUniversalCenter_real` | [Lean file](../../lib/TopComb/TolerantTverberg/AffineCenters.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.IsHalfSpaceMap.isTuple_of_nonempty_interPts` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/HalfSpace.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_interNum_eq_add` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Lemmas.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.IsConeData.abs_interNum_le` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Bounds.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.LocalLemma.exists_forall_notMem_of_iIndepFun` | [Lean file](../../lib/TopComb/Probability/LocalLemma.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.LocalLemma.prod_one_sub_le_measureReal` | [Lean file](../../lib/TopComb/Probability/LocalLemma.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.exists_forall_exists_interNum_eq_zero` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Lemmas.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.Region.exists_disjunction` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/DisjunctionLast.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |
| `TopComb.TolerantTverberg.Dimension.exists_isHalfSpaceMap_iInter_eq_empty` | [Lean file](../../lib/TopComb/TolerantTverberg/Dimension/Lemmas.lean) | [Audit](../../lib/Audit/TolerantTverberg.lean) |

## Differences from the paper

A partition is a map from the vertices to the r labels. Parts may be empty in the definitions. Every
part of a partition with tolerance t has at least t + 1 vertices.

Proposition 4.3, Corollary 4.4 and Proposition D.1 have the constants of the paper. The asymptotic
forms hold for all t ≥ 0 with one constant, and d = 0 is allowed in Proposition 4.3 and in the
second and third bound of Proposition D.1.

The condition (r, k) ≠ (2, 2) is stated as k ≥ 3 or r ≥ 3. In Proposition B.5 the part of the
candidate center with s vertices may have any index.

Lemmas B.3 and B.7 and Proposition B.5 are stated with a dimension e + 1 = rk and with half-space
maps. These are continuous maps of a skeleton to the closed upper half-space for which the preimage
of the boundary hyperplane is the (s − 1)-skeleton L, without global r-fold points on L.

The test map in the proof of Lemma 2.1 is not perturbed. It is kept on the faces whose image misses
the diagonal L and extended equivariantly over the other faces of small dimension.

Finite sums over all labelings take the place of the probability space in the proofs of Lemma 3.1
and Proposition D.1. In the same way finite weighted sums are used in Lemmas 3.3 and 5.1 and in
estimate (5.1).

Theorems 1.3 and 6.2 are stated with constants that are valid for all t ≥ 1. In Theorem 1.3 the
partition does not depend on t, and the first statement holds for every finite vertex set.

In Theorem 6.2(iii) q may be any prime power with q ≥ r. In Corollary 6.1 the exponent k is an
integer with k ≥ 2.

In the proof of Lemma 3.2 a count of rounded signed sums and the pigeonhole principle replace the
partial coloring theorem of Mendelson, and a sum over dyadic scales replaces the entropy integral.
The step from two letters to r letters is proved directly.

In the proof of Lemma 5.1 a symmetry argument for l + 1 samples and a bound for the edges of the
unit distance graph replace the prediction algorithm.

The lower bound in Theorem 1.3 uses the points of a grid. The discrepancy of half-spaces on the grid
is estimated from below with a Fourier transform.

Corollary 1.4 is proved with an explicit retraction to the regression hull of a family of
hyperplanes.

In the proof of Theorem 1.3 the number of labels is raised to 2^r instead of the least power of two
that is at least r. Only constants change.

The planar map in Proposition A.3 is given by one formula on the whole simplex. The paper draws
semicircles for the edges and extends the map over the faces.

In Lemma B.3 the changes of the intersection numbers come from r-fold finger moves in the hyperplane
H. The homotopy is inserted in a collar with the time as height, and the map is then made piecewise
linear.

Theorem B.6 is used for balanced tuples of the skeleton and inside given open convex sets. The steps
of its proof are carried out with paths, disks and neighborhoods in these sets.

The extension of maps from the skeleton to the simplex uses the extension theorem of Tietze in place
of cones.


## Not formalized

- Remark 2.2, which compares the case r = 2 with the theorem of Borsuk and Ulam.
- The concluding remarks in Section 7.

## Sources consulted

- arXiv:2612.30206v1 (full text)
