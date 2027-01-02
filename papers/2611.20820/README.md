# Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two

> S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
> [arXiv:2611.20820](https://arxiv.org/abs/2611.20820).

The formalization covers Theorems 1.1 to 1.4 and the numbered results of Sections 2–6, among them
Shukla's conjecture `C(VR(I_{r+2}; r)) = 2^r` for every `r` (Theorem 4.6). Hypothesis `(S_r)` of the
paper is proved, from the theorem of Gao and Zhao (Theorem 5.2); the results that depend on it are
stated in the printed form, with the hypothesis, and with `(S_r)` proved. One theorem is an
implication from a result that is not formalized: `theorem_6_2_c_of_collapsibilityNumber` has the
hypothesis `C(VR(I_n; r)) = 2^r`, which for `r = 3` and `n ≥ 6` is the equality of Shukla that the
paper cites. The parts that are left out are listed under "Not formalized". The four theorems of the
introduction have a counter of their own, and so the paper has a Theorem 1.1 and a Conjecture 1.1.

Every result is proved without `sorry`, and no other theorem has a hypothesis from the literature.
The results depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Names without
a namespace are in `HypercubeRips`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_lew`, `theorem_1_1_cochord` | [`PuncturedBalls.lean`](HypercubeRips/PuncturedBalls.lean) |
| Theorem 1.2, inequalities | `theorem_1_2`, `theorem_1_2_dim` | [`Invariants.lean`](HypercubeRips/Invariants.lean) |
| Theorem 1.2, homotopy type | `theorem_1_2_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Theorem 1.3 (i) | `theorem_1_3_i` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Theorem 1.3 (ii), `r ≤ 2` or `n ≤ r + 2` | `theorem_1_1`, `theorem_1_3_ii` | [`PuncturedBalls.lean`](HypercubeRips/PuncturedBalls.lean), [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 1.3 (ii), `r = 3` | `theorem_6_2_c_scale_three`, `theorem_6_2_c_of_collapsibilityNumber` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 1.3 (iii) | `proposition_6_1` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 1.3 (iv) | `theorem_6_3_a` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 1.3 (v) | `theorem_6_4`, `theorem_6_4_depth` | [`Depth.lean`](HypercubeRips/Depth.lean) |
| Theorem 1.4 (a) | `theorem_1_4_a` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 1.4 (b), inequalities | `theorem_1_4_b_of_hypothesisS`, `theorem_1_4_b` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 1.4 (b), homotopy type | `theorem_5_7_homotopy_of_hypothesisS`, `theorem_5_7_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Hypothesis `(S_r)`, the definition | `HypothesisS` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Hypothesis `(S_r)` holds for every `r` | `hypothesisS` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Recursion (2.1) | `TopComb.Leray.thetaNumber_simplex`, `TopComb.Leray.thetaNumber_eq_iInf`, `TopComb.Leray.thetaNumber_le_max` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| (F1), `L_k(X) ≤ C(X)` | `TopComb.Leray.lerayNumber_le_collapsibilityNumber` | [`Leray/CollapsibilityNumber.lean`](../../lib/TopComb/Leray/CollapsibilityNumber.lean) |
| (F1), `C(X) ≤ θ(X)` | `TopComb.Leray.collapsibilityNumber_le_thetaNumber` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| (F2) | `TopComb.Leray.ThetaLE.induced` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| Lemma 2.1 | `TopComb.Leray.thetaNumber_le_max`, `TopComb.Leray.ThetaLE.of_vertex`, `TopComb.Leray.thetaLE_of_card_le` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| Lemma 2.2 | `TopComb.Leray.ThetaLE.link` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| Lemma 2.3 | `TopComb.Leray.ThetaLE.of_deletionSequence` | [`Leray/ThetaIteratedLinks.lean`](../../lib/TopComb/Leray/ThetaIteratedLinks.lean) |
| Lemma 2.4, theta-number | `TopComb.Leray.thetaLE_of_forall_link` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| Lemma 2.4, Leray number | `TopComb.Leray.lerayNumber_le_add_one_of_forall_link` | [`Leray/LerayVertexLinks.lean`](../../lib/TopComb/Leray/LerayVertexLinks.lean) |
| Proposition 2.5 | `TopComb.Leray.thetaNumber_iInter_le_sum` | [`Leray/ThetaIntersection.lean`](../../lib/TopComb/Leray/ThetaIntersection.lean) |
| Lemma 2.7, homotopy type | `lemma_2_7` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Lemma 2.7, homology | `lemma_2_7_homology` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 2.8, `im(G) ≤ L(Ind(G))` | `TopComb.inducedMatchingNumber_le_lerayNumber` | [`Combinatorics/InducedMatching.lean`](../../lib/TopComb/Combinatorics/InducedMatching.lean) |
| Theorem 2.8, `θ(Ind(G)) ≤ cochord(G)` | `TopComb.thetaNumber_le_cochordalCoverNumber` | [`Combinatorics/CochordalCover.lean`](../../lib/TopComb/Combinatorics/CochordalCover.lean) |
| Theorem 2.10 (Lew, cited) | `TopComb.Leray.collapsibilityNumber_le_lewNumber` | [`Leray/LewNumber.lean`](../../lib/TopComb/Leray/LewNumber.lean) |
| Lemma 2.11 (Lew, cited) | `TopComb.Leray.exists_isExclusionSequence_independentFaces_iff` | [`Leray/LewNumber.lean`](../../lib/TopComb/Leray/LewNumber.lean) |
| Lemma 2.12, Theorem 2.13 | `TopComb.Leray.lewNumber_le_of_card_le`, `TopComb.Leray.thetaNumber_le_lewNumber`, `TopComb.Leray.thetaLE_of_isExclusionSequence_le` | [`Leray/LewNumber.lean`](../../lib/TopComb/Leray/LewNumber.lean) |
| Proposition 3.1, flag complex and ideal | `proposition_3_1_flag`, `proposition_3_1_ideal`, `faceRingRegularity_eq` | [`Basic.lean`](HypercubeRips/Basic.lean) |
| Proposition 3.1, inequalities | `proposition_3_1_chain` | [`Invariants.lean`](HypercubeRips/Invariants.lean) |
| Theorem 3.2 | `theorem_3_2_matching`, `theorem_3_2_complex`, `theorem_3_2` | [`Matching.lean`](HypercubeRips/Matching.lean) |
| Theorem 3.3 (Alon, Jin, Sudakov, cited) | `theorem_3_3` | [`Matching.lean`](HypercubeRips/Matching.lean) |
| Corollary 3.4 | `corollary_3_4` | [`Matching.lean`](HypercubeRips/Matching.lean) |
| Corollary 3.5 | `corollary_3_5`, `corollary_3_5_sharp` | [`Matching.lean`](HypercubeRips/Matching.lean) |
| Proposition 3.8 | `proposition_3_8`, `proposition_3_8_consequence` | [`Links.lean`](HypercubeRips/Links.lean) |
| Links of vertices (Section 3.5) | `link_cubeRips` | [`Links.lean`](HypercubeRips/Links.lean) |
| Proposition 3.9 | `proposition_3_9`, `proposition_3_9_a`, `proposition_3_9_b` | [`Links.lean`](HypercubeRips/Links.lean) |
| Lemma 4.1 | `lemma_4_1`, `lemma_4_1_matching` | [`SmallScales.lean`](HypercubeRips/SmallScales.lean) |
| Proposition 4.2 | `proposition_4_2` | [`SmallScales.lean`](HypercubeRips/SmallScales.lean) |
| Theorem 4.3, numbers | `theorem_4_3_le`, `theorem_4_3` | [`SmallScales.lean`](HypercubeRips/SmallScales.lean) |
| Theorem 4.3, homotopy type | `theorem_4_3_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Lemma 4.5 | `TopComb.isCochordal_sup_of_isClique` | [`Combinatorics/CochordalCover.lean`](../../lib/TopComb/Combinatorics/CochordalCover.lean) |
| Theorem 4.6, numbers | `isCochordalCover_pairGraph`, `theorem_4_6`, `shukla_codimension_two` | [`CodimensionTwo.lean`](HypercubeRips/CodimensionTwo.lean) |
| Theorem 4.6, homotopy type | `theorem_4_6_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Lemma 4.7 | `lemma_4_7` | [`PuncturedBalls.lean`](HypercubeRips/PuncturedBalls.lean) |
| Lemma 5.1 | `lemma_5_1` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 5.2 (Gao, Zhao, cited) | `theorem_5_2`, `theorem_5_2_sharp` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 5.3, inequalities | `theorem_5_3_of_hypothesisS`, `theorem_5_3` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 5.3, homotopy type | `theorem_5_3_homotopy_of_hypothesisS`, `theorem_5_3_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Lemma 5.4 | `lemma_5_4` | [`Escape.lean`](HypercubeRips/Escape.lean) |
| Lemma 5.5 | `lemma_5_5_of_hypothesisS`, `lemma_5_5`, `lemma_5_5_exists` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Lemma 5.6 | `TopComb.Leray.ThetaLE.of_forall_card_eq` | [`Leray/ThetaIteratedLinks.lean`](../../lib/TopComb/Leray/ThetaIteratedLinks.lean) |
| Theorem 5.7, inequalities | `theorem_5_7_of_hypothesisS`, `theorem_5_7` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Theorem 5.7, homotopy type | `theorem_5_7_homotopy_of_hypothesisS`, `theorem_5_7_homotopy` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Corollary 5.8 (a), (b) | `corollary_5_8_a`, `theorem_1_4_b_of_hypothesisS`, `theorem_1_4_b` | [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| Proposition 6.1 | `proposition_6_1_retraction`, `proposition_6_1` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.2 (a), homotopy type | `theorem_6_2_a_homotopy`, `theorem_5_7_homotopy_of_hypothesisS` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Theorem 6.2 (a), homology and regularity | `theorem_6_2_a_of_hypothesisS`, `theorem_6_2_a` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.2 (b) | `theorem_1_3_i` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| Theorem 6.2 (c), `r ≤ 2` or `n ≤ r + 2` | `theorem_1_1`, `theorem_1_3_ii` | [`PuncturedBalls.lean`](HypercubeRips/PuncturedBalls.lean), [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.2 (c), `r = 3` | `theorem_6_2_c_scale_three`, `theorem_6_2_c_of_collapsibilityNumber` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.3 (a) | `theorem_6_3_a` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.3 (b) | `theorem_6_3_b` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| Theorem 6.4, equivalences | `theorem_6_4` | [`Depth.lean`](HypercubeRips/Depth.lean) |
| Theorem 6.4, steps of the proof | `not_isSheddingVertex`, `maximal_subcube`, `exists_two_pow_lt_card` | [`Facets.lean`](HypercubeRips/Facets.lean) |
| Theorem 6.4, depth | `theorem_6_4_depth` | [`Depth.lean`](HypercubeRips/Depth.lean) |

**Not formalized:** the coconnectivity of `VR(I_n; r)` in Theorems 1.3 (ii) and 6.2 (c), as
cohomology is not used in the package; the equality `C(VR(I_n; 3)) = 8` of Shukla, which the paper
cites for the case `r = 3` of these statements; Kleitman's formula for `κ(n, r)`, and the number
`n_0(r)`, the description of `U(n, r)` by cases and the numerical values in Corollary 5.8 and in the
introduction, which rest on it; the join formula `θ(X * Y) = θ(X) + θ(Y)` in (F3), of which the case
that `Y` is a simplex is used; the homeomorphism of `VR(Q; r)` with the sphere in Theorem 3.2 and
Proposition 6.1, and the step from "homeomorphic to a sphere" to "nonzero homology" in Theorem 6.3
(b); the last sentence of Lemma 2.4, on vertex-transitive complexes; the example after Lemma 5.4,
that the condition `|A| ≤ 3` cannot be removed; the example of the 3-sphere on the vectors of even
weight in `𝔽₂^4` after Theorem 6.3; the regularity of the ideals, `reg I = reg(S/I) + 1`;
Conjectures 1.1 and 3.6, and Conjecture 5.9 outside of the cases under "Beyond the paper"; the
remarks (2.6, 2.9, 2.14, 3.7, 4.4); the covers from linear codes in Section 5.5; and the cited
results that the paper does not use for its theorems, namely equation (6.1) on vertex decomposable
complexes, the bound of Adams and Virk for the rank of the homology in degree `2^r − 1`, and the
results of Bendersky, Elia and Grbić on the coconnectivity and on the homology in lower degrees.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `𝔽₂^n`, Hamming distance | `Point`, Mathlib's `hammingDist` | [`Basic.lean`](HypercubeRips/Basic.lean) |
| `VR(Y; r)`, `VR(I_n; r)` | `rips`, `cubeRips` | [`Basic.lean`](HypercubeRips/Basic.lean) |
| `H_{n,r}` | `farGraph` | [`Basic.lean`](HypercubeRips/Basic.lean) |
| antipode, coordinate subcube | `Point.antipode`, `subcube` | [`Basic.lean`](HypercubeRips/Basic.lean), [`Matching.lean`](HypercubeRips/Matching.lean) |
| `B*_{n,r}` | `punctured` | [`Links.lean`](HypercubeRips/Links.lean) |
| `κ(n, r)`, `U(n, r)` | `kappa`, `upperBound` | [`Basic.lean`](HypercubeRips/Basic.lean), [`UniformBounds.lean`](HypercubeRips/UniformBounds.lean) |
| `μ(G)` | `mu` | [`SmallScales.lean`](HypercubeRips/SmallScales.lean) |
| Leray number `L_k` | `leray`, `TopComb.Leray.lerayNumber` | [`Basic.lean`](HypercubeRips/Basic.lean), [`Leray/Basic.lean`](../../lib/TopComb/Leray/Basic.lean) |
| collapsibility number `C` | `TopComb.Leray.collapsibilityNumber` | [`Leray/CollapsibilityNumber.lean`](../../lib/TopComb/Leray/CollapsibilityNumber.lean) |
| theta-number `θ` | `TopComb.Leray.ThetaLE`, `TopComb.Leray.thetaNumber` | [`Leray/ThetaNumber.lean`](../../lib/TopComb/Leray/ThetaNumber.lean) |
| Lew's invariant `d'` | `TopComb.Leray.lewNumber` | [`Leray/LewNumber.lean`](../../lib/TopComb/Leray/LewNumber.lean) |
| `Ind(G)` | `TopComb.Leray.independentFaces` | [`Leray/LewNumber.lean`](../../lib/TopComb/Leray/LewNumber.lean) |
| induced matching number `im(G)` | `TopComb.inducedMatchingNumber` | [`Combinatorics/InducedMatching.lean`](../../lib/TopComb/Combinatorics/InducedMatching.lean) |
| co-chordal cover number `cochord(G)` | `TopComb.IsCochordal`, `TopComb.cochordalCoverNumber` | [`Combinatorics/CochordalCover.lean`](../../lib/TopComb/Combinatorics/CochordalCover.lean) |
| regularity, depth, projective dimension of `S/I` | `faceRingRegularity`, `faceRingDepth`, `faceRingProjDim` | [`Basic.lean`](HypercubeRips/Basic.lean), [`Depth.lean`](HypercubeRips/Depth.lean) |
| homotopy equivalent to a finite CW complex of dimension at most `d` | `HasHomotopyDimLE` | [`Homotopy.lean`](HypercubeRips/Homotopy.lean) |
| reduced integral homology | `redHomology`, `redHomologyMap` | [`TopHomology.lean`](HypercubeRips/TopHomology.lean) |
| vertex decomposable, shedding vertex, pure | `TopComb.Leray.IsVertexDecomposable`, `TopComb.Leray.IsSheddingVertex`, `TopComb.Leray.IsPure` | [`Leray/NonpureVertexDecomposable.lean`](../../lib/TopComb/Leray/NonpureVertexDecomposable.lean) |
| Cohen–Macaulay over `k` | `IsCohenMacaulayOver` | [`Depth.lean`](HypercubeRips/Depth.lean) |

**Complexes.** A complex is a set of finite sets that is closed under taking subsets. The void
complex is `∅`, and `{∅}` is the complex without vertices, as in the paper. A point of the cube is a
function `Fin n → Bool`, and the metric of `I_n` is the Hamming distance; that it is the
shortest-path metric of the graph `I_n` is not part of the formalization.

**Invariants.** The invariants have values in `ℕ∞`, the natural numbers with `⊤`. The theta-number
is the least `d` such that `ThetaLE d S` holds, and this relation is defined by the two cases of the
recursion (2.1). The recursion itself is `TopComb.Leray.thetaNumber_eq_iInf`. The values for
simplices and for `{∅}` are `0`. The void complex, for which the paper defines no value, has the
value `⊤` (`TopComb.Leray.thetaNumber_empty`).

**The number `κ(n, r)`.** As in the paper, `κ(n, r)` is `dim VR(I_n; r) + 1`, the greatest number of
elements of a face. Its value by Kleitman's theorem is not used.

**Co-chordal covers.** The subgraphs in a cover are spanning subgraphs. The paper remarks that this
can be assumed.

**Homology.** The Leray number and the homology groups are defined by chains on the faces as sets,
with signs from a linear order of the vertices. For the cube this is the lexicographic order
(`Point.order_lt_iff`). The regularity and the projective dimension are defined by multigraded Betti
numbers, and the depth by the least `i` with `Ext^i(k, S/I) ≠ 0`.

**Vertex decomposable complexes.** They need not be pure, as in the paper. The pure complexes among
them belong to the class `TopComb.IsVertexDecomposable` of the library
(`TopComb.Leray.IsVertexDecomposable.of_isPure`).

## Differences from the paper

**Ranges.** Several statements hold for `r = 0` as well, where the paper assumes `r ≥ 1`, and the
formal statements omit this hypothesis: Propositions 3.8 and 3.9, Corollaries 3.5 and 5.8 (a),
Lemmas 4.7, 5.1, 5.4 and 5.5, Theorems 1.1, 4.6, 5.3, 6.2 (a) and 1.4 (a),
`theorem_6_2_c_of_collapsibilityNumber`, Proposition 6.1 and Hypothesis `(S_r)`. The hypothesis
`n > r` is omitted where it is not needed, in Propositions 3.1 and 3.8, the upper bound of Corollary
3.5, Lemma 5.1, Corollary 5.8 (a) and the homotopy type in Theorem 6.2 (a). Statements on `VR(Y; r)`
include `Y = ∅`, for which the realization is the empty space. Theorem 1.4 (a) is printed for
`r ≥ 2`. Theorems 3.3 and 5.2 need neither `n > t` nor `|A| ≥ 2` for the upper bound; the sharpness
in Theorem 5.2 has both hypotheses.

**Hypothesis (S_r).** The paper states the hypothesis because the theorem of Gao and Zhao is a
preprint. Here it is the definition `HypothesisS`, and `hypothesisS` proves it for every `r`. Each
result under the hypothesis has two forms: the name with the suffix `_of_hypothesisS` is the printed
implication, and the name without the suffix is the conclusion.

**Theorem 1.2.** The linear order of the vertices gives the signs of the boundary maps. In
`theorem_1_2_homotopy` the number `d = min {d'(Ind(G)), cochord(G)}` is a natural number `d ≥ 1`,
and the dimension is at most `d − 1`. The same form is used for `κ(n, r)` in
`theorem_6_2_a_homotopy`.

**Bounds for `θ`.** Lemmas 2.2, 2.3, 2.4 and 5.6 are stated with an upper bound `d`, in the form
`θ(X) ≤ d`.

**Theorem 3.2 and Proposition 6.1.** That `VR(Q; r)` is the boundary of a cross-polytope of
dimension `2^r` is stated by its faces: the subsets of `Q` that contain no antipodal pair
(`theorem_3_2_complex`). Proposition 6.1 states that the projection to `Q` maps faces to faces and
fixes `Q`, that the maps `H̃_d(VR(Q; r)) → H̃_d(VR(Y; r))` have left inverses in all degrees, and
that there are homomorphisms `ℤ → H̃_{2^r−1}(VR(Y; r)) → ℤ` with composition the identity.

**Theorem 6.2 (a).** The printed bound `U*` is `κ(n, r)`, and `min {κ(n, r), 2^(r+1) − 4}` for
`r ≥ 2` under `(S_r)`. The statements on homology and regularity are for every natural number `d`
with `d ≥ κ(n, r)`, or with `r ≥ 2` and `d ≥ 2^(r+1) − 4`.

**Theorems 1.3 (ii) and 6.2 (c).** `theorem_1_3_ii` is the statement for `r ≤ 2` or `n ≤ r + 2`. For
`r = 3` this leaves `n ≥ 6`. `theorem_6_2_c_scale_three` has no hypothesis from the literature: the
homology of `VR(I_n; 3)` is nonzero in degree 7 and vanishes in the degrees `i ≥ 12`, and the
regularity of the face ring lies between 8 and 12. What depends on the equality `C(VR(I_n; 3)) = 8`
of Shukla, for `n ≥ 6`, is the vanishing in the degrees 8 to 11, the freeness in degree 7 and the
value 8 of the regularity; with this equality as its hypothesis,
`theorem_6_2_c_of_collapsibilityNumber` gives all of them.

**Theorem 6.3.** Split injectivity is stated as the existence of a left inverse. In (b) the subset
`Y'` has the property `H̃_{2^r−1}(VR(Y'; r); ℤ) ≠ 0`, in place of the printed assumption that
`VR(Y'; r)` is homeomorphic to the sphere of dimension `2^r − 1`. That the printed assumption
implies this property is not formalized. For coordinate subcubes of dimension `r + 1` the property
is part of `proposition_6_1`.

**Theorem 6.4.** The fields in condition (ii) are those of one universe, and the conditions "over
some field" and "over every field" are two items of the list.

**Face rings.** The ring `S` has a variable for every point of the cube, also for `VR(Y; r)`, where
the paper uses the ring with the variables of the points of `Y` in Theorem 6.2 (a). The variables
outside `Y` belong to the ideal.

## Beyond the paper

`conjecture_5_9_of_small` ([`UniformBounds.lean`](HypercubeRips/UniformBounds.lean)) is Conjecture
5.9 for `r ≤ 2` and for `n = r + 1`. The paper notes after the conjecture that it holds in these
cases.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Leray/`: Leray numbers, collapsibility numbers, the theta-number, Lew's invariant,
  cross-polytopes, Wegner's theorem, the integral homology of collapsible complexes and vertex
  decomposable complexes;
* `TopComb/Combinatorics/`: induced matchings, co-chordal covers and the set-pair theorems for the
  Hamming distance;
* `TopComb/MonomialIdeals/`, `TopComb/FaceRing/`, `TopComb/FaceRingLocalCohomology/`: Hochster's
  formula for the regularity, Reisner's theorem, the depth of face rings and the formula of
  Auslander and Buchsbaum;
* `TopComb/Morse/`: the CW complex of an acyclic matching.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.

## Layout

```
HypercubeRips/Basic.lean               points, VR(Y; r), H_{n,r}, face rings, Proposition 3.1
HypercubeRips/Invariants.lean          Theorem 1.2 and the inequalities for VR(Y; r)
HypercubeRips/Matching.lean            subcubes, Theorems 3.2 and 3.3, Corollaries 3.4 and 3.5
HypercubeRips/Links.lean               monotonicity in n and links of vertices
HypercubeRips/SmallScales.lean         Lemma 4.1 and the scales r = 1 and r = 2
HypercubeRips/CodimensionTwo.lean      the cover of H_{r+2,r} and Shukla's conjecture for n = r + 2
HypercubeRips/PuncturedBalls.lean      punctured Hamming balls and Theorem 1.1
HypercubeRips/Escape.lean              the escape lemma
HypercubeRips/UniformBounds.lean       Hypothesis (S_r), the padding lemma and Theorem 1.4
HypercubeRips/Homotopy.lean            the statements on homotopy types
HypercubeRips/TopHomology.lean         integral homology in the top degree
HypercubeRips/VertexDecomposable.lean  vertex decomposability for r = 1 and n = r + 1
HypercubeRips/Facets.lean              shedding vertices and facets for r ≥ 2 and n ≥ r + 2
HypercubeRips/Depth.lean               Theorem 6.4
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
