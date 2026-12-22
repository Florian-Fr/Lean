# Random complexes with free involution

> F. Frick, A. Newman, *Random complexes with free involution*,
> [arXiv:2210.11316](https://arxiv.org/abs/2210.11316).

This package formalizes, for the complexes `Z(G)` and `Z̃(G)` of a finite graph and for
`G ∼ G(n, n^{-α})`, Theorems 1 (1)–(4), 2 (5), 3, 6, 9 (1)–(4), 11, 17, 22, 23 and 28,
Corollaries 5 and 19, Lemmas 10, 12, 16, 18, 21, 24, 25 and 27, Claims 14 and 30, the case of
Theorem 13 that the paper uses and the examples of §1, with `|Z(C₅)|` homeomorphic to the Möbius
strip and `|Z(K₆ ∖ C₅)|` to `ℝP²`; Theorems 7 and 8 are taken from TauCeti, and Conjecture 4 and
the questions of §8 are stated. The remaining statements are listed under "Not formalized".
Lemmas 12 and 27 are stated with an additional hypothesis each, described under "Differences from
the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`RandomInvolution`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 (1)–(2) | `theorem_1_1`, `theorem_1_2` | [`Theorem9.lean`](RandomInvolution/Theorem9.lean) |
| Theorem 1 (1)–(3), through the double cover | `pi_one_Z_of_simplyConnected`, `homotopyGroup_Z_equiv` | [`Homotopy.lean`](RandomInvolution/Homotopy.lean) |
| Theorem 1 (1)–(2), from `CommonNbhdConn G d` | `theorem_1_1_of_commonNbhdConn`, `theorem_1_2_of_commonNbhdConn`, `theorem_1_2_of_isNConnected` | [`Consequences.lean`](RandomInvolution/Consequences.lean) |
| Theorem 1 (3) | `theorem_1_3` | [`Theorem9Rational.lean`](RandomInvolution/Theorem9Rational.lean) |
| Theorem 1 (3), deterministic step | `theorem_1_3_of_isNConnected` | [`RationalHomotopy.lean`](RandomInvolution/RationalHomotopy.lean) |
| Theorem 1 (4) | `theorem_1_4`, `theorem_1_4_singular` | [`ZHomology.lean`](RandomInvolution/ZHomology.lean), [`ZSingularHomology.lean`](RandomInvolution/ZSingularHomology.lean) |
| Proof of Theorem 1 (4), `f_i(Z̃) = 2 f_i(Z)` | `faceCount_eq_two_mul` | [`ZHomology.lean`](RandomInvolution/ZHomology.lean) |
| Theorem 2 (5) (Kahle), for `d ≥ 0` and `α > 1/(d + 1)` | `theorem_2_5`, `TopComb.RandomGraph.whp_hZero_induced` | [`Theorem26Weak.lean`](RandomInvolution/Theorem26Weak.lean), [`SmallSubgraphs.lean`](../../lib/TopComb/Probability/RandomGraph/SmallSubgraphs.lean) |
| Theorem 3 | `theorem_3` | [`Theorem9.lean`](RandomInvolution/Theorem9.lean) |
| Theorem 3, deterministic half | `theorem_3_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Theorem 3, from `CommonNbhdConn G d` | `theorem_3_of_commonNbhdConn` | [`Consequences.lean`](RandomInvolution/Consequences.lean) |
| Corollary 5 | `corollary_5` | [`Theorem9.lean`](RandomInvolution/Theorem9.lean) |
| Corollary 5, deterministic half | `corollary_5_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Corollary 5, from `CommonNbhdConn G d` | `corollary_5_of_commonNbhdConn` | [`Consequences.lean`](RandomInvolution/Consequences.lean) |
| §1, `Z(C₅)` and `Z(K₆ ∖ C₅)` | `zfaces_cycleGraph_five`, `zfaces_k6MinusC5` | [`Examples.lean`](RandomInvolution/Examples.lean) |
| §1, `Z(C₅)` triangulates the Möbius strip | `zpoints_cycleGraph_five_homeomorph` | [`MobiusStrip.lean`](RandomInvolution/MobiusStrip.lean) |
| Proof of §1, the map from the square onto `|Z(C₅)|` and its fibers | `mobF_mem`, `exists_mobF_eq`, `mobF_eq_iff`, `mobSq_eq_iff` | [`MobiusStrip.lean`](RandomInvolution/MobiusStrip.lean) |
| §1, `Z(K₆ ∖ C₅)` triangulates `ℝP²` | `zpoints_k6MinusC5_homeomorph`, `TopComb.Embedding.hemiIcosahedronHomeomorph` | [`Triangulations.lean`](RandomInvolution/Triangulations.lean), [`HemiIcosahedron.lean`](../../lib/TopComb/Embedding/HemiIcosahedron.lean) |
| Theorem 6 (Garland, Ballmann–Świątkowski) | `TopComb.SetChain.garland_gap`, `TopComb.SetChain.garland` | [`Garland.lean`](../../lib/TopComb/Simplicial/Garland.lean) |
| Theorem 7 (Hurewicz) | `HomotopyGroup.hurewiczAddEquiv`, `TauCeti.HurewiczOne.hurewiczAddEquiv` | [`Absolute.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Absolute.lean), [`One/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/One/Basic.lean) |
| Theorem 8 | `IsCoveringMap.homotopyGroupPiMulEquiv` | [`Covering.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/Topology/Homotopy/HomotopyGroup/Covering.lean) |
| Theorem 9 (1) | `theorem_9_1` | [`Theorem9.lean`](RandomInvolution/Theorem9.lean) |
| Theorem 9 (1), from `CommonNbhdConn G d` | `theorem_9_1_of_commonNbhdConn` | [`Consequences.lean`](RandomInvolution/Consequences.lean) |
| Proof of Theorem 9 (1), hypotheses of Lemma 12 | `wop_commonNbr_nonempty`, `wop_commonLink_connected` | [`CommonLink.lean`](RandomInvolution/CommonLink.lean) |
| Theorem 9 (2) | `theorem_9_2`, `wop_rat_homology_vanishing` | [`Theorem9Rational.lean`](RandomInvolution/Theorem9Rational.lean) |
| Theorem 9 (2), deterministic step | `theorem_9_2_of_isNConnected`, `ztilde_isAddTorsion_homotopyGroup_of_rat_homology` | [`RationalHomotopy.lean`](RandomInvolution/RationalHomotopy.lean) |
| Proof of Theorem 9 (2), rational Hurewicz theorem | `TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology` | [`RationalHurewicz.lean`](../../lib/TopComb/Homotopy/RationalHurewicz.lean) |
| Theorem 9 (3) | `theorem_9_3` | [`Theorem9Rational.lean`](RandomInvolution/Theorem9Rational.lean) |
| Theorem 9 (4) | `theorem_9_4`, `theorem_9_4_singular` | [`ZtildeHomology.lean`](RandomInvolution/ZtildeHomology.lean), [`Theorem17Singular.lean`](RandomInvolution/Theorem17Singular.lean) |
| Lemma 10 | `lemma_10` | [`Quotient.lean`](RandomInvolution/Quotient.lean) |
| Theorem 11 | `theorem_11` | [`Quotient.lean`](RandomInvolution/Quotient.lean) |
| Theorem 11, the double cover | `theorem_11_cover` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| Lemma 12 | `lemma_12`, `lemma_12_exact` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean) |
| Theorem 13 (Björner), the case used | `TopComb.isConnBelow_poly_biSup_of_antiRel` | [`NerveConn.lean`](../../lib/TopComb/Connectivity/NerveConn.lean) |
| Claim 14 | `claim_14` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean) |
| §4, the law of the common link | `map_linkData_binomialRandom` | [`LinkLaw.lean`](RandomInvolution/LinkLaw.lean) |
| Lemma 16 | `lemma_16` | [`Lemma16Asymptotic.lean`](RandomInvolution/Lemma16Asymptotic.lean) |
| Theorem 17 | `theorem_17`, `theorem_17_hZero_printed` | [`Theorem17Singular.lean`](RandomInvolution/Theorem17Singular.lean), [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Theorem 17, deterministic form | `theorem_17_even_det`, `theorem_17_odd_det` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| Proof of Theorem 17, the link hypotheses | `wop_good`, `wop_ne`, `wop_side`, `wop_cross` | [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Proof of Theorem 17, links in the model `H` | `sideLk_eq`, `crossLk_eq`, `real_not_nonempty_bSet_le`, `real_not_hasGap_sideLk_le`, `real_not_hasGap_crossLk_le` | [`LinkGap.lean`](RandomInvolution/LinkGap.lean) |
| Proof of Theorem 17, singular and simplicial homology | `subsingleton_homology_iff_hZero`, `zt_eq_ztFaces` | [`Theorem17Singular.lean`](RandomInvolution/Theorem17Singular.lean) |
| Lemma 18 (Dochtermann–Newman, Hoffman–Kahle–Paquette) | `lemma_18`, `lemma_18_connected` | [`TwoParameter.lean`](RandomInvolution/TwoParameter.lean) |
| Lemma 18 for `G(n, p)` | `TopComb.RandomGraph.wop_hasGap` | [`Spectral.lean`](../../lib/TopComb/Probability/RandomGraph/Spectral.lean) |
| Corollary 19 | `corollary_19` | [`Corollary19.lean`](RandomInvolution/Corollary19.lean) |
| Proof of Corollary 19, Garland's method on the flag complex | `hZero_cliqueFaces_of_links` | [`Corollary19.lean`](RandomInvolution/Corollary19.lean) |
| Proof of Corollary 19, the law of a common neighbourhood and the graph inside it | `real_commonLinkIn_eq`, `real_mem_commonLinkIn_eq` | [`Corollary19.lean`](RandomInvolution/Corollary19.lean) |
| Proof of Corollary 19, the failure probabilities for one face | `real_commonLinkIn_eq_empty_le`, `real_not_hasGap_commonLinkIn_le` | [`Corollary19.lean`](RandomInvolution/Corollary19.lean) |
| Proof of Lemma 21, Garland's method on `Π_{k,ℓ}` | `hZero_piCx`, `acyc_piCx` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| Lemma 21 | `lemma_21` | [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Lemma 21, deterministic form | `lemma_21_det`, `lemma_21_even_det`, `lemma_21_odd_det` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| Theorem 22 (Bilu–Linial, Lemma 3.3) | `TopComb.BiluLinial.abs_eigenvalues_le`, `TopComb.BiluLinial.abs_quadForm_le` | [`BiluLinial.lean`](../../lib/TopComb/LinAlg/BiluLinial.lean) |
| Theorem 23 | `Expansion.theorem_23`, `Expansion.theorem_23_eigenvalue`, `Expansion.theorem_23_hasGap`, `Expansion.theorem_23_quadForm` | [`Expansion.lean`](RandomInvolution/Expansion.lean) |
| Lemma 24 | `lemma_24` | [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Lemma 25 | `lemma_25` | [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Lemma 27 | `lemma_27`, `lemma_27_example` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| Theorem 28 | `theorem_28_lower`, `theorem_28_upper_printed`, `theorem_28_upper_all` | [`Theorem28.lean`](RandomInvolution/Theorem28.lean), [`Theorem28Upper.lean`](RandomInvolution/Theorem28Upper.lean) |
| Theorem 28, second part where the face numbers concentrate | `theorem_28_upper`, `theorem_28_upper_two_d_two` | [`Theorem28.lean`](RandomInvolution/Theorem28.lean) |
| Proof of Theorem 28, second part: no faces where their expected number tends to `0`; the case `α (⌈i/2⌉ − 1) = 2`, `i` odd | `whp_faceCount_eq_zero`, `theorem_28_upper_boundary`, `splitCount_le_add_unsepCount`, `integral_unsepCount_le_rpow` | [`Theorem28Upper.lean`](RandomInvolution/Theorem28Upper.lean) |
| Theorem 28 for `Z` | `theorem_28_lower_Z`, `theorem_28_upper_Z_all`, `theorem_28_upper_Z` | [`ZHomology.lean`](RandomInvolution/ZHomology.lean), [`Theorem28Upper.lean`](RandomInvolution/Theorem28Upper.lean) |
| Theorem 28 with overwhelming probability: the first part as printed; the second part when `α (⌈(i+1)/2⌉ − 1) ≤ 2` and `α (⌊(i+1)/2⌋ − 1) ≤ 1`, in particular at `i = 2d + 2` for `α < 1/d` | `theorem_28_lower_wop`, `theorem_28_upper_wop`, `theorem_28_upper_two_d_two_wop` | [`Theorem28Overwhelming.lean`](RandomInvolution/Theorem28Overwhelming.lean) |
| Theorem 28 for `Z` with overwhelming probability | `theorem_28_lower_Z_wop`, `theorem_28_upper_Z_wop`, `theorem_28_upper_two_d_two_Z_wop` | [`Theorem28Overwhelming.lean`](RandomInvolution/Theorem28Overwhelming.lean) |
| Proof of Theorem 28 with overwhelming probability: lower tails of the face numbers by Janson's inequality, upper tails by high moments of clique counts | `wop_faceCount_lower`, `wop_splitCount_lower`, `wop_pairCount_lower`, `wop_crossCount_le`, `wop_faceCount_le` | [`Theorem28Overwhelming.lean`](RandomInvolution/Theorem28Overwhelming.lean) |
| §8, positive answer to Question 29 | `question_29` | [`Bipartite.lean`](RandomInvolution/Bipartite.lean) |
| Claim 30 | `claim_30`, `real_cross_eq_zero` | [`Bipartite.lean`](RandomInvolution/Bipartite.lean) |

**Not formalized:** Theorem 1 (5) and Theorem 9 (5), which rest on Theorem 26; Theorem 2 (1)–(4)
(Kahle), cited for comparison and not used; Theorem 13 in its general form, of which only the case
used is formalized; Theorem 26, whose proof lifts the cited collapsibility of `X(n, n^{-α})`
(Malen) through Lemma 27, which holds only with the additional hypothesis described under
"Differences from the paper"; and Conjecture 4 and the first question of §8, which are open and
stated as `Conjecture4` and `QuestionIntegerVanishing`.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| no edge between two vertex sets | `Sep` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| flag complex `Ḡ` | `cliques` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| separated deleted join `X^{*2}_{Δ̄}` of a family of faces | `sepJoin` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| graph of `Z̃(G)` with its involution; `Z̃(G) = Ḡ^{*2}_{Δ̄}` | `sepRel`, `sepData`, `faces_sepData` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| `|Z̃(G)|` and its free involution `ι` | `Ztilde`, `iota` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| faces of `Z̃(G)/(ℤ/2)` | `quotFaces` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| number of edges of a triangle | `triangleEdges` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| `Z(G)` and `|Z(G)|` | `Zfaces`, `Zpoints` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| `Z(G)` as an abstract simplicial complex and its coordinate realization | `zCx`, `Zpoints_eq_range`, `zpointsHomeomorphRealization` | [`ZSingularHomology.lean`](RandomInvolution/ZSingularHomology.lean) |
| quotient map `|Z̃(G)| → |Z(G)|` | `proj` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| separated deleted join of a complex | `sepJoinCx` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| `Σ_f` | `sigmaF` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| graph of `Z̃(G)` as a `SimpleGraph`, antipodal vertices, sets without an antipodal pair | `ztGraph`, `antipodal`, `TopComb.NerveConn.Adm` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean), [`NerveConn.lean`](../../lib/TopComb/Connectivity/NerveConn.lean) |
| induced subcomplex `X[W]` of the clique complex `X = Ḡ`, with `∅` | `TopComb.SetChain.cliqueFaces` | [`FlagVanishing.lean`](../../lib/TopComb/Simplicial/Homology/FlagVanishing.lean) |
| clique complex on a vertex set, common neighbours of a set of vertices | `TopComb.CliqueConn.cliqueCx`, `TopComb.CliqueConn.commonNbhd` | [`CliqueConn.lean`](../../lib/TopComb/Connectivity/CliqueConn.lean) |
| `|Z̃(G)|` as the polyhedron of the clique complex of `ztGraph G` | `ztildeHomeomorph`, `cliqueCx_ztGraph` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean) |
| deleted join of a simplex (boundary of the cross-polytope) | `crossGraph`, `mem_cliqueCx_crossGraph` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean) |
| the common neighbourhood property of the proof of Theorem 9 (1) | `CommonNbhdConn` | [`Consequences.lean`](RandomInvolution/Consequences.lean) |
| spectral gap `λ₂` of a finite graph (variational) | `TopComb.Spectral.gap`, `TopComb.Spectral.HasGap` | [`Garland.lean`](../../lib/TopComb/Simplicial/Garland.lean) |
| graph of the link `lk(σ)` | `TopComb.SetChain.linkGraph` | [`Garland.lean`](../../lib/TopComb/Simplicial/Garland.lean) |
| two-parameter random graph `G(n; p₀, p₁)` | `twoParam` | [`TwoParameter.lean`](RandomInvolution/TwoParameter.lean) |
| the vertices of `T` adjacent to every vertex of `A` (for `T = S ∖ A`, the vertices of the link of `A` in `Ḡ[S]`) | `commonLinkIn` | [`Corollary19.lean`](RandomInvolution/Corollary19.lean) |
| `H̃_k(X; R) = 0` for a complex given by its faces | `TopComb.SetChain.HZero` | [`SetChains.lean`](../../lib/TopComb/Simplicial/Homology/SetChains.lean) |
| `n^{-α}`, "with high probability", "with overwhelming probability" | `TopComb.RandomGraph.pw`, `TopComb.RandomGraph.WHP`, `TopComb.RandomGraph.WOP`, `TopComb.RandomGraph.SuperPolySmall` | [`Basic.lean`](../../lib/TopComb/Probability/RandomGraph/Basic.lean) |
| Definition 15, `H(n, p_A, p_B, p_eA, p_eB, p_eAB)` | `Slot`, `auxMeasure`, `AuxNonempty`, `AuxConnected` | [`AuxModel.lean`](RandomInvolution/AuxModel.lean) |
| `H(n, p_A, p_B, q)` with `p_A = q^k (1 − q)^ℓ`, `p_B = q^ℓ (1 − q)^k` | `linkModel`, `sideProb` | [`Lemma16Asymptotic.lean`](RandomInvolution/Lemma16Asymptotic.lean) |
| the sets `A`, `B` and the graph on `A ∪ B` of §4 | `Rest`, `linkSlot`, `linkGraph`, `linkData` | [`LinkLaw.lean`](RandomInvolution/LinkLaw.lean) |
| graph of `Z̃(G)`; common neighbours and the graph on `lk(v₁) ∩ ⋯ ∩ lk(v_t)`; no antipodal pair | `sepGraph`, `commonNbr`, `commonLink`, `NoAntipodal` | [`CommonLink.lean`](RandomInvolution/CommonLink.lean) |
| face `{+v : v ∈ P} ∪ {−u : u ∈ U}` of `Z̃(G)` | `IsSplitFace` | [`FaceCount.lean`](RandomInvolution/FaceCount.lean) |
| number of faces of `Z̃(G)` with `k` plus and `ℓ` minus vertices | `splitCount` | [`FaceCount.lean`](RandomInvolution/FaceCount.lean) |
| `f_{m−1}(Z̃(G))`, the number of faces with `m` vertices | `faceCount` | [`Theorem28.lean`](RandomInvolution/Theorem28.lean) |
| the number of faces of `Z(G)` with `m` vertices | `zFaceCount` | [`ZHomology.lean`](RandomInvolution/ZHomology.lean) |
| the number of pairs of a `(k + 1)`-clique and a `k`-clique that meet or are joined by an edge | `unsepCount` | [`Theorem28Upper.lean`](RandomInvolution/Theorem28Upper.lean) |
| `Z̃(G)` and `Z(G)` as families of faces with `∅`, for simplicial homology | `ztFaces`, `zFaces` | [`ZtildeHomology.lean`](RandomInvolution/ZtildeHomology.lean), [`ZHomology.lean`](RandomInvolution/ZHomology.lean) |
| complex with given facets; facets of the 5-vertex Möbius strip and of `ℝP²₆`; `K₆ ∖ C₅` | `generated`, `mobiusFacets`, `rp2Facets`, `k6MinusC5` | [`Examples.lean`](RandomInvolution/Examples.lean) |
| the Möbius strip: the unit square with `(0, t)` glued to `(1, 1 − t)` | `MobiusStrip`, `mobiusSetoid`, `MobRel` | [`MobiusStrip.lean`](RandomInvolution/MobiusStrip.lean) |
| the piecewise affine map from the square to `|Z(C₅)|` and the induced map | `mobF`, `mobSq`, `mobToZ` | [`MobiusStrip.lean`](RandomInvolution/MobiusStrip.lean) |
| random bipartite graph of §8: `|B| = ⌊n^{1−ε}⌋`, `p = 1 − n^{-ε}`, `e(U, V)` | `bSize`, `qProb`, `cross` | [`Bipartite.lean`](RandomInvolution/Bipartite.lean) |
| Question 29 | `Question29` | [`Bipartite.lean`](RandomInvolution/Bipartite.lean) |
| Conjecture 4; the two questions of §8 | `Conjecture4`; `QuestionIntegerVanishing`, `QuestionMissingGroup` | [`OpenProblems.lean`](RandomInvolution/OpenProblems.lean) |
| elementary collapse, collapse | `PreAbstractSimplicialComplex.IsFreePair`, `PreAbstractSimplicialComplex.CollapsesTo` | [`ElementaryCollapse.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/SimplicialComplex/ElementaryCollapse.lean), [`Collapse/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean) |
| bipartition `X`, `Y = Xᶜ`; `e(U, W)`; average degree and standard deviation of the degrees on a side; `⟨D^{-1/2} A D^{-1/2} g, g⟩` (Theorem 23) | `Expansion.IsBipartition`, `Expansion.edges`, `Expansion.avgDeg`, `Expansion.stdDev`, `Expansion.normAdjForm` | [`Expansion.lean`](RandomInvolution/Expansion.lean) |
| `Z̃(G)` on the ordered vertex type `V ⊕ₗ V`: faces `P * M` (`SetChain.jf P M`) and `∅` | `InZt`, `zt` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| Definition 20, `Π_{k,ℓ}` | `piCx` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| extensions of `P * M` on the minus side; the graphs of the links of faces of `Π_{k,ℓ}` | `bSet`, `sideLk`, `crossLk` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| the link hypotheses of the deterministic Theorem 17 | `Good` | [`PiComplex.lean`](RandomInvolution/PiComplex.lean) |
| the graph of `H` inside `B`, and between `A` and `B` | `auxSide`, `auxCross` | [`LinkGap.lean`](RandomInvolution/LinkGap.lean) |
| `Z̃(G)` as a TauCeti complex on `V ⊕ₗ V`, homeomorphic to `|Z̃(G)|` | `ztCx`, `ztildeHomeomorphLex`, `cxFaces_ztCx` | [`Theorem17Singular.lean`](RandomInvolution/Theorem17Singular.lean) |

**Complexes and realizations.** `G` is a `SimpleGraph` on a finite type `V`. A face is a nonempty
finite set of vertices, as in Mathlib's and TauCeti's simplicial complexes; the empty face of the
paper's complexes is left out, and `sepJoin`, `cliques` and `sigmaF` contain `∅` where the paper's
constructions use it. The plus vertices `(v, +1)` are `Sum.inl v` and the minus vertices
`(v, −1)` are `Sum.inr v`, in `TopComb.Signed.Label V = V ⊕ V`. The realizations are the paper's
model in `ℝⁿ`: `Ztilde G` is the set of probability vectors on `V ⊕ V` whose support is a face of
`Z̃(G)` (the library's `TopComb.FlagComplex.points` of the graph `sepData G`), and `Zpoints G` the
set of probability vectors on `V` whose support is a face of `Z(G)`. The involution `iota G`
exchanges the coordinates of `v⁺` and `v⁻`, and `proj G` adds them.

**`Z(G)`.** `Zfaces G` consists of the nonempty sets `τ` such that any three distinct vertices of
`τ` span an odd number of edges of `G` (`triangleEdges`). Sets of one or two vertices are faces,
so the 1-skeleton is complete.

**Double cover.** "Double cover" is expressed by Mathlib's `IsQuotientCoveringMap (proj G) ℤˣ`, a
principal `ℤˣ`-cover, for the action of `ℤˣ` in which `-1` acts by `iota G`
(`TopComb.OrbitCover.signs`).

**Links and connectivity.** `Z̃(G)` is a flag complex, so the link of a vertex is the clique
complex of its neighbourhood and `lk(v₁) ∩ ⋯ ∩ lk(v_t)` is the clique complex
`cliqueCx (ztGraph G) (commonNbhd (ztGraph G) univ S)` (`TopComb.CliqueConn`) of the common
neighbourhood of `S = {v₁, …, v_t}`. `TopComb.Nerve.Poly P` is the polyhedron of a precomplex `P`.
Connectivity is `TopologicalSpace.IsConnBelow m X` (`X` nonempty and `π_k(X)` trivial for
`k < m`), so `d`-connected reads `IsConnBelow (d + 1)`; for `Z̃(G)` the results use
`TopologicalSpace.IsNConnected d` (`isNConnected_Ztilde_iff`).

**Collapses.** Lemma 27 uses TauCeti's `PreAbstractSimplicialComplex` (downward closed families of
nonempty finite sets), its free pairs `IsFreePair` and its collapses `CollapsesTo` (finite
sequences of elementary collapses). Removing the free pair `(f, f ∪ {v})` from `X` is
`deletion X f`.

**Homology of a complex given by its faces.** For Theorem 6 a complex is a family `S` of finite
subsets of a linearly ordered vertex type, closed under subsets (it contains `∅` when it is
nonempty, as in the paper's definition of a simplicial complex). `TopComb.SetChain.HZero R S k`
says that every simplicial `k`-cycle of `S` with coefficients in `R` is a boundary, for the
augmented boundary that sends a vertex to `∅`; this is the vanishing of the reduced homology
`H̃_k(S; R)`. For a TauCeti complex `K` and `k ≥ 1` it is equivalent to the vanishing of the
singular homology of the realization `|K|`
(`TopComb.SetChain.isZero_singularHomology_iff_hZero`).

For the quotient complex, `cxFaces_zCx` identifies the faces of `zCx G`, together with `∅`,
with `zFaces G`. The homeomorphism `zpointsHomeomorphRealization` identifies `Zpoints G` with
the realization of `zCx G` through barycentric coordinates. For every commutative ring `R` and
every `k ≥ 1`, `subsingleton_homology_Z_iff_hZero_of_pos` identifies
`Subsingleton (((TauCeti.singularChains R).obj (TopCat.of (Zpoints G))).homology k)` with
`SetChain.HZero R (zFaces G) k`. The comparison concerns positive degrees, where ordinary and
reduced homology agree.

**Spectral gap.** `TopComb.Spectral.gap G` is the infimum of the Rayleigh quotients
`∑_{uv ∈ E} (f u − f v)² / ∑_v deg v · f(v)²` over the functions `f` with
`∑_v deg v · f(v) = 0` and nonzero denominator. For a graph without isolated vertices this is the
second smallest eigenvalue of the normalized Laplacian `I − D^{-1/2} A D^{-1/2}` (the
substitution `g = D^{1/2} f`); the eigenvalue form is not formalized and is not used.
`TopComb.Spectral.HasGap G μ` is the inequality `μ · ∑ deg · f² ≤ ∑_{uv ∈ E} (f u − f v)²` for
these `f`, which holds exactly for `μ ≤ gap G` (`TopComb.Spectral.hasGap_iff_le_gap`). The link
graph `TopComb.SetChain.linkGraph S σ` is a graph on the whole vertex type: two vertices
`u ≠ v` outside `σ` are adjacent iff `σ ∪ {u, v} ∈ S`, and the vertices outside the link are
isolated, which does not change the Rayleigh quotients.

**Two-parameter random graph.** `twoParam n p₀ p₁` is a probability measure on the graphs on
`Fin n`: a vertex set `S` is chosen by keeping each vertex independently with probability `p₀`,
and the graph is `G(S, p₁)`; the vertices outside `S` are isolated vertices of the graph on
`Fin n`. Isolated vertices do not change `TopComb.Spectral.HasGap`
(`TopComb.Spectral.hasGap_of_induce`), so the spectral gap is the one of the graph on `S`.
"With overwhelming probability" is a failure probability `n^{-ω(1)}`
(`TopComb.RandomGraph.SuperPolySmall`).

**Random graphs.** `G(V, p)` is Mathlib's `SimpleGraph.binomialRandom V p`, a probability measure on
`SimpleGraph V`, and `G(n, p)` is `G(Fin n, p)`. `pw α n` is `n^{-α}` (clipped to `[0, 1]`, which
only matters for `n = 0`). `WOP p P` ("with overwhelming probability") says that the probability
of `¬ P n G` under `G(n, p n)` is superpolynomially small (`SuperPolySmall`: at most `n^{-M}` for
large `n`, for every `M`); `WHP p P` says that the probability of `P n G` tends to `1`.

**Definition 15.** `H(n, p_A, p_B, p_eA, p_eB, p_eAB)` is the measure `auxMeasure W p_A p_B p_eA
p_eB p_eAB` on pairs `(τ, H)` of a slot assignment `τ : W → Slot` (`A`, `B` or `out`, independent
with probabilities `p_A`, `p_B`, `1 − p_A − p_B`) and a graph `H` on the whole ground set `W`
(a finite type in place of `[n]`), whose pairs are independent given `τ`, with probability
`p_eA`, `p_eB`, `p_eAB` inside `A`, inside `B` and between `A` and `B`, and `0` at a vertex in
`out`. The paper's random graph on `A ∪ B` is the graph `H` induced on `{w | τ w ≠ out}`;
"nonempty" and "connected" are `AuxNonempty` and `AuxConnected` (Mathlib's `Connected`) of this
induced graph. The pair `(τ, H)` is kept because the graph alone does not determine which vertices
are in `A` and which in `B`.

**The law of the common link.** The sentence "the graph induced on
`lk(+v₁) ∩ ⋯ ∩ lk(−u_ℓ)` is a random graph sampled by" `H(n − k − ℓ, p^k (1 − p)^ℓ,
p^ℓ (1 − p)^k, p)` is `map_linkData_binomialRandom`: for disjoint `P = {v₁, …, v_k}` and
`U = {u₁, …, u_ℓ}` with `k + ℓ ≥ 1`, the image of `G(V, p)` under `G ↦ linkData G P U` (the slots
of the vertices of `V ∖ (P ∪ U)` and the graph described in §4) equals
`auxMeasure (Rest P U) (p^k (1 − p)^ℓ) (p^ℓ (1 − p)^k) p p (1 − p)`. That this outcome is the graph
of `Z̃(G)` induced on the common neighbours is `nonempty_commonNbr_of_auxNonempty` and
`connected_commonLink_of_auxConnected` (a surjective graph homomorphism onto the common link).

## Differences from the paper

**Examples of §1.** "`Z(C₅)` is the minimal triangulation of a Möbius strip" and "`Z(K₆ ∖ C₅)` is
the minimal triangulation of `ℝP²`" are stated as equalities of face families: `Zfaces` of the
5-cycle and of `K₆ ∖ C₅` are the complexes generated by the standard facet lists of the 5-vertex
Möbius strip and of the 6-vertex `ℝP²` (`mobiusFacets`, `rp2Facets`). The realizations are
homeomorphic to the Möbius strip, the unit square with `(0, t)` glued to `(1, 1 − t)`
(`zpoints_cycleGraph_five_homeomorph`), and to `ℝP²` (`zpoints_k6MinusC5_homeomorph`). That no
triangulation of the Möbius strip or of `ℝP²` has fewer vertices is not formalized. This reading is
confirmed by the author.

**Theorem 1.** The printed statement assumes `d ≥ 1` and `1/(d + 1) < α < 1/d`.
`theorem_1_1`, `theorem_1_2` and `theorem_1_3` assume `d ≥ 1` and `0 < α < 1/d`: the lower bound
`1/(d + 1) < α` is not used, and `α > 0` is assumed, as the paper implicitly does (it works with
`0 < α < 1`). This convention is confirmed by the author. `theorem_1_1` also states that `|Z(G)|` is
path-connected, which "`π₁(Z) = ℤ/2`" presupposes. The paper deduces (1)–(3) from Theorem 9 (1)–(2)
through the double cover; this deduction is formalized for a fixed graph `G`:
`pi_one_Z_of_simplyConnected` assumes that `|Z̃(G)|` is simply connected and concludes
`π₁(|Z(G)|, y) ≅ ℤ/2` at every basepoint `y`, and `homotopyGroup_Z_equiv` gives
`π_k(|Z̃(G)|, x) ≅ π_k(|Z(G)|, proj G x)` for every `k ≥ 2`. This version is confirmed by the
author. Part (4) is stated for the singular homology of `|Z(G)|` over `ℚ` and `ℤ`
(`theorem_1_4_singular`) and for the reduced simplicial homology of the face family `zFaces G` (the
faces of `Z(G)` and `∅`) over `ℚ` and `ℤ` (`theorem_1_4`); both have the printed range and also
allow `d = 0`.

**Theorem 3 and Corollary 5.** The printed statements hold with high probability for `Z̃(2n, p)`
and `G(n, p)`, `d ≥ 1` and `1/(d + 1) < α < 1/d`; `theorem_3` and `corollary_5` assume `d ≥ 1` and
`0 < α < 1/d`. `Z̃ ∼ Z̃(2n, p)` is `Z̃(G)` for `G ∼ G(n, p)`, as the paper defines it.
`theorem_3_of_isNConnected` and `corollary_5_of_isNConnected` give the conclusions for every finite
graph `G` such that `|Z̃(G)|` is `d`-connected (`TopologicalSpace.IsNConnected d`). This version
is confirmed by the author. In `corollary_5` the two cliques are nonempty and disjoint.

**Theorem 6.** The printed statement assumes that every face of dimension at most `d` lies in a
face of dimension `d` and that the link of every face of dimension `d − 2` is connected with
spectral gap larger than `1 − 1/d`, and concludes `H_{d−1}(X; ℚ) = 0`.
`TopComb.SetChain.garland_gap` has the same hypotheses without the connectedness of the links,
with the spectral gap defined variationally (see "Definitions"), and concludes the vanishing of the
reduced homology `H̃_{d−1}(S; ℚ)`, which is `H_{d−1}` for `d ≥ 2`; for `d = 1` it is reduced
`H̃₀`, as the paper implicitly uses it. `TopComb.SetChain.garland` uses the inequality form
`TopComb.Spectral.HasGap` and assumes only that every face of dimension `d − 1` lies in a face of
dimension `d`. The printed statement calls the spectral gap the "second-largest eigenvalue" of the
normalized Laplacian; the formalization uses the intended second smallest one. This reading is
confirmed by the author.

**Theorem 9.** The printed statement assumes `d ≥ 1` and `1/(d + 1) < α < 1/d`. `theorem_9_1`,
`theorem_9_2` and `theorem_9_3` assume `d ≥ 1` and `0 < α < 1/d`: the lower bound `1/(d + 1) < α`
is not used, and `α > 0` is assumed, as the paper implicitly does. This convention is confirmed by
the author. `G ∼ G(n, n^{-α})` is a graph on `Fin n` under Mathlib's `binomialRandom` with edge
probability `pw α n`. Parts (1) and (3) hold with overwhelming probability (`WOP`), which implies
with high probability (`WHP`). The deterministic part of (1), `theorem_9_1_of_commonNbhdConn`,
assumes the common neighbourhood property `CommonNbhdConn G d` that the paper derives from
Lemma 16 (common neighbours for sets of at most `2d + 1` signed vertices without an antipodal pair,
connected common links for such sets of `2d`) and a graph on at least `d + 2` vertices. In (2),
"`π_k ⊗ ℚ = 0`" is `IsAddTorsion` of the homotopy group written additively (every element has
finite order), which is equivalent (`TauCeti.isAddTorsion_iff_subsingleton_rat_tensorProduct`);
`H_i(Z̃; ℚ)` is the singular homology of `|Z̃(G)|` with coefficients in `ℚ`, and the degree `k` is
written `k + 1`. `theorem_9_2_of_isNConnected` assumes that `|Z̃(G)|` is `d`-connected and that
`H_i(|Z̃(G)|; ℚ) = 0` for `d + 1 ≤ i ≤ 2d − 2`. Part (4) is stated for the reduced simplicial
homology of the face family `ztFaces G` (the faces of `Z̃(G)` and `∅`) over `ℚ` and `ℤ`, with the
signed vertices ordered lexicographically (`theorem_9_4`), and for the singular homology of
`|Z̃(G)|` over `ℚ` and `ℤ` (`theorem_9_4_singular`); both have the printed range and also allow
`d = 0`.

**Lemma 12.** The printed lemma assumes `d ≥ 1`, `2|V| ≥ 2d + 4`, that sets of exactly `2d + 1`
vertices without an antipodal pair have a common neighbour, and that the common link of every set
of `2d` vertices without an antipodal pair is path-connected. "Path-connected" is read as nonempty
and path-connected; in the proof of Theorem 9 (1) it is the connectedness of the graph induced on
the common neighbours (`commonLink`). This reading is confirmed by the author. `lemma_12_exact` has
the printed hypothesis on sets of exactly `2d + 1` vertices and assumes in addition
`|V| ≥ 2d + 1`. The statement needs this hypothesis: for `d = 3` and the edgeless graph on `5`
vertices the printed hypotheses hold vacuously, but `Z̃(G)` is the graph `K_{5,5}` minus a perfect
matching, which is not simply connected. This correction is confirmed by the author. `lemma_12`
assumes common neighbours for such sets of at most `2d + 1` vertices and allows `d = 0`.

**Theorem 13.** The paper cites Björner's nerve theorem for covers of a regular CW complex: if
every nonempty intersection of `t` members is `(k − t + 1)`-connected, the complex and the nerve
have the same `π_i` for `i ≤ k`. `TopComb.isConnBelow_poly_biSup_of_antiRel` is the consequence
used in the paper, for finite unions `⋃_{i ∈ S} X_i` of subcomplexes whose nerve contains every
index set of size at most `c + 1` without an antipodal pair, for a pairing of the indices with
`X_i ∩ X_j = ∅` for antipodal `i`, `j`: if each such intersection over `t` indices is
`(c − t)`-connected and either some index of `S` is unpaired or `|S| ≥ 2c + 2`, then the union is
`(c − 1)`-connected. This version is confirmed by the author.

**Lemma 16.** `lemma_16` assumes `d ≥ 1` and `0 < α < 1/d`; the printed statement assumes
`α < 1/d`. It assumes `α > 0`, as the paper implicitly does (it works with `0 < α < 1`). This
convention is confirmed by the author. "With overwhelming probability" is a superpolynomially
small failure probability (`SuperPolySmall`).

**Theorem 17.** Homology is the rational singular homology of `|Z̃(G)|`, as
`Subsingleton (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i)`, and
equivalently, for `i ≥ 1`, the reduced simplicial homology `SetChain.HZero ℚ (zt G) i`
(`theorem_17_hZero_printed`, `subsingleton_homology_iff_hZero`). `theorem_17` has the printed
ranges (`α < 1/d` for `H_{2d}`, `α < 1/(d + 1)` for `H_{2d−1}`) and assumes `α > 0`, as the paper
implicitly does. This convention is confirmed by the author. The deterministic form
(`theorem_17_even_det`, `theorem_17_odd_det`) assumes the link hypotheses `Good G d μ` with
`μ > 1 − 1/(2d + 1)`.

**Lemma 18.** The printed statement, cited from Dochtermann–Newman and Hoffman–Kahle–Paquette,
assumes `n p₀ → ∞` and `p₀ p₁ = ω(log n / n)` and concludes that for every `M ≥ 0` and `ε > 0`,
for `n` large, `λ₂ ≥ 1 − ε` with probability at least `1 − (n p₀)^{-M}`, and that the graph is
connected with high probability. `lemma_18` assumes `n p₀ p₁ ≥ n^c` for some `c > 0` and all
large `n`, which holds in every application of Lemma 18 in the paper, and concludes that the
failure probability is `n^{-ω(1)}`, which is at most `(n p₀)^{-M}`. This version is confirmed by
the author. A spectral gap is read as `TopComb.Spectral.HasGap`, which ignores isolated vertices
and holds for every bound for an edgeless graph; so `lemma_18`, `lemma_24` and `lemma_25` do not
assert that the graph is connected or nonempty. This reading is confirmed by the author.

**Lemma 18, connectivity.** The printed statement concludes that `G(n; p₀, p₁)` is connected with
high probability. `lemma_18_connected` has the hypothesis `n p₀ p₁ ≥ n^c` of `lemma_18` and states
that the graph `G(S, p₁)` on the random vertex set `S` is connected with probability
`1 − n^{-ω(1)}`, averaged over `S` as in the definition of `twoParam` (the vertices outside `S` are
isolated vertices of the graph on `[n]`). This reading is confirmed by the author.

**Corollary 19.** The printed statement assumes `p₀ n → ∞` and `p₀ p₁ = ω((log n / n)^{1/d})` and
concludes that with overwhelming probability the flag complex of `G(n; p₀, p₁)` is `(d −
1)`-rationally homologically connected. `corollary_19` assumes `n (p₀ p₁)^d ≥ n^c` for some `c > 0`
and all large `n`, the regime of `lemma_18`, which implies both printed hypotheses for `d ≥ 1`. It
concludes that `H̃_k(Ḡ[S]; ℚ) = 0` for every `k < d` (`TopComb.SetChain.HZero`) with failure
probability `n^{-ω(1)}`, where `Ḡ[S] = TopComb.SetChain.cliqueFaces G S` is the flag complex of `G`
on its random vertex set `S`. As in `lemma_18_connected`, the failure probability is averaged over
the choice of `S`: the flag complex of the graph on `Fin n` given by `twoParam` would also contain
the vertices outside `S`, as isolated vertices. This reading is confirmed by the author.

**Lemma 21.** `lemma_21` is stated for rational simplicial chains of `zt G`: every `2d`-cycle `z`
(chains with `2d + 1` vertices) has a `w` with `z − ∂w` supported in `Π_{d+1,d+1}`, and every
`(2d − 1)`-cycle one with `z − ∂w` supported in `Π_{d+1,d} ∪ Π_{d,d+1}`, both for `0 < α < 1/d`
(the printed second part assumes `α < 1/(d + 1)`). The proof does not use Corollary 19
(`corollary_19`): the acyclicity of the links of large plus or minus parts is proved by its
argument for these links (`acyc_link`). This version is confirmed by the author.

**Theorem 22.** The `O(·)` statement is made explicit: for a real symmetric matrix with row
`ℓ₁`-norms at most `K`, diagonal entries at most `β` in absolute value and
`|uᵀ A v| ≤ ε ‖u‖ ‖v‖` for `0/1` vectors with disjoint supports (written as
`|∑_{k ∈ U, l ∈ W} A_{kl}| ≤ ε √(|U| |W|)` for disjoint sets `U`, `W`), every eigenvalue is at most
`β + ε (66 + 32 log₂(K/ε))` in absolute value, assuming `0 < ε ≤ K`
(`TopComb.BiluLinial.abs_eigenvalues_le`). The diagonal bound `β` is a separate parameter
instead of `O(ε (log(K/ε) + 1))`. The quadratic-form bound
`|xᵀ A x| ≤ (β + 32 ε (t + 1) + 2 K / 2ᵗ) ‖x‖²` holds for every `t ∈ ℕ` and needs no relation
between `ε` and `K` (`TopComb.BiluLinial.abs_quadForm_le`). This version is confirmed by the author.

**Theorem 23.** The constant `C` is made explicit. `G` is a finite graph with a bipartition `X`,
`Y = Xᶜ` (`IsBipartition`), both sides nonempty; instead of the maximum and minimum degrees `Δ(G)`,
`δ(G)`, `δ(X)`, `δ(Y)` any upper bound `Δ` and positive lower bounds `δ`, `δX`, `δY` of the degrees
may be used. The hypothesis `|e(U, V) − |U| |V| c̄ / |X|| ≤ ε √(|U| |V|)` is assumed for `U ⊆ X`,
`V ⊆ Y`, as printed. With `λ = ε (130 + 64 log₂(K/ε)) / δ(G) + 2 σ_X σ_Y / (δ(X) δ(Y))`,
`K = Δ(G) + d̄ + c̄` and `0 < ε ≤ K`, `Expansion.theorem_23_hasGap` states that the spectral gap
is at least `1 − λ` (`TopComb.Spectral.HasGap G (1 − λ)`), `Expansion.theorem_23` bounds
`|⟨D^{-1/2} A D^{-1/2} g, g⟩| ≤ λ ‖g‖²` for every `g` orthogonal to `D^{1/2} 1_X` and
`D^{1/2} 1_Y`, and `Expansion.theorem_23_eigenvalue` gives `|1 − ν| ≤ λ` for every eigenvalue `ν`
of the normalized Laplacian with such an eigenvector. The printed numerator reads
`C ε log(K/ε) + C`; the formalization uses the intended `C ε (log(K/ε) + 1)`, as in Theorem 22.
This reading is confirmed by the author. The version for an arbitrary number `t` of dyadic levels
in Theorem 22, with `(64 ε (t + 1) + 2 K / 2ᵗ) / δ(G)` in place of the first term, needs no
relation between `ε` and `K` (`Expansion.theorem_23_quadForm`).

**Lemmas 24 and 25.** The model `H(n − 2d, p_A, p_B, 0, 0, 1 − n^{-α})` is read through
`linkModel (Fin (n − 2d)) (pw α n) d d` (resp. `linkModel (Fin (n − (2d − 1))) (pw α n) (d − 1) d`),
whose graph inside `A` and inside `B` is discarded: the statement is about the bipartite graph
between `A` and `B` (`auxCross`), whose law is the same. "Spectral gap of the normalized Laplacian
larger than `1 − δ`" is `Spectral.HasGap (auxCross x) (1 − δ)` (gap at least `1 − δ`), and "with
overwhelming probability" a superpolynomially small failure probability. `lemma_24` and `lemma_25`
assume `α > 0`, as the paper implicitly does. This convention is confirmed by the author.

**Lemma 27.** The printed statement lifts every elementary collapse `(f, f ∪ {v})` of `X` to a
collapse of `X^{*2}_{Δ̄}` onto `(X ∖ {f, f ∪ {v}})^{*2}_{Δ̄}`. `lemma_27` assumes in addition
`Σ_f = Σ_{f ∪ {v}}` (`sigmaF`), and the separation in both separated deleted joins is taken in a
fixed graph `G`, for instance the graph of `X`; `X` is any complex on the vertex set of `G`. The
printed statement needs this hypothesis: for the path `0 – 1 – 2`, its clique complex `X` and the
free pair `({0}, {0, 1})`, the complex `X^{*2}_{Δ̄}` is a hexagon, which has no free pair, while
`(X ∖ {{0}, {0, 1}})^{*2}_{Δ̄}` consists of two disjoint edges; here `Σ_{{0}} = {∅, {2}}` and
`Σ_{{0, 1}} = {∅}` (`lemma_27_example`). This correction is confirmed by the author.

**Theorem 28.** `faceCount m G` and `zFaceCount m G` are the numbers of faces of `Z̃(G)` and of
`Z(G)` with `m` vertices, so the paper's `f_{i−1}` and `f_i` are `faceCount i` and
`faceCount (i + 1)`. "`f_i ≫ f_{i−1}`" is read as: for every `γ` below the exponent gap,
`n^γ f_{i−1} ≤ f_i` (gap `1 − α ⌊i/2⌋`, for `α d < 1` and `i ≤ 2d + 1`); "`f_i ≪ f_{i−1}`" is
read as `n^γ f_i ≤ f_{i−1}` (gap `α ⌊i/2⌋ − 1`). In this reading the form "with overwhelming
probability" does not hold where the expected face numbers tend to `0`. This reading is
confirmed by the author. With overwhelming probability, as printed, the first part is
`theorem_28_lower_wop`. The second part with overwhelming probability, `theorem_28_upper_wop`,
assumes in addition `α (⌈(i+1)/2⌉ − 1) ≤ 2` and `α (⌊(i+1)/2⌋ − 1) ≤ 1`. These hold for
`i = 2d + 2` when `d ≥ 1` and `α < 1/d` (`theorem_28_upper_two_d_two_wop`), the case used for
Theorem 9 (4). In the rest of the printed range additional details are needed for the form with
overwhelming probability: a `k`-clique whose expected number tends to `0` occurs with
polynomially small probability, and with it about as many faces of split `(k, i + 1 − k)` as
there are `(i + 1 − k)`-cliques. With high probability, `theorem_28_upper_all` holds for every
`i ≥ 1` and `α > 0`; `theorem_28_upper_printed` has the printed hypotheses `1/(d + 1) < α` and
`i ≥ 2d + 2`, under which the gap is positive.
`theorem_28_upper` assumes in addition `α (⌈i/2⌉ − 1) < 2`, where both face numbers concentrate;
this holds for `i = 2d + 2` when `α < 1/d` (`theorem_28_upper_two_d_two`), the case used for
Theorem 9 (4). Where `α (⌈i/2⌉ − 1) ≥ 2`, the face numbers do not concentrate: with high
probability `f_i = 0`, except when `i` is odd and `α (⌈i/2⌉ − 1) = 2`, where the expected value of
`f_i` is bounded and `f_{i−1}` is of order `n` as soon as `f_i > 0` (`theorem_28_upper_boundary`).
The forms for `Z(G)`, `theorem_28_lower_Z`, `theorem_28_upper_Z` and `theorem_28_upper_Z_all`,
assume `i ≥ 1`.

**Question 29 and Claim 30.** The random bipartite graph with sides `A`, `B` is the bipartite part
of `G(A ⊔ B, p)` on `Fin (n + m)` (the edges between `A` and `B` are independent with probability
`p`); `m ≈ n^{1−ε}` is read as `m = ⌊n^{1−ε}⌋`, and "with overwhelming probability" as a
superpolynomially small failure probability. The paper answers Question 29 positively for
`ε < 1/2`; `question_29` gives the positive answer for every `0 ≤ ε < 1`, with `δ = 1/4` and
`K = 1` (see "Beyond the paper"). In Claim 30, `e(U, B)` is read as `e(U, V)`, and
"`≥ exp(−o(n))`" as: for every `c > 0`, at least `e^{−c n}` for all large `n`; the sets `U`, `V`
do not depend on `δ` and `K`. These readings are confirmed by the author.

**§8.** Conjecture 4 and the questions of §8 are stated as propositions (`Conjecture4`,
`QuestionIntegerVanishing`, `QuestionMissingGroup`); homology in both questions is the reduced
simplicial homology of `ztFaces G`. The first question is read as: with high probability
`H̃_k(Z̃(G); ℤ) = 0` for `k ≤ 2d − 2` and `k = 2d` (the groups of Theorem 9 (2)–(3)). This reading
is confirmed by the author. The second question is answered positively by
`questionMissingGroup_true`, through Garland's method (see "Beyond the paper").

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Corollary 5 with nonempty, disjoint cliques | `corollary_5_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Fibers of `|Z̃(G)| → |Z(G)|` are the orbits of `ι` | `proj_eq_iff` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| Meshulam's theorem on clique complexes | `TopComb.isConnBelow_cliqueCx_meshulam` | [`CliqueConn.lean`](../../lib/TopComb/Connectivity/CliqueConn.lean) |
| Kahle's Lemma 4.2 with an antipodal pairing | `TopComb.isConnBelow_cliqueCx_of_commonNbhd` | [`CliqueConn.lean`](../../lib/TopComb/Connectivity/CliqueConn.lean) |
| Lemma 12 with connected common neighbourhood graphs | `isNConnected_Ztilde_of_connected` | [`Connectivity.lean`](RandomInvolution/Connectivity.lean) |
| Collapsing a family of pairs in order of rank | `collapsesTo_deleteAll` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| Lemma 16 with explicit bounds, uniformly in the ground set | `lemma_16_nonempty_uniform`, `lemma_16_connected_uniform` | [`Lemma16Asymptotic.lean`](RandomInvolution/Lemma16Asymptotic.lean) |
| Finite-`n` bounds for `H`: one side empty, disconnected | `aux_real_not_nonempty_le`, `aux_real_not_connected_le_asym`, `aux_real_not_connected_le_sym` | [`Lemma16.lean`](RandomInvolution/Lemma16.lean) |
| `H` is a probability measure | `isProbabilityMeasure_auxMeasure` | [`AuxModel.lean`](RandomInvolution/AuxModel.lean) |
| `K(A, n)` spaces of torsion groups are rationally acyclic | `TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf` | [`RationalHurewicz.lean`](../../lib/TopComb/Homotopy/RationalHurewicz.lean) |
| Theorem 17, `H_{2d−1}(Z̃; ℚ) = 0` for `α < 1/d` | `theorem_17_of_lt`, `theorem_17_hZero` | [`Theorem17Singular.lean`](RandomInvolution/Theorem17Singular.lean), [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| §8, second question: `H_{2d−1}(Z̃; ℚ) = 0` | `questionMissingGroup_true` | [`OpenProblems.lean`](RandomInvolution/OpenProblems.lean) |
| Lemma 21, second part, and Lemma 25 for `α < 1/d` | `lemma_21`, `lemma_25_of_lt` | [`Theorem17.lean`](RandomInvolution/Theorem17.lean) |
| Explicit bounds for the links in the model `H` | `aux_real_noB_le`, `aux_real_not_hasGap_side_le`, `aux_real_not_hasGap_cross_le`, `eventually_side_le`, `eventually_cross_le` | [`LinkGap.lean`](RandomInvolution/LinkGap.lean) |
| The face numbers satisfy `f_{2d} + f_{2d+2} < f_{2d+1}` | `faceCount_middle_dominates` | [`Theorem28.lean`](RandomInvolution/Theorem28.lean) |
| Question 29, positive answer for every `0 ≤ ε < 1` | `question_29` | [`Bipartite.lean`](RandomInvolution/Bipartite.lean) |
| `H̃_{2d+2}(Z̃(G))`, `H̃_{2d+2}(Z(G))` nonzero with high probability for `G ∼ G(n, n^{-α})`, `d ≥ 0`, `1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)` | `theorem_26_not_hZero` | [`LinkedConesRandom.lean`](RandomInvolution/LinkedConesRandom.lean) |
| The same nonvanishing in singular homology of `|Z̃(G)|` and `|Z(G)|`, over every nonzero commutative ring | `theorem_26_not_hZero_singular` | [`ZSingularConsequences.lean`](RandomInvolution/ZSingularConsequences.lean) |
| A good copy of `P_d` in `G(n, n^{-α})` in that range | `whp_goodCopy` | [`LinkedConesRandom.lean`](RandomInvolution/LinkedConesRandom.lean) |
| A good copy of `P_d` gives nonzero `H̃_{2d+2}(Z̃(G); R)`, `H̃_{2d+2}(Z(G); R)` | `not_hZero_of_goodCopy` | [`LinkedCones.lean`](RandomInvolution/LinkedCones.lean) |
| The clique complex `P̄_d` of `P_d` collapses to a point, `H̃_{2d+2}(Z̃(P_d))`, `H̃_{2d+2}(Z(P_d))` nonzero | `theorem_26_example` | [`LinkedCones.lean`](RandomInvolution/LinkedCones.lean) |
| `H̃_q(X[W]; ℤ) = 0` for every induced subcomplex `X[W]` of the clique complex of `G(n, n^{-α})` and all `q ≥ d + 1`, with high probability, `α > 1/(d + 1)` | `TopComb.RandomGraph.whp_hZero_induced` | [`SmallSubgraphs.lean`](../../lib/TopComb/Probability/RandomGraph/SmallSubgraphs.lean) |
| `H̃_k(Z̃(G); ℤ) = H̃_k(Z(G); ℤ) = 0` for all `k ≥ 3d + 3` with high probability, `d ≥ 0`, `α > 1/(d + 1)` | `theorem_26_weak` | [`Theorem26Weak.lean`](RandomInvolution/Theorem26Weak.lean) |
| `H̃_k(Z̃(G); ℤ) = H̃_k(Z(G); ℤ) = 0` for all `k ≥ 2d + 2` with high probability, `d ≥ 1`, `α > max(1/d, 2/(d + 2))` | `theorem_26_large` | [`Theorem26Weak.lean`](RandomInvolution/Theorem26Weak.lean) |
| The same high-degree vanishing in integer singular homology of `|Z̃(G)|` and `|Z(G)|`, with the respective ranges of `theorem_26_weak` and `theorem_26_large` | `theorem_26_weak_singular`, `theorem_26_large_singular` | [`ZSingularConsequences.lean`](RandomInvolution/ZSingularConsequences.lean) |
| `H̃_k(Z̃(G)) = H̃_k(Z(G)) = 0` for `k ≥ ω + d + 1` if all induced subcomplexes of the clique complex have `H̃_q = 0` for `q ≥ d + 1` and the cliques have at most `ω` vertices | `hZero_of_hereditary` | [`Theorem26Weak.lean`](RandomInvolution/Theorem26Weak.lean) |
| Homology of flag complexes: on at most `2j + 1` vertices, on `(2d + 1)`-degenerate vertex sets, through strong classes of cliques; separated joins of induced subcomplexes | `TopComb.SetChain.hZero_cliqueFaces_of_card_le`, `TopComb.SetChain.hZero_cliqueFaces_of_degenerate`, `TopComb.SetChain.hZero_cliqueFaces_of_strongClass`, `TopComb.SetChain.hZero_sepFaces` | [`FlagVanishing.lean`](../../lib/TopComb/Simplicial/Homology/FlagVanishing.lean) |
| Two questions on the degrees of vanishing for `α > 1/(d + 1)` | `QuestionTheorem26Upper`, `QuestionTheorem26Shift` | [`OpenProblems.lean`](RandomInvolution/OpenProblems.lean) |
| Balance of `P_d`; induced copies of a balanced graph with no outside vertex adjacent to all of one of two given vertex sets | `linkedCones_balanced`, `TopComb.RandomGraph.whp_exists_induced_free` | [`LinkedConesRandom.lean`](RandomInvolution/LinkedConesRandom.lean), [`InducedCopies.lean`](../../lib/TopComb/Probability/RandomGraph/InducedCopies.lean) |

**Two linked cones.** For `d ≥ 0`, `P_d = linkedCones d` is the graph on `Fin (4d + 6)` made of two
cones: the apex `c = 0` joined to the vertices `1, …, 2d + 2`, which are pairwise adjacent except
for the `d + 1` pairs `{aᵢ, bᵢ} = {2i + 1, 2i + 2}` (so that their clique complex is the boundary of
the `(d + 1)`-dimensional cross-polytope), and likewise the apex `c' = 2d + 3` with the vertices
`2d + 4, …, 4d + 5`; the two apexes are adjacent, and there are no other edges. It has `4d + 6`
vertices and `4d² + 8d + 5` edges; its clique complex `P̄_d` collapses to a point
(`linkedCones_collapsesTo`). `GoodCopy G d e` says that the order embedding `e` maps `P_d`
onto an induced subgraph of `G` and that no vertex outside its image is adjacent to all of
`c, a₁, …, a_{d+1}` (`lcPlus d`) or to all of `a'₁, …, a'_{d+1}` (`lcMinus d`). The cycle of
`not_hZero_of_goodCopy` is `o ⋆ w' + (-1)^d w ⋆ o'`, with `o = (b₁ − a₁) ⋆ ⋯ ⋆ (b_{d+1} − a_{d+1})`
the cross-polytope cycle and `w = c ⋆ o` (likewise `o'`, `w'`), the first cone on the plus side and
the second on the minus side; its face `{c, a₁, …, a_{d+1}}⁺ ∪ {a'₁, …, a'_{d+1}}⁻` has
coefficient `±1` and lies in no larger face. `theorem_26_not_hZero` holds for every `d ≥ 0` and
every nonzero commutative ring `R`, with homology as in Theorems 1 (4) and 9 (4).
`TopComb.RandomGraph.whp_exists_induced_free` (in `lib`) gives the good copies of `P_d`
(`whp_goodCopy`) from the balance of `P_d` (`linkedCones_balanced`).
`theorem_26_not_hZero_singular` gives the same nonvanishing for the singular homology of the two
realizations, using their simplicial–singular comparisons in degree `2d + 2`.

**Vanishing in high degrees.** `TopComb.RandomGraph.whp_hZero_induced` is a homological form of
the collapsibility theorem of G. Malen (arXiv:1903.05055, Theorem 1.1): for `d ≥ 0` and
`α > 1/(d + 1)`, with high probability every induced subcomplex `X[W]` of the clique complex `X` of
`G(n, n^{-α})` has `H̃_q(X[W]; ℤ) = 0` for all `q ≥ d + 1`. Its proof uses two first-moment
estimates in place of the collapses: with high probability every class of cliques with at least
`d + 2` vertices, related when they share `d + 1` vertices, has fewer than `M` vertices, and every
set of at most `M` vertices has a vertex with at most `2d + 1` neighbours in it; a cycle then splits
along the classes, and each part bounds in a `(2d + 1)`-degenerate induced subcomplex
(`TopComb.SetChain.hZero_cliqueFaces_of_strongClass`). For `W` the whole vertex set this is
Theorem 2 (5), which the paper states for `d ≥ 3` and `1/(d + 1) < α < 1/d` (`theorem_2_5`).
`hZero_of_hereditary` gives `H̃_k(Z̃(G)) = H̃_k(Z(G)) = 0` for `k ≥ ω + d + 1` when all induced
subcomplexes have `H̃_q = 0` for `q ≥ d + 1` and the cliques of `G` have at most `ω` vertices: for
`Z̃(G)` the plus parts of a cycle are reduced to `∅`, the link of a plus part `P` being the induced
subcomplex on the vertices neither in `P` nor adjacent to it; for `Z(G)` by induction on the
vertices, the link of a vertex `v` being the separated join of `X[N(v)]` and `X[V ∖ N[v]]`. With
`ω(G) ≤ 2d + 2` with high probability (`TopComb.RandomGraph.whp_isClique_card_le`) this gives
`theorem_26_weak`; with `whp_hZero_induced` for `d − 1` and `ω(G) ≤ d + 2`, which holds with high
probability for `α > 2/(d + 2)`, it gives `theorem_26_large`. `QuestionTheorem26Upper` asks whether
the vanishing for `k ≥ 2d + 2` holds for `(4d + 6)/(4d² + 8d + 5) ≤ α < 1/d`, and
`QuestionTheorem26Shift` whether `H̃_k(Z̃(G); ℤ) = 0` for `k ≥ 2d + 3` and all `α > 1/(d + 1)`;
both are stated without a claim.
`theorem_26_weak_singular` and `theorem_26_large_singular` give the conclusions of
`theorem_26_weak` and `theorem_26_large`, respectively, for integer singular homology of both
realizations, with the same degree and parameter ranges.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Index.FlagComplex` and `TopComb.Index.Signed` for the realization `FlagComplex.points`
  and the signed vertices;
* `TopComb.Index.OrbitCover` for `Geometry.principal_of_involution` and `OrbitCover.signs`;
* `TopComb.Index.Connectivity` and `TopComb.Index.Conn` for
  `ConnectedCover.exists_eq_of_connectedBelow` and `connectedBelow_succ_iff_isNConnected`;
* Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` and TauCeti's
  `IsCoveringMap.homotopyGroupPiMulEquiv` (Theorem 8) for the homotopy groups of the double cover
  in Theorem 1;
* TauCeti's `PreAbstractSimplicialComplex.IsFreePair`, `ElementaryCollapsesTo` and `CollapsesTo`
  for Lemma 27;
* `TopComb.Connectivity.NerveConn` and `TopComb.Connectivity.CliqueConn` for Theorem 13 in the
  case used, Meshulam's theorem, Kahle's Lemma 4.2 and the connectivity of clique complexes, on
  top of the gluing lemma `TopComb.isConnBelow_poly_sup`;
* `TopComb.Simplicial.Homology.SetChains`, `TopComb.Simplicial.Homology.Bridge` and
  `TopComb.Simplicial.Garland` for simplicial homology, its comparison with singular homology,
  Theorem 6 and Corollary 19, and `TopComb.SetChain.isZero_singularHomology_iff_hZero` (in
  `Bridge`) for the singular forms of Theorems 9 (4), 17 and 1 (4) (`theorem_1_4_singular`);
* TauCeti's `AbstractSimplicialComplex.realizationHomeomorphRange` and
  `mem_range_realization_coe_iff` (the realization in barycentric coordinates) and
  `TauCeti.singularChains` for `zpointsHomeomorphRealization` and the singular forms of
  Theorem 1 (4);
* `TopComb.Probability.RandomGraph` (`G(n, p)`, `pw`, `WOP`, `WHP`, union bounds, restriction and
  independence of the independent-edge random graph, tails, spectral gaps of random graphs),
  built on Mathlib's `SimpleGraph.binomialRandom`, for Definition 15, Lemma 16, Lemma 18 and
  Corollary 19;
* `TopComb.Homotopy.RationalHurewicz` (the rational Hurewicz theorem in a range) for Theorem 9 (2)
  and Theorem 1 (3); its proof uses TauCeti's Hurewicz isomorphism (Theorem 7,
  `HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv`) and builds on its mod-two vanishing
  theorem;
* `TopComb.LinAlg.BiluLinial` for Theorem 22;
* `TopComb.Simplicial.Homology.BlockJoin` (joins of chains on two blocks of a linear order, the
  cross-polytope cycle, cycles with a maximal face) for the cycle of `not_hZero_of_goodCopy`;
* `TopComb.Probability.RandomGraph.InducedCopies` (pairs inside a set, induced copies of a
  balanced graph in `G(n, n^{-α})` by the second moment) for Theorem 28 and `whp_goodCopy`;
* `TopComb.Probability.RandomGraph.Janson` (the Harris inequality and Janson's inequality for
  `G(V, p)`) and `TopComb.Probability.RandomGraph.MomentTail` (upper tails by high moments,
  clique counts) for Theorem 28 with overwhelming probability, and
  `TopComb.CliqueConn.cliqueCx_collapsesTo_diff` (removing a dominated vertex by collapses, on top
  of TauCeti's `collapsesTo_deletion_vertex_of_dominated`) for `theorem_26_example`;
* `TopComb.Embedding.HemiIcosahedron` (the six-vertex real projective plane `rp2Six` is
  homeomorphic to `ℝP²`, by the radial projection of a perturbed icosahedron) for
  `zpoints_k6MinusC5_homeomorph`, and Mathlib's quotient topology and
  `Continuous.homeoOfEquivCompactToT2` for `zpoints_cycleGraph_five_homeomorph`;
* `TopComb.Simplicial.Homology.FlagVanishing` (cones, the star of a vertex, homology of flag
  complexes on few vertices, on degenerate vertex sets and through strong classes of cliques,
  separated joins of induced subcomplexes) and `TopComb.Probability.RandomGraph.SmallSubgraphs`
  (dense small sets of vertices, the clique number and the homology of induced subcomplexes of
  `X(n, n^{-α})`) for Theorem 2 (5), `theorem_26_weak` and `theorem_26_large`, and `cliqueFaces`
  for Corollary 19;
* `TopComb.Simplicial.Homology.Join`, `TopComb.Simplicial.GapCriterion` and
  `TopComb.Probability.RandomGraph.Bipartite` (the boundary of a join, tails of slot sizes, gaps of
  induced and bipartite random graphs) for Lemmas 21, 24 and 25 and Theorem 17;
* vendored PaperLib modules (random graphs with independent edges, Chernoff bounds, the
  Füredi–Komlós/Talagrand bound) under `lib/Vendor/PaperLib/`, with provenance in
  [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library modules for this paper, with the audits
[`NerveConnectivity.lean`](../../lib/Audit/NerveConnectivity.lean),
[`Garland.lean`](../../lib/Audit/Garland.lean),
[`RandomGraphSpectral.lean`](../../lib/Audit/RandomGraphSpectral.lean),
[`RandomGraph.lean`](../../lib/Audit/RandomGraph.lean) (with the vendored modules it uses),
[`RationalHurewicz.lean`](../../lib/Audit/RationalHurewicz.lean),
[`BiluLinial.lean`](../../lib/Audit/BiluLinial.lean),
[`JoinChains.lean`](../../lib/Audit/JoinChains.lean),
[`FlagVanishing.lean`](../../lib/Audit/FlagVanishing.lean) and
[`Embedding.lean`](../../lib/Audit/Embedding.lean) (for
`hemiIcosahedronHomeomorph`). The library results from `TopComb.Index` are
checked in [`Index.lean`](../../lib/Audit/Index.lean) and
[`Invariants.lean`](../../lib/Audit/Invariants.lean). [`verification.log`](verification.log) is
the output of a run.

## Layout

```
RandomInvolution.lean                    root module; imports the files below
RandomInvolution/Defs.lean               Z̃(G), Z(G), their realizations and the quotient faces
RandomInvolution/Quotient.lean           Lemma 10 and Theorem 11
RandomInvolution/Cover.lean              the double cover |Z̃(G)| → |Z(G)|
RandomInvolution/Homotopy.lean           π₁ and π_k of Z(G) from Z̃(G)
RandomInvolution/BorsukUlam.lean         Theorem 3 and Corollary 5, deterministic halves
RandomInvolution/Collapse.lean           Lemma 27 and the path example
RandomInvolution/AuxModel.lean           Definition 15: the model H as a measure
RandomInvolution/LinkLaw.lean            the law of the common link
RandomInvolution/Lemma16.lean            finite-n bounds for H
RandomInvolution/Lemma16Asymptotic.lean  Lemma 16
RandomInvolution/CommonLink.lean         common neighbours in Z̃(G); Lemma 16 on G(n, n^{-α})
RandomInvolution/Connectivity.lean       Lemma 12, Claim 14 and the graph of Z̃(G)
RandomInvolution/Consequences.lean       consequences of the common neighbourhood property
RandomInvolution/Theorem9.lean           Theorems 9 (1), 1 (1)–(2), 3 and Corollary 5 w.h.p.
RandomInvolution/TwoParameter.lean       the two-parameter random graph and Lemma 18
RandomInvolution/Corollary19.lean        Corollary 19; the law of a common neighbourhood
RandomInvolution/FaceCount.lean          faces of Z̃(G) by sign type: probabilities and moments
RandomInvolution/Theorem28.lean          Theorem 28 (face numbers of Z̃(G))
RandomInvolution/Theorem28Upper.lean     Theorem 28, second part, for every i
RandomInvolution/Theorem28Overwhelming.lean  Theorem 28 with overwhelming probability
RandomInvolution/ZtildeHomology.lean     Theorem 9 (4)
RandomInvolution/ZHomology.lean          f_i(Z̃) = 2 f_i(Z), Theorem 1 (4), Theorem 28 for Z
RandomInvolution/ZSingularHomology.lean  Z(G) realization; Theorem 1 (4) in singular homology
RandomInvolution/ZSingularConsequences.lean
                                         singular homology in high degrees
RandomInvolution/Examples.lean           the examples of §1
RandomInvolution/Bipartite.lean          Question 29 and Claim 30
RandomInvolution/OpenProblems.lean       Conjecture 4 and the questions of §8
RandomInvolution/RationalHomotopy.lean   Theorem 9 (2) and Theorem 1 (3), deterministic steps
RandomInvolution/Expansion.lean          Theorem 23: spectral expansion of bipartite graphs
RandomInvolution/PiComplex.lean          Definition 20; Lemma 21 and Theorem 17, deterministic forms
RandomInvolution/LinkGap.lean            links of Z̃(G) in the model H: tails and spectral gaps
RandomInvolution/Theorem17.lean          Lemmas 21, 24, 25 and Theorem 17 (simplicial)
RandomInvolution/Theorem17Singular.lean  Theorem 17 and Theorem 9 (4) for singular homology
RandomInvolution/Theorem9Rational.lean   Theorems 9 (2)–(3) and 1 (3) with high probability
RandomInvolution/LinkedCones.lean        the graph P_d, its cycle in Z̃(G) and Z(G); P̄_d collapses
RandomInvolution/LinkedConesRandom.lean  balance of P_d, good copies of P_d in G(n, n^{-α})
RandomInvolution/Theorem26Weak.lean      Theorem 2 (5); vanishing of H_k(Z̃), H_k(Z) in high degrees
RandomInvolution/Triangulations.lean     |Z(K₆ ∖ C₅)| is homeomorphic to ℝP²
RandomInvolution/MobiusStrip.lean        the Möbius strip; |Z(C₅)| is homeomorphic to it
Audit.lean                               statements and axiom checks
scripts/verify.sh                        verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
