# Neural codes, decidability, and a new local obstruction to convexity

> A. Chen, F. Frick, A. Shiu, *Neural codes, decidability, and a new local obstruction to
> convexity*, SIAM J. Appl. Algebra Geom. 3 (2019),
> [arXiv:1803.11516](https://arxiv.org/abs/1803.11516).

The formalization covers the combinatorics of codes and collapses, the realizations of Sections 2
and 3 with Theorem 3.13, Propositions 2.15, 2.18, 2.19, 3.2, 3.9, 3.10(1) and 3.14, Lemma 3.7 and
Examples 3.5 and 3.6, the nerve theorem for open stars of Appendix A (Lemmas A.1, A.2 and
Proposition A.3), and the new obstruction of Section 5: Lemmas 5.5–5.7 and 5.9, Theorem 5.10,
Corollary 5.12, the examples of Section 5, Proposition 4.4, the decision procedure and the
reductions of Theorems 4.3 and 5.18, and Proposition B.2. The cited results of Tancer and
Lienkaemper–Shiu–Woodstock and the statements resting on them are listed under "Not formalized".
Lemma 5.7 is stated for polytopes in general position, and the proof of Theorem 3.13 uses another
realization than Proposition 3.10(2); see "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`NeuralCodes`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Example 2.4 | `example_2_4` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Example 2.10 | `example_2_10` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Remark 2.12 | `Realization.inter_nonempty_iff` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| Proposition 2.13 (Hatcher, cited) | `AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2`, `AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric` | [`HomotopyNerve.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/HomotopyNerve.lean) |
| Definition 2.14, independence of the realization | `Code.locallyGood_iff`, `Realization.localObstruction_iff` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| Proposition 2.15 | `proposition_2_15`, `Code.IsConvex.isGoodCover`, `Code.IsGoodCover.locallyGood`, `Code.IsConvex.locallyGood`, `Realization.isContractible_link` | [`GoodCover.lean`](NeuralCodes/GoodCover.lean) |
| Proposition 2.18 | `proposition_2_18`, `proposition_2_18_inter` | [`Mandatory.lean`](NeuralCodes/Mandatory.lean) |
| Proposition 2.19 | `proposition_2_19`, `Code.IsGoodCover.isConnected` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| Proposition 3.2 | `proposition_3_2`, `codeComplexRealization` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Remark 3.3, the sets `V_1` and `⋃ V_i` of Examples 3.5 and 3.6 are not closed | `remark_3_3` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Examples 3.5 and 3.6, local goodness | `example_3_5`, `example_3_6` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Examples 3.5 and 3.6, the comparison after them (`V_3` of Example 3.6 is not connected) | `examples_3_5_3_6_codeV` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Lemma 3.7 | `lemma_3_7` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Proposition 3.9 | `proposition_3_9` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Proposition 3.10(1) | `proposition_3_10`, `proposition_3_10_erase` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Proposition 3.10(2), the code `{123, 1, ∅}` | `proposition_3_10_two_code310` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Remark after Question 3.12, closures | `closure_code312` | [`Chambers.lean`](NeuralCodes/Chambers.lean) |
| Theorem 3.13 | `theorem_3_13`, `Code.ContainsMandatory.isGoodCover` | [`GoodRealization.lean`](NeuralCodes/GoodRealization.lean) |
| Proposition 3.14 | `proposition_3_14` | [`Embedding.lean`](NeuralCodes/Embedding.lean) |
| Theorem 4.3, the reduction | `theorem_4_3_reduction`, `coneCode_isSparse` | [`Reductions.lean`](NeuralCodes/Reductions.lean) |
| Proposition 4.4 | `proposition_4_4`, `locallyGreatDecide_eq_true_iff_locallyGood` | [`Graphs.lean`](NeuralCodes/Graphs.lean) |
| Example 5.3 | `example_5_3`, `example_5_3_elemDCollapse` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Example 5.4 | `example_5_4` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Lemma 5.5 | `lemma_5_5`, `lemma_5_5_contractible` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |
| Lemma 5.6 | `lemma_5_6` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |
| Lemma 5.7 (Wegner), general position | `HalfSpaces.lemma_5_7` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| Lemma 5.9 | `lemma_5_9`, `lemma_5_9_collapsible` | [`Approx.lean`](NeuralCodes/Approx.lean) |
| Theorem 5.10 | `theorem_5_10` | [`LocallyGreat.lean`](NeuralCodes/LocallyGreat.lean) |
| Corollary 5.12 | `corollary_5_12`, `Code.IsConvex.locallyGreat`, `Code.LocallyGreat.locallyGood`, `Code.LocallyGreat.containsMandatory` | [`LocallyGreat.lean`](NeuralCodes/LocallyGreat.lean) |
| Example 5.13, locally great | `example_5_13`, `example_5_13_containsMandatory` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Example 5.14 | `example_5_14` | [`Examples.lean`](NeuralCodes/Examples.lean) |
| Theorem 5.18, decidability and reduction | `locallyGreatDecide_eq_true_iff`, `theorem_5_18_reduction` | [`Decide.lean`](NeuralCodes/Decide.lean) |
| Section 6, `3`-sparse codes | `proposition_4_4`, `collapsible_of_isContractible_of_card_le_two` | [`Graphs.lean`](NeuralCodes/Graphs.lean) |
| Lemma A.1 | `lemma_A_1` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Lemma A.2 | `lemma_A_2`, `map_nerve_starCover`, `nonempty_homotopyEquiv_oc` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| Proposition A.3 | `proposition_A_3`, `contractibleSpace_oc_sdiff` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean), [`OrderComplex.lean`](NeuralCodes/OrderComplex.lean) |
| Remark 5.2, Proposition B.2 | `proposition_B_2` | [`Collapse.lean`](NeuralCodes/Collapse.lean) |

**Not formalized:** Proposition 2.16 and the non-convexity in Example 5.13 (cited from
Lienkaemper–Shiu–Woodstock); Lemmas 4.2 and 5.17 (cited from Tancer) and with them the
undecidability in Theorem 4.3 and the NP-hardness in Theorem 5.18, which need a complexity
framework; Remark 2.5 (not needed: the realization of Theorem 3.13 realizes `C` itself); the
first sentence of Remark 3.3 (informal: it compares the sets `V_i` with subcomplexes of `|Δ(C)|`;
the non-closed sets of its examples are formalized); Remark 3.8 (on the proof of Proposition 3.2);
Remarks 3.4, 5.8 and 5.16 (on related work); Questions 3.12, 4.5 and 5.15 (open or answered
elsewhere); the summary of Section 6 and its remarks on neural ideals, on the convexity of
`3`-sparse locally good codes and on closed realizations (discussion); the pictures of Examples
3.5, 3.6 and 3.11.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| code (Definition 2.1(1)) | `Code` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| realization (Definition 2.1(2), Remark 2.2) | `Realization` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| convex, good-cover code (Definition 2.3(1), (2)) | `Code.IsConvex`, `Code.IsGoodCover` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| connected code (Definition 2.3(3)) | `Code.IsConnected` | [`Connected.lean`](NeuralCodes/Connected.lean) |
| restriction of a complex to a face (Definition 2.7) | `TopComb.Nerve.fullSub` | [`MappingCylinder.lean`](../../lib/TopComb/Nerve/MappingCylinder.lean) |
| link `Lk_σ(Δ)` (Definition 2.7) | `PreAbstractSimplicialComplex.link` | [`LinkStar.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/SimplicialComplex/LinkStar.lean) |
| cone code `cone_v(Δ) ∖ {v}` (Definition 2.8) | `coneCode` | [`Reductions.lean`](NeuralCodes/Reductions.lean) |
| simplicial complex `Δ(C)` (Definition 2.9) | `Code.complex` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| open face `int(σ)`, realization `|Σ|` (Section 3.1) | `faceInterior`, `geomReal` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| code-complex realization (Definition 3.1) | `codeV` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| open star `St_{v(τ)}(Σ')` in the barycentric subdivision (Appendix A) | `subdivStar`, `starCover` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| nerve of a family of sets (Definition 2.11) | `nerveSets` | [`Approx.lean`](NeuralCodes/Approx.lean) |
| local obstruction, locally good (Definition 2.14) | `Realization.LocalObstruction`, `Code.IsLocalObstruction`, `Code.LocallyGood` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| mandatory face (Definition 2.17) | `mandatory`, `Code.ContainsMandatory` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| `k`-sparse code (Definition 4.1) | `Code.IsSparse` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| elementary (`d`-)collapse, collapsible (Definition 5.1) | `ElemDCollapse`, `ElemCollapse`, `PaperCollapsible` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| polytopes of Lemma 5.7, general position | `HalfSpaces`, `HalfSpaces.GP`, `HalfSpaces.nerve` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| locally great (Definition 5.11) | `Code.LocallyGreat` | [`Basic.lean`](NeuralCodes/Basic.lean) |
| collapse through free pairs (Definition B.1) | `PreAbstractSimplicialComplex.Collapsible` | [`Collapse/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean) |

**Complexes.** Complexes are Mathlib's precomplexes `PreAbstractSimplicialComplex`, whose faces
are the nonempty faces of the paper's complexes; the void complex is `⊥`. Links and collapses
through free pairs are TauCeti's, and a precomplex is contractible when its polyhedron
`TopComb.Nerve.Poly` is. The link of a facet is void and not contractible, so facets are
mandatory, as in the paper.

**Realizations.** A realization in `ℝ^d` consists of a stimulus space `X ⊆ ℝ^d` and sets
`U i ⊆ X`; open, convex and connected realizations ask that the sets `U i` be open, convex or
connected as subsets of `ℝ^d`. A code is locally good when no realization by open sets has a
local obstruction; by `Code.locallyGood_iff` this does not depend on the realization. This
convention is confirmed by the author.

**Geometric realizations.** A complex `Σ` on `[n]` is realized in the standard simplex of `ℝ^n`
in barycentric coordinates: `int(σ)` is the set of points of the simplex whose positive
coordinates are exactly `σ`, and `|Σ|` is the union of the sets `int(σ)`, `σ ∈ Σ`; it is homotopy
equivalent to the polyhedron of `Σ` (`nonempty_homotopyEquiv_geomReal`). The barycentric
subdivision `Σ'` has the same polyhedron, and the open star `St_{v(τ)}(Σ')` is the set of points
of `|Σ|` of which `τ` is a superlevel set `{i | x_i ≥ c}`, `c > 0` (`mem_subdivStar_iff`).

**Faces.** The faces `σ` in Definitions 2.14, 2.17 and 5.11 and in Theorem 5.10 are nonempty, and
in Definition 2.14 `σ` is a face of `Δ(C)` disjoint from `τ`. This convention is confirmed by the
author.

## Differences from the paper

**Definition 2.3(2).** A good cover (`Code.IsGoodCover`) consists of open sets whose nonempty
intersections are contractible; a good cover may have empty receptive fields, as the paper
implicitly does. A code with a neuron in no codeword, such as `{∅}` on one neuron, is locally
good, and its realizations have an empty receptive field, so Theorem 3.13 uses this convention. This
convention is confirmed by the author.

**Definition 2.3(3).** A connected realization uses preconnected sets (`IsPreconnected`), so that
an empty receptive field counts as connected. This convention is confirmed by the author.

**Propositions 3.9 and 3.10.** The chamber `R_σ` is the region of `ℝ^n` whose positive
coordinates are exactly those in `σ` (`chamber`); the paper's chambers lie on the hyperplane
`∑ λ_i = 1`. Proposition 3.9 realizes `C ∖ {∅}` with stimulus space `⋃ W_i`
(`proposition_3_9`). Proposition 3.10(1) assumes `∅ ∈ C` and has stimulus space `ℝ^n`
(`proposition_3_10`). These conventions are confirmed by the author. For every code `C`, the
sets `int W_i` realize `C ∖ {∅}` with stimulus space `⋃ int W_i` (`proposition_3_10_erase`).

**Proposition 3.10(2) and Theorem 3.13.** Proposition 3.10(2) states that if `C` is locally good,
then the sets `int W_i` form a good-cover realization of `C ∖ {∅}`, and the proof of Theorem 3.13
(a code is locally good if and only if it is a good-cover code) uses it for the forward direction.
The statement holds for some locally good codes but not for all: for the locally good code
`{123, 1, ∅}` the set `int W_1` is not connected (`proposition_3_10_two_code310`), so the sets
`int W_i` do not form a good cover for this code. Theorem 3.13 is stated as printed
(`theorem_3_13`); its good cover is built from the open regions on which `σ` is a superlevel set
of the positive part of `x` in place of the sets `int W_i`. This correction is confirmed by the
author.

**Proposition 3.14.** The statement is for `n = m + 2` (`proposition_3_14`); for `n ≤ 1` there is
no space `ℝ^{n−2}`. This convention is confirmed by the author.

**Theorem 4.3.** The paper states that deciding whether a `5`-sparse code is locally good is
undecidable, by coning a `4`-dimensional complex `Δ`. The cone over a `4`-dimensional complex has
faces with `6` vertices, so its cone code is `6`-sparse (`coneCode_isSparse`), and the reduction
(`theorem_4_3_reduction`: the cone code is locally good exactly when `Δ` is contractible) gives
undecidability for `6`-sparse codes. This correction is confirmed by the author.

**Proposition 4.4 and Theorem 5.18.** Decidability is stated through explicit decision
procedures with correctness theorems: `locallyGreatDecide` decides local greatness
(`locallyGreatDecide_eq_true_iff`), and for `3`-sparse codes it decides local goodness
(`locallyGreatDecide_eq_true_iff_locallyGood`). For the NP-hardness in Theorem 5.18 the
reduction is formalized (`theorem_5_18_reduction`). This convention is confirmed by the author.

**Lemma 5.7.** The paper states Wegner's lemma for any finite collection of nonempty convex sets
`W_1, …, W_n ⊆ ℝ^m`: some open half-space `H` makes the passage from the nerve of the `W_i` to the
nerve of the `W_i ∩ H` an elementary `d`-collapse. The lemma is formalized for finitely many
polytopes given by closed half-spaces in general position (`HalfSpaces`, `HalfSpaces.GP`): the sets
are `P_i ∩ K` for a bounded polytope `K`, and `HalfSpaces.lemma_5_7` gives an open half-space `H`
such that passing to the nerve of the sets `P_i ∩ K ∩ H` is an elementary `m`-collapse (the
paper lets `d` be arbitrarily large, and an elementary `m`-collapse is an elementary `d`-collapse
for every `d ≥ m`). As in Wegner's setting the sets are in general position: for
`W_1 = W_2 = [0, 1]` and `W_3 = W_4 = [2, 3]` in `ℝ` no open half-space gives a single elementary
`d`-collapse. Lemma 5.9 is proved as printed by
passing to polytopes in general position with the same nerve (`HalfSpaces.exists_offsets_gp`). This
version is confirmed by the author. With nonempty faces, `HalfSpaces.lemma_5_7` also assumes that
the sets `P_i ∩ K` have no common point, so that their nerve has at least two facets: when the nerve
is a simplex, the elementary `d`-collapse is induced by the empty face, and an open half-space
disjoint from `K` leaves the void complex. Lemma 5.9 uses Lemma 5.7 for nerves with at least two
facets. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| collapsibility decided by exhaustive search | `collapsibleSearch_eq_true_iff`, `collapsibleDecide_eq_true_iff` | [`Decide.lean`](NeuralCodes/Decide.lean) |
| the realization `|Σ|` is homotopy equivalent to the polyhedron of `Σ` | `nonempty_homotopyEquiv_geomReal` | [`CodeComplex.lean`](NeuralCodes/CodeComplex.lean) |
| every code has an open realization in `ℝ` | `exists_open_realization` | [`Realization.lean`](NeuralCodes/Realization.lean) |
| the sweep: covered polytopes in general position have collapsible nerves | `HalfSpaces.paperCollapsible_nerve` | [`Sweep.lean`](NeuralCodes/Sweep.lean) |
| generic lowering of offsets gives general position | `HalfSpaces.exists_offsets_gp` | [`Approx.lean`](NeuralCodes/Approx.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* TauCeti's collapses, links, simplices and Bing's house
  (`PreAbstractSimplicialComplex.Collapsible`, `PreAbstractSimplicialComplex.link`,
  `PreAbstractSimplicialComplex.collapsible_simplex`);
* `TopComb.Nerve` for polyhedra of precomplexes, full subcomplexes, gluing, the two-cones lemma
  and barycentric subdivisions (`TopComb.Nerve.Poly`, `TopComb.Nerve.fullSub`,
  `TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf`,
  `TopComb.Nerve.orderComplexFaceHomeomorph`);
* `TopComb.Simplicial.EdgePathPresentation` and `TopComb.Simplicial.VertexComponents` for
  Proposition 4.4, and `TopComb.Manifold.OpenSubset` for Proposition 3.14
  (`TopComb.isZero_singularHomology_opens_of_ne_univ`);
* the vendored homotopy nerve theorem, edge-path group and Minkowski–Weyl theorem in `PaperLib`,
  with provenance and licenses in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
NeuralCodes/Basic.lean            codes, Δ(C), mandatory faces, collapses, local greatness
NeuralCodes/Collapse.lean         Proposition B.2, Lemmas 5.5 and 5.6
NeuralCodes/Decide.lean           decision procedures for collapsibility and local greatness
NeuralCodes/Graphs.lean           Proposition 4.4
NeuralCodes/Reductions.lean       cone codes, reductions of Theorems 4.3 and 5.18
NeuralCodes/Examples.lean         Examples 5.3, 5.4, 5.13, 5.14
NeuralCodes/Realization.lean      realizations, convex and good-cover codes, local obstructions
NeuralCodes/Mandatory.lean        Proposition 2.18
NeuralCodes/GoodCover.lean        Proposition 2.15
NeuralCodes/OrderComplex.lean     order complexes of codewords above a face, core of Prop. A.3
NeuralCodes/CodeComplex.lean      Proposition 3.2, Remark 3.3, the comparison after Example 3.6,
                                  Lemma 3.7, Appendix A
NeuralCodes/GoodRealization.lean  Theorem 3.13
NeuralCodes/Embedding.lean        Proposition 3.14
NeuralCodes/Connected.lean        connected codes, Proposition 2.19, Examples 2.4 and 2.10
NeuralCodes/Chambers.lean         Propositions 3.9, 3.10, Examples 3.5, 3.6, the remark after 3.12
NeuralCodes/Sweep.lean            Lemma 5.7 for polytopes in general position, the sweep
NeuralCodes/Approx.lean           Lemma 5.9
NeuralCodes/LocallyGreat.lean     Theorem 5.10, Corollary 5.12
Audit.lean                        statements and axiom checks
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
