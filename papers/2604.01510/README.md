# A ℤ₂–Topological Framework for Sign-rank Lower Bounds

> F. Frick, K. Hosseini, A. Vasileuski, *A ℤ₂–Topological Framework for Sign-rank Lower Bounds*,
> [arXiv:2604.01510](https://arxiv.org/abs/2604.01510).

The sign complex framework of Sections 2, 3 and 5 is formalized: Lemma 1 and Corollary 2, the
universality of sign complexes (Lemmas 10, 15, Claim 24), Definition 25, Theorem 26, Proposition 6
and the chain (3), with Fact 16, the background results Proposition 11, Corollary 12 and Lemmas 13
and 14, the lower bound for Gap Hamming Distance of Section 4 (Theorems 3, 4, Lemma 5 and the remark
after it, Theorem 17, Lemma 18, Definition 19, Lemma 20, Theorem 21, Lemma 22, Claim 23), and from
Sections 6 and 7 Theorem 27, Lemma 28, Theorem 29, Lemmas 30, 31, Theorem 32, Theorem 33 (Warren),
Proposition 34, Lemma 35, Proposition 8, Questions 7, 9, 37, Conjecture 39, the implication from
Question 9 to Conjecture 39 and Theorem 38. The other results are listed under "Not formalized". The
first inequality of Theorem 26 is stated in a corrected form; see "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SignRank`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 1, sign rank is linear index | `lemma_1`, `signRankLE_succ_iff` | [`MainLemma.lean`](SignRank/MainLemma.lean) |
| Remark after Lemma 1 | `lemma_1_simplexwise` | [`MainLemma.lean`](SignRank/MainLemma.lean) |
| Corollary 2 | `corollary_2`, `corollary_2_index` | [`MainLemma.lean`](SignRank/MainLemma.lean) |
| Theorem 3, Main application | `theorem_3`, `theorem_3_ratio` | [`GHD.lean`](SignRank/GHD.lean) |
| Theorem 4 | `theorem_4` | [`GHD.lean`](SignRank/GHD.lean) |
| Lemma 5, Main lemma 2 | `lemma_5`, `le_tOf` | [`GHD.lean`](SignRank/GHD.lean) |
| Remark after Lemma 5 | `lemma_5_sharp` | [`GHD.lean`](SignRank/GHD.lean) |
| Proposition 6 | `proposition_6` | [`VC.lean`](SignRank/VC.lean) |
| Chain (3) | `chain_3`, `chain_3_index` | [`VC.lean`](SignRank/VC.lean) |
| Question 7, as a definition | `question_7` | [`Questions.lean`](SignRank/Questions.lean) |
| Proposition 8 | `proposition_8`, `proposition_8_explicit` | [`VCvsCoindex.lean`](SignRank/VCvsCoindex.lean) |
| Question 9, as a definition | `question_9` | [`Questions.lean`](SignRank/Questions.lean) |
| Lemma 10 | `lemma_10` | [`Universality.lean`](SignRank/Universality.lean) |
| Proposition 11 (Matoušek, cited) | `proposition_11` | [`Background.lean`](SignRank/Background.lean) |
| Corollary 12 | `corollary_12` | [`Background.lean`](SignRank/Background.lean) |
| Lemma 13, nerve lemma (cited) | `lemma_13`, `lemma_13_connGE` | [`Background.lean`](SignRank/Background.lean) |
| Lemma 14, connectivity nerve lemma (Björner, cited) | `lemma_14` | [`Background.lean`](SignRank/Background.lean) |
| Lemma 15 and the remark before it | `lemma_15`, `lemma_15_exists` | [`Universality.lean`](SignRank/Universality.lean) |
| Fact 16 | `fact_16` | [`GHDUpper.lean`](SignRank/GHDUpper.lean) |
| Theorem 17, weak bound | `theorem_17` | [`GHD.lean`](SignRank/GHD.lean) |
| Lemma 18 (cited) | `lemma_18`, `lemma_18_cube` | [`Rips.lean`](SignRank/Rips.lean) |
| Lemma 20 | `lemma_20` | [`GHD.lean`](SignRank/GHD.lean) |
| Theorem 21 (Bendersky–Grbić, cited) | `theorem_21`, `theorem_21_of_le` | [`Rips.lean`](SignRank/Rips.lean) |
| Lemma 22, a highly connected subcomplex of `VR(Q_n, k)` | `lemma_22`, `lemma_22_vrT` | [`Subcomplex.lean`](SignRank/Subcomplex.lean) |
| Claim 23 | `claim_23`, `lt_alpha` | [`Rips.lean`](SignRank/Rips.lean) |
| Claim 24 | `claim_24` | [`Universality.lean`](SignRank/Universality.lean) |
| Dual sign rank after Definition 25 | `omegaDiamond_faces` | [`VC.lean`](SignRank/VC.lean) |
| Theorem 26 | `theorem_26`, `theorem_26_even` | [`VC.lean`](SignRank/VC.lean) |
| Theorem 27, chain height bounds the index | `theorem_27`, `theorem_27_indexLE` | [`ChainHeight.lean`](SignRank/ChainHeight.lean) |
| Lemma 28 | `lemma_28`, `lemma_28_index` | [`ChainHeight.lean`](SignRank/ChainHeight.lean) |
| Theorem 29 | `theorem_29_index`, `theorem_29` | [`IndexBounds.lean`](SignRank/IndexBounds.lean), [`Random.lean`](SignRank/Random.lean) |
| Lemma 30 | `lemma_30` | [`Random.lean`](SignRank/Random.lean) |
| Lemma 31 | `lemma_31` | [`Hadamard.lean`](SignRank/Hadamard.lean) |
| Theorem 32 | `theorem_32`, `theorem_32_lower`, `vc_hadamard` | [`IndexBounds.lean`](SignRank/IndexBounds.lean), [`Hadamard.lean`](SignRank/Hadamard.lean) |
| Theorem 33 (Warren, cited) | `theorem_33`, `theorem_33_explicit` | [`Warren.lean`](SignRank/Warren.lean) |
| Proposition 34 | `proposition_34` | [`PlaneSignRank.lean`](SignRank/PlaneSignRank.lean) |
| Proposition 34, index half | `proposition_34_index`, `proposition_34_index_le` | [`ProjectivePlane.lean`](SignRank/ProjectivePlane.lean) |
| Proposition 34, sign rank half | `proposition_34_signRank_le`, `card_signRankLE_le` | [`PlaneSignRank.lean`](SignRank/PlaneSignRank.lean) |
| Lemma 35 | `lemma_35` | [`ProjectivePlane.lean`](SignRank/ProjectivePlane.lean) |
| Question 37 and its positive answer | `question_37`, `question_37_answer` | [`Questions.lean`](SignRank/Questions.lean) |
| Consequence of Question 37 for `S(A)` | `question_37_sign` | [`Questions.lean`](SignRank/Questions.lean) |
| Theorem 38 (Figiel–Lindenstrauss–Milman, cited) | `theorem_38`, `theorem_38_explicit` | [`FLM.lean`](SignRank/FLM.lean) |
| Conjecture 39, as a definition | `conjecture_39` | [`Questions.lean`](SignRank/Questions.lean) |
| Question 9 implies Conjecture 39 (Section 7) | `question_9_imp_conjecture_39` | [`Questions.lean`](SignRank/Questions.lean) |

**Not formalized:** Theorem 36 (Adiprasito–Avvakumov–Karasev, cited), which the proof of
Proposition 8 does not use; the cited sign rank lower bounds of Forster and of Alon–Frankl–Rödl;
Section 6.3 (Stolz, Singh, Matsushita, cited); and the remarks of the introduction and of Section 7
on parameter regimes and computational complexity.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| partial sign matrix `A ∈ {−1, 1, ∗}^{M×N}` | `A : I → J → ℝ` | [`Defs.lean`](SignRank/Defs.lean) |
| sign rank `rank^±(A)` | `SignRankLE`, `signRank` | [`Defs.lean`](SignRank/Defs.lean) |
| sign complex `S(A)` | `TopologicalFLM.Sign.points`, `TopologicalFLM.Sign.neg`, `faces` | [`Sign.lean`](../2609.10402/TopologicalFLM/Sign.lean), [`Defs.lean`](SignRank/Defs.lean) |
| `S(A)` as a simplicial complex, its involution | `Vert`, `signComplex`, `flipMap`, `signInvolution` | [`SignComplex.lean`](SignRank/SignComplex.lean) |
| realization `\|S(A)\| ⊆ ℝ^N` | `kappa`, `realization`, `kappa_image_points` | [`Defs.lean`](SignRank/Defs.lean) |
| linear index `ind^lin` | `LinIndexLE`, `linIndex` | [`Defs.lean`](SignRank/Defs.lean) |
| `Z₂`-index and coindex | `TopComb.IndexLE`, `TopComb.index`, `TopComb.CoindexGE`, `TopComb.Z2.ind`, `TopComb.Z2.coind` | [`Index/Basic.lean`](../../lib/TopComb/Index/Basic.lean), [`Index/Invariants.lean`](../../lib/TopComb/Index/Invariants.lean) |
| `r`-connected | `TopComb.ConnGE` | [`Index/Conn.lean`](../../lib/TopComb/Index/Conn.lean) |
| VC dimension | `TopologicalFLM.Sign.vc` | [`Sign.lean`](../2609.10402/TopologicalFLM/Sign.lean) |
| free `Z₂`-simplicial complex | `TopologicalFLM.Algorithms.Involution` | [`FacetAction.lean`](../2609.10402/TopologicalFLM/FacetAction.lean) |
| `∂◇_N` | `crossBoundary` | [`Universality.lean`](SignRank/Universality.lean) |
| matrix `A_K` | `facetMatrix` | [`Universality.lean`](SignRank/Universality.lean) |
| subcomplexes `K_i^±`, nerve `𝒩_A` | `rowComplex`, `PreAbstractSimplicialComplex.nerve` | [`Universality.lean`](SignRank/Universality.lean) |
| `ω_◇` (Definition 25) | `HasCrossCopy`, `omegaDiamond` | [`VC.lean`](SignRank/VC.lean) |
| antipodally shattered set | `AntiShattered` | [`VC.lean`](SignRank/VC.lean) |
| `GHD_k^n` | `ghd` | [`Defs.lean`](SignRank/Defs.lean) |
| cube `[0, 1]ⁿ`, `[-1, 1]ⁿ`, faces, `r`-skeleton | `Set.Icc 0 1`, `TopComb.Polytope.cube`, `TopComb.Polytope.CubeFace`, `TopComb.Polytope.skeleton` | [`Polytope/Cube.lean`](../../lib/TopComb/Polytope/Cube.lean), [`Polytope/Skeleton.lean`](../../lib/TopComb/Polytope/Skeleton.lean) |
| `VR(Q_n, k)` (Definition 19), its involution | `vr`, `vrAction`, `TopComb.HammingVR.vr` | [`Rips.lean`](SignRank/Rips.lean), [`Rips/Hamming.lean`](../../lib/TopComb/Rips/Hamming.lean) |
| `VR^t(Q_n, k)` (proof of Lemma 22), its involution and inclusion | `vrT`, `vrTAction`, `vrTIncl` | [`Subcomplex.lean`](SignRank/Subcomplex.lean) |
| the cover `𝒞` by the `U(F) = VR(Q_n, k)\|_F`, `F` a `t`-face | `TFace`, `cover` | [`Subcomplex.lean`](SignRank/Subcomplex.lean) |
| nerve `Nrv(𝒞)` of a cover | `AbstractSimplicialComplex.nerve` | [`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| the map `h : \|VR(Q_n, k)\| → \|S(GHD_k^n)\|` | `ghdMap` | [`GHD.lean`](SignRank/GHD.lean) |
| the parameter `t` of Lemma 5 | `tOf` | [`GHD.lean`](SignRank/GHD.lean) |
| `𝓡(A)`, `𝓘(A)`, height `h(A)` | `shores`, `interFamily`, `HasChain`, `height` | [`Height.lean`](SignRank/Height.lean) |
| order complex `Δ(P)`, induced map `Δ(φ)` | `TauCeti.AbstractSimplicialComplex.orderComplex`, `TauCeti.AbstractSimplicialComplex.orderComplexMap` | TauCeti `AlgebraicTopology/SimplicialComplex/OrderComplex.lean` |
| map `φ` of the proof of Theorem 27 | `hull`, `hullHom`, `ClosedFace` | [`ChainHeight.lean`](SignRank/ChainHeight.lean) |
| cell `C(T, s)` | `cell`, `largeCell` | [`Random.lean`](SignRank/Random.lean) |
| random sign matrix | `toSign` | [`Random.lean`](SignRank/Random.lean) |
| Hadamard matrix | `dot`, `hadamard` | [`Hadamard.lean`](SignRank/Hadamard.lean) |
| projective plane | `Configuration.ProjectivePlane` | Mathlib `Combinatorics/Configuration.lean` |
| signed incidence matrix of a projective plane | `signedIncidence` | [`ProjectivePlane.lean`](SignRank/ProjectivePlane.lean) |
| sign vectors `(sign f_1(x), …, sign f_t(x))` (Theorem 33) | `signPatterns` | [`Warren.lean`](SignRank/Warren.lean) |
| incidences, the polynomials `⟨u_ℓ, v_p⟩` (proof of Proposition 34) | `Inc`, `bilinear` | [`PlaneSignRank.lean`](SignRank/PlaneSignRank.lean) |
| vertex–facet incidence graph `G` | `Incidence` | [`ProjectivePlane.lean`](SignRank/ProjectivePlane.lean) |
| total sign matrix | `IsTotal` | [`Questions.lean`](SignRank/Questions.lean) |
| vertices and facets of a polytope | `TopologicalFLM.vertices`, `TopologicalFLM.Radial.Face` | [`Polytopes.lean`](../2609.10402/TopologicalFLM/Polytopes.lean), [`RadialPolytope.lean`](../2609.10402/TopologicalFLM/RadialPolytope.lean) |

**Partial sign matrices.** A partial sign matrix is a real matrix `A : I → J → ℝ` with rows `I`
and columns `J`; the entries `1` and `-1` are specified and every other value stands for a star.
The signed columns are `Label J = J ⊕ J`, with `inl j = j⁺` and `inr j = j⁻`; a signed row
`a : Label I` hits the signed columns of its sign pattern (`Sign.hit`).

**Sign complex.** `S(A)` is used in barycentric coordinates: `Sign.points A` is the set of
probability vectors on `Label J` whose support is hit by one signed row, with the involution
`Sign.neg A` exchanging `j⁺` and `j⁻`. Its image under `kappa`, `p ↦ (p(j⁺) − p(j⁻))_j`, is the
printed realization `⋃ conv{±e_j}` (`kappa_image_points`), and `ind^lin` is defined through it. The
combinatorial complex is `faces A`, a precomplex on `Label J`. The index and coindex follow the
library's convention for the empty complex, `ind(∅) = −1` (`TopComb.index_empty`), where the paper
takes the minimum and maximum over `d ≥ 0`; Theorem 27 uses it for `h(A) = 0`, when `S(A)` is empty.

**Sign rank.** `SignRankLE A d` asks for nonzero vectors `u_i, v_j ∈ ℝ^d` with `⟪u_i, v_j⟫` of the
sign of every specified entry, as in Section 2.1 and the proof of Lemma 1. For a matrix with a
specified entry, the least such `d` is the least rank of a real matrix with these signs.

**Gap Hamming Distance.** Words `{0, 1}ⁿ` are `Fin n → Bool`. `vr n k` is `VR(Q_n, k)` for all `n`
and `k` (the library's `HammingVR.vr`); for `k < n` it is the library's flag complex
`HammingVR.complex n k hk` (`vr_eq`), with the free involution `vrAction` of its realization induced
by the complement `x ↦ x̄`. The cube is `[-1, 1]ⁿ` with the involution `x ↦ -x`, the image of the
printed `[0, 1]ⁿ` with `x ↦ 1 − x` under `x ↦ 2x − 1`. `tOf k` is the paper's `t`: the largest
`t ≤ 2k` with `k > t/2 + 2√(t log t)`, with the natural logarithm, as in the Chernoff bound of
Claim 23. `ℤ₂`-complexes are simplicial complexes with a free simplicial involution, as in
Section 2; `lemma_22` gives a subcomplex of `VR(Q_n, k)` closed under the complement, with the
inclusion of realizations a closed embedding.

**Probability.** A uniformly random `N × N` sign matrix is a uniformly random element of
`Fin N → Fin N → Bool`, and "with probability `1 − o(1)`" says that the fraction of the `2^{N²}`
matrices without the property tends to `0`. Logarithms in Lemma 30 and Theorem 29 are to base `2`.

**Polytopes.** In Theorem 38 a centrally symmetric polytope `P ⊆ ℝ^d` is a compact convex set with
finitely many extreme points (`vertices P`, `N` of them), symmetric about the origin and with the
origin in its interior, as in arXiv:2609.10402. Its facets are its maximal faces exposed by linear
functionals, each recorded by its set of vertices (`Maximal (Radial.Face P)`, `M` of them).
`theorem_38` has `ℝ^d = EuclideanSpace ℝ (Fin d)`; `theorem_38_explicit` gives
`dim E ≤ 8 log N log M` in every finite-dimensional real normed space `E`.

**Questions and the conjecture.** Question 7 asks for `rank^±(A) ≤ f(d)` whenever
`ind(S(A)) = d`, and Question 9 for `d ≤ f(VC(A))` whenever `coind(S(A)) ≥ d`, for total
matrices with finitely many rows and columns. Question 37 is stated for nonempty finite strongly
regular Hausdorff CW complexes with a fixed-point-free involution permuting the closed cells, with
`O(log N log M)` as `C log N log M` for a constant `C`.

## Differences from the paper

**Lemma 1 and Corollary 2.** The statements assume that `A` has a row or a column, as the paper
implicitly does; for the empty matrix `rank^±(A) = 0` and `ind^lin(S(A)) = 0`. This convention is
confirmed by the author. `signRank A` is the least dimension of nonzero vectors realizing the signs
of `A`, as in Section 2.1 and the proof of Lemma 1. For a matrix all of whose entries are `∗`, with
a row or a column, it is `1`, while the least rank of a real matrix with these signs, as defined in
the introduction, is `0`. Since `ind^lin(S(A)) = 0` for such a matrix (the printed minimum is over
`d ≥ 0`), Lemma 1 holds for it with `signRank`. This convention is confirmed by the author.

**Theorems 3, 4 and Lemma 5.** The paper prints `rank^±(GHD_k^n) ≥ (1 − o_k(1))·2k` with
`o_k(1) = O(√(log k / k))`, and `coind ≥ (1 − o_k(1))·2k` for `S(GHD_k^n)` and `VR(Q_n, k)`. The
Lean statements give the lower-order terms explicitly, for all `k < n/2`: `theorem_3` is
`rank^±(GHD_k^n) ≥ 2k − 4√(2k log 2k)`, `theorem_3_ratio` is
`rank^±(GHD_k^n) ≥ (1 − 4√(log k / k))·2k` for `k ≥ 2`, and `lemma_5` and `theorem_4` give coindex
at least `t = tOf k ≥ 2k − 1 − 4√(2k log 2k)`, the bound obtained in the proof of Lemma 22. This
reading is confirmed by the author.

**Proposition 6.** `proposition_6` assumes `VC(A) ≥ 1`; for `VC(A) = 0` the printed inequality says
`coind(S(A)) ≥ −1`. The chain (3) (`chain_3`) is stated for every `A` with a row or a column; its
first inequality is the form `d + 1 ≤ VC(A) → d ≤ coind(S(A))`. This convention is confirmed by the
author.

**Lemma 14.** The paper states Lemma 14 for a finite cover of a CW complex by subcomplexes;
`lemma_14` is stated for a finite simplicial complex covered by finitely many nonempty subcomplexes,
which is the case used in the proof of Lemma 22. This version is confirmed by the author.

**Fact 16.** The statement assumes `2k < n`, the range in which `GHD_k^n` is defined. This
convention is confirmed by the author.

**Lemma 18.** `lemma_18` is stated for the `r`-skeleton of the cube `[0, 1]ⁿ`, and `lemma_18_cube`
for `[-1, 1]ⁿ`. For `r ≤ n − 1` this is the `r`-skeleton `H_n^{(r)}` of the boundary of the cube,
which is the range used in the paper (`r = k` and `r = t`, both less than `n`). This version is
confirmed by the author.

**Theorem 21.** The paper prints that `VR(Q_n, k)` is `(α_{n,k} − 2)`-connected; this is
`theorem_21_of_le`, for every integer `m ≤ α_{n,k} − 2`. `theorem_21` states that `VR(Q_n, k)` is
`(⌈α_{n,k}⌉ − 2)`-connected, one more than `⌊α_{n,k}⌋ − 2` when `α_{n,k}` is not an integer. For
`n ≤ k` the sum in `α_{n,k}` is empty and the complex is a simplex, `m`-connected for every `m`
(`connGE_vr_of_le`); `theorem_21` and `theorem_21_of_le` cover this case with the convention
`x/0 = 0`.

**Lemma 22.** The paper prints a `(1 − o_k(1))·2k`-connected complex. As for Lemma 5, `lemma_22`
gives the term explicitly: the complex is `r`-connected with `r ≥ 2k − 2 − 4√(2k log 2k)` for all
`k < n/2`, where `r = t − 1` and `t = tOf k` (`lemma_22_vrT`). This reading is confirmed by the
author.

**Theorem 26.** The paper prints `ω_◇(S(A))/2 ≤ VC(A)`. The Lean statement `theorem_26` has
`ω_◇(S(A)) ≤ 2 VC(A) + 1`, which is the printed inequality for even `ω_◇(S(A))`
(`theorem_26_even`). For odd `ω_◇(S(A))` the printed inequality does not hold in general: the
`1 × 1` matrix `(+1)` has `ω_◇ = 1` and `VC = 0`, and the `4 × 3` matrix with rows `+++`, `++−`,
`+−+`, `−++` has `ω_◇ = 3` and `VC = 1`. This correction is confirmed by the author.

**Lemma 30.** The paper prints `|T| ≥ (1 + ε) log N` and `|C(T, s)| ≤ C₁ log N`; `lemma_30` reads
`log` as `log₂`, as in its proof. This reading is confirmed by the author.

**Theorem 33.** The statement assumes `k ≥ 1`: for `k = 0` (constant polynomials, `m ≥ 1`) there
is one sign vector while `(ckt/m)^m = 0`. The constant is `c = 32e` (`theorem_33_explicit`); for
`m = 0` the bound is `1`, with `x/0 = 0`. This reading is confirmed by the author.

**Proposition 34.** The paper states that for the random signing `A` of the incidences of
`PG(2, q)`, with probability `1 − o(1)`, `ind(S(A)) ≤ 1` and `rank^±(A) ≥ Ω(√N)`. The index half
`proposition_34_index` holds for every signing of the incidences of every finite projective plane
(Mathlib's `Configuration.ProjectivePlane` with finitely many points), so with probability `1`.
This version is confirmed by the author. The sign rank half is proved for every finite projective
plane with `N` points, with the signings `σ : L → P → Bool` uniformly distributed (the values off
the incidences do not enter `A`), `Ω(√N)` as `γ √N` with `γ = 2^{−18}` and `o(1)` as `N / 2^N`
(`proposition_34_signRank_le`); `proposition_34` combines both halves. This reading of the sign
rank half is confirmed by the author.

**Theorem 38.** The polytope is assumed to have the origin in its interior, so to be
`d`-dimensional, as the paper implicitly does; the constant is `c = 8`. This convention is confirmed
by the author.

### Related results

Consequences of Theorem 33 for results of J. E. Goodman and R. Pollack (*Upper bounds for
configurations and polytopes in ℝ^d*, 1986) and of N. Alon, P. Frankl and V. Rödl (*Geometrical
realization of set systems and probabilistic communication complexity*, 1985):

| Result | Lean | File |
| --- | --- | --- |
| At most `n^(d(d+1)n)` order types of `n ≥ 87` labelled points in `ℝ^d`, and an explicit bound for all `n` | `ncard_orderTypes_le`, `ncard_orderTypes_le_explicit` | [`OrderTypes.lean`](SignRank/OrderTypes.lean) |
| At most `n^(d(d+1)n)` labelled polytopes with `n ≥ 87` vertices in `ℝ^d` | `ncard_labelledPolytopes_le` | [`OrderTypes.lean`](SignRank/OrderTypes.lean) |
| Set systems realized by points and hyperplanes: Theorem 1.1 (ii) and the lower bound of Corollary 1.3 | `two_pow_le_entropy`, `half_sub_lt_realizationDim` | [`OrderTypes.lean`](SignRank/OrderTypes.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/2609.10402`](../2609.10402/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from 2609.10402 (namespace `TopologicalFLM`): the sign complex `Sign.points`, `Sign.neg`,
  `Sign.hit`, the VC dimension `Sign.vc`, `Sign.coindex_of_max`, `Sign.vc_zero_bound`,
  `Sign.row_bound`, free simplicial involutions `Algorithms.Involution` with
  `Simplicial.exists_facet` and `Simplicial.facetMap`, the topological FLM theorem `topologicalFLM`,
  for Proposition 8 the exchange polytopes `Exchange.small`, `Exchange.body`, `Exchange.no_pair`
  with `Ball.coindex` and `Ball.pair_one_iff`, and for Theorem 38 the bound `Ball.polytope_flm`
  (`d ≤ 4 log N log M` in dimension `d + 1`) with `vertices`, `finite_hull`, `Radial.Face`,
  `Radial.radial`, `Radial.expose` and `Radial.face_extend`;
* from the library: `IndexLE`, `index`, `CoindexGE`, `Z2.ind`, `Z2.coind`, `ConnGE`,
  `ConnectedCover.coindex`, the nerve lemma `Nerve.nonempty_homotopyEquiv_realization_nerve`,
  Björner's connectivity nerve lemma `Nerve.connGE_realization_of_nerve`,
  `simplex`, for Section 4 `VR(Q_n, k)` as `HammingVR.vr`, the cube and the connectivity of its
  skeleta (`Polytope/Cube.lean`), the equivariant extension over cube skeleta (through
  `HammingVR.coindexGE_of_connGE_carrier`), the Vietoris–Rips complexes of the Hamming cube with the
  connectivity of their face carriers (`HammingVR.connGE_carrier`, `HammingVR.connGE_realization`)
  and the binomial tail bound `sum_choose_Ioc_le`, and for Theorem 27, Lemmas 28 and 35 the index
  bounds through barycentric subdivisions and order complexes `indexLE_orderComplex_of_monotone` and
  `indexLE_realizationMap_of_faceMonotone`, with Lemma 28 as `orderComplexMap_comp_eq_of_commute`;
* for Theorem 33, the library's count of strict sign patterns `RealAlg.card_le_of_strictSigns`
  (Warren's argument, with a Bézout bound for triangular systems, corner charts, Lagrange
  multipliers and TauCeti's Morse–Sard theorem; `lib/TopComb/RealAlg/`), and from 2609.10402 the
  binomial bound `sum_choose_le_exp_mul_div_pow`;
* from the vendored PaperLib: the nerve of a cover `AbstractSimplicialComplex.nerve`, with
  provenance in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run. The packages it requires have
their own checks (`../../lib/scripts/verify.sh`, `../2609.10402/scripts/verify.sh`).

## Layout

```
SignRank/Defs.lean             sign rank, crosspolytope realization, linear index, S(A), GHD
SignRank/Background.lean       Proposition 11, Corollary 12, Lemmas 13, 14
SignRank/MainLemma.lean        Lemma 1, the remark after it, Corollary 2
SignRank/Universality.lean     Lemmas 10, 15, Claim 24
SignRank/VC.lean               Definition 25, Theorem 26, Proposition 6, the chain (3)
SignRank/GHDUpper.lean         Fact 16
SignRank/Rips.lean             Definition 19, Lemma 18, Theorem 21, Claim 23
SignRank/GHD.lean              Lemma 20, Theorem 17, Lemma 5 and the remark after it, Theorems 4, 3
SignRank/GHDLogBound.lean      the bound (1) of Hatami, Hosseini and Meng, sign rank with margin
SignRank/Subcomplex.lean       Lemma 22: the subcomplex VR^t(Q_n, k), Steps 1–3 of its proof
SignRank/Height.lean           the intersection family 𝓘(A) and the height h(A)
SignRank/Random.lean           Lemma 30, Theorem 29 (height bound)
SignRank/Hadamard.lean         Lemma 31, the lower bound of Theorem 32
SignRank/SignComplex.lean      S(A) as an abstract simplicial complex with its free involution
SignRank/ChainHeight.lean      Lemma 28, Theorem 27
SignRank/IndexBounds.lean      Theorems 29 and 32
SignRank/ProjectivePlane.lean  Lemma 35, the index half of Proposition 34
SignRank/Warren.lean           Theorem 33 (Warren)
SignRank/PlaneSignRank.lean    the sign rank half of Proposition 34, Proposition 34
SignRank/VCvsCoindex.lean      Proposition 8
SignRank/Questions.lean        Questions 7, 9, 37, Conjecture 39, Question 9 implies Conjecture 39
SignRank/FLM.lean              Theorem 38
SignRank/OrderTypes.lean       order types, labelled polytopes and set systems (related results)
Audit.lean                     statements and axiom checks
AuditGHDLogBound.lean          the same for GHDLogBound.lean
scripts/verify.sh              verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
