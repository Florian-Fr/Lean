# On affine Tverberg-type results without continuous generalization

> F. Frick, *On affine Tverberg-type results without continuous generalization*,
> [arXiv:1702.05466](https://arxiv.org/abs/1702.05466).

The package formalizes the results of Sections 2–4 listed below, including the shellability of
multiple chessboard complexes and their balanced symmetric versions in Theorems 3.1 and 3.2.
Conjectures 2.1, 2.2 and 2.3 are definitions;
Conjecture 2.2 is proved, Conjecture 2.3 follows from Pór's theorem, and Conjecture 2.1 is refuted;
Problem 2.6 is a definition with its answered cases. Theorem 4.5 is proved for `d ≥ 3`, and
for all `d ≥ 1` with the three exceptions `(r, d) = (4, 1), (4, 2), (9, 1)` (see "Differences from the
paper"). The rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`AffineTverbergType`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Conjecture 2.1, the AP conjecture is false | `corollary_2_9_not_APConj` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Conjecture 2.2, the affine AP conjecture holds | `affAPConjEq` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| §2, prescribable tuples have `dᵢ ≥ ⌊d/2⌋` | `half_le_of_affPrescribableEq`, `half_le_of_topPrescribableEq` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| §2, the AP conjecture for `r = 2` | `apConj_two` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| Conjecture 2.3 (Bukh–Loh–Nivasch), proved by Pór | `conjecture_2_3`, `TopComb.por_occurs`, `TopComb.por_not_occurs` | [`Remarks.lean`](AffineTverbergType/Remarks.lean), [`Por/Theorem.lean`](../../lib/TopComb/Por/Theorem.lean) |
| Conjecture 2.3, density form of the first half | `TopComb.exists_dense_occurs_of_colorful` | [`Por/Main.lean`](../../lib/TopComb/Por/Main.lean) |
| Conjecture 2.3, continuous relaxation is false | `corollary_2_9_not_topBLN` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.5 | `theorem_2_5` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.7 | `theorem_2_7`, `affAPConjEq`, `affPrescribableEq_of_bounds` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.8 | `theorem_2_8` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Corollary 2.9 | `corollary_2_9`, `corollary_2_9_tup123`, `corollary_2_9_not_APConj`, `corollary_2_9_not_topBLN` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.4 (Bukh–Loh–Nivasch, cited) | `theorem_2_4`, `exists_colorful_tup123` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| Remark before Problem 2.6, optimality | `problem_2_6_balanced_optimal`, `TopComb.exists_sarkaria_config_two` | [`Remarks.lean`](AffineTverbergType/Remarks.lean), [`Tverberg/Constraints/Sarkaria.lean`](../../lib/TopComb/Tverberg/Constraints/Sarkaria.lean) |
| Problem 2.6, balanced tuples and `r = 2` | `problem_2_6_of_balanced`, `problem_2_6_two` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| Corollary 2.9, affine form of `TopBLN` | `topBLN_affine` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Remark after Corollary 2.9, tame maps | `theorem_2_8_tame` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| Lemma 2.10, for every balanced tuple | `lemma_2_10` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Lemma 2.11 (Özaydin, cited) | `lemma_2_11` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Theorem 2.12 | `theorem_2_12`, `theorem_2_12_prescribable` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Corollary 2.13 | `corollary_2_13` | [`Section2.lean`](AffineTverbergType/Section2.lean) |
| Remark after Corollary 2.13 (BFZ, cited) | `corollary_2_13_not_isPrimePow` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |
| Theorem 3.1 (Jojić–Vrećica–Živaljević, cited) | `theorem_3_1`, `TopComb.isShellable_multiChessCx` | [`Chessboard.lean`](AffineTverbergType/Chessboard.lean), [`Chessboard/Shelling.lean`](../../lib/TopComb/Combinatorics/Chessboard/Shelling.lean) |
| Theorem 3.2 (Jojić–Vrećica–Živaljević, cited) | `theorem_3_2`, `theorem_3_2_sigmaCx`, `TopComb.isShellable_symmetricMultiChessCx`, `TopComb.isShellable_sigmaCx` | [`SymmetricChessboard.lean`](AffineTverbergType/SymmetricChessboard.lean), [`Chessboard/SymmetricShelling.lean`](../../lib/TopComb/Combinatorics/Chessboard/SymmetricShelling.lean), [`Chessboard/SigmaBridge.lean`](../../lib/TopComb/Combinatorics/Chessboard/SigmaBridge.lean) |
| Lemma 3.3 (Volovikov, cited), finitistic cohomology spheres | `lemma_3_3_cohomologySphere` | [`Volovikov.lean`](AffineTverbergType/Volovikov.lean), [`FinitisticSphere.lean`](../../lib/TopComb/Volovikov/FinitisticSphere.lean) |
| Lemma 3.3 (Volovikov, cited), linear representation spheres | `lemma_3_3`, `TopComb.exists_eq_zero_of_representation`, `TopComb.Volovikov.not_equivariant_of_isNConnected` | [`Remarks.lean`](AffineTverbergType/Remarks.lean), [`Volovikov/Representation.lean`](../../lib/TopComb/Volovikov/Representation.lean), [`Volovikov/Assembly.lean`](../../lib/TopComb/Volovikov/Assembly.lean) |
| Theorem 3.4 | `theorem_3_4` | [`Section3.lean`](AffineTverbergType/Section3.lean) |
| Theorem 4.1 (Soberón, cited) | `theorem_4_1` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Theorem 4.2 | `theorem_4_2` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Lemma 4.3 (Dold, cited) | `lemma_4_3`, `TopComb.lemma_9_6_cyclic` | [`Remarks.lean`](AffineTverbergType/Remarks.lean), [`Prime/Ozaydin.lean`](../../lib/TopComb/Prime/Ozaydin.lean) |
| Theorem 4.4 | `theorem_4_4` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Remark after Theorem 4.4, `C_{2r}^{*k}` | `theorem_4_4_cycleJoin`, `TopComb.isConnBelow_poly_cycPre`, `TopComb.exists_mem_J_not_mem_CycleJoin` | [`Remarks.lean`](AffineTverbergType/Remarks.lean), [`Spaces/CycleJoin.lean`](../../lib/TopComb/Spaces/CycleJoin.lean) |
| Theorem 4.5, composite `r` | `theorem_4_5`, `theorem_4_5_le` | [`Section4.lean`](AffineTverbergType/Section4.lean) |
| Theorem 4.5 for all `d ≥ 1`, with the exceptional pairs | `theorem_4_5_all_dims`, `theorem_4_5_all_dims_le`, `theorem_4_5_iff` | [`LowDimensions.lean`](AffineTverbergType/LowDimensions.lean), [`LowDimensionsSharp.lean`](AffineTverbergType/LowDimensionsSharp.lean) |
| Remark after Theorem 4.5, Basu–Ghosh (cited), `d ≥ 3` | `theorem_4_5_basuGhosh` | [`Remarks.lean`](AffineTverbergType/Remarks.lean) |

**Not formalized:** Problem 2.6 in general (an open problem; it is a definition, see "Definitions");
the remark before Problem 2.6 for balanced
tuples with some `dᵢ = d`, which occur only for `d ≤ r` and which Sarkaria's configuration does not
cover; the remarks after Theorem 4.5 for `d ≤ 2`, which the library's construction of `𝔖_r`-maps on
deleted products does not reach, and, from §5 of arXiv:1510.07984, for composite prime powers `r`,
which the library's constructions do not cover; the remark that the affine analog of the
`C_{2r}^{*k}` result is open, an open problem stated informally; and the informal remarks of the
introduction and of Section 4 on history and methods.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Tverberg prescribable, affinely Tverberg prescribable | `TopComb.TopPrescribableEq`, `TopComb.AffPrescribableEq` | [`Prescribable/Exact.lean`](../../lib/TopComb/Prescribable/Exact.lean) |
| Tverberg admissible | `TvAdmissible` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.1, AP conjecture | `APConj` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.2, affine AP conjecture | `AffAPConjEq` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.3 | `Conjecture_2_3` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| generic sequences: general position of the lift `(1, xᵢ)` | `TopComb.GP`, `TopComb.lift` | [`Por/Defs.lean`](../../lib/TopComb/Por/Defs.lean) |
| colorful partitions, occurring as Tverberg partitions | `TopComb.Colorful`, `TopComb.Occurs` | [`Prescribable/Inputs.lean`](../../lib/TopComb/Prescribable/Inputs.lean) |
| Conjecture 2.3, continuous relaxation | `TopBLN`, `TopOccurs` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| Conjecture 2.3, density form of the first half | `TopComb.PorStatement` | [`Prescribable/Inputs.lean`](../../lib/TopComb/Prescribable/Inputs.lean) |
| Problem 2.6, for one tuple | `Problem_2_6` | [`Defs.lean`](AffineTverbergType/Defs.lean) |
| coordinates `λ_S` of the barycentric subdivision | `TopComb.lam` | [`Decomp/Superlevel.lean`](../../lib/TopComb/Decomp/Superlevel.lean) |
| `C_{2r}^{*k} ⊆ [r]^{*2k}` | `TopComb.CycleJoin`, `TopComb.cycPre` | [`Spaces/CycleJoin.lean`](../../lib/TopComb/Spaces/CycleJoin.lean) |
| simplex `Δ_N`, `W_r^{⊕d}`, its sphere, deleted join | `TopComb.Simplex`, `TopComb.W`, `TopComb.SW`, `TopComb.J` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| intersecting face images | `TopComb.ImagesMeet` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| multiple chessboard complex | `TopComb.multiChessCx`, `TopComb.Chessboard.legalPre` | [`Chessboard/Complex.lean`](../../lib/TopComb/Combinatorics/Chessboard/Complex.lean), [`Chessboard/Facets.lean`](../../lib/TopComb/Combinatorics/Chessboard/Facets.lean) |
| symmetric multiple chessboard complex, nonnegative capacities | `TopComb.symmetricMultiChessCx`, `TopComb.Chessboard.symmetricPre` | [`Chessboard/SymmetricComplex.lean`](../../lib/TopComb/Combinatorics/Chessboard/SymmetricComplex.lean), [`Chessboard/SymmetricBasic.lean`](../../lib/TopComb/Combinatorics/Chessboard/SymmetricBasic.lean) |
| symmetric multiple chessboard complex, capacities `dᵢ + 1` | `TopComb.SigmaSet`, `TopComb.sigmaCx` | [`Spaces/Deleted.lean`](../../lib/TopComb/Spaces/Deleted.lean), [`Spaces/Chessboard.lean`](../../lib/TopComb/Spaces/Chessboard.lean) |
| affine maps on `[r]^{*(n+1)}`, collapsing an orbit | `AdmissiblePrescribable.joinAff`, `AdmissiblePrescribable.CollapsesOrbit` | [`Results/OrbitCollapse.lean`](../2612.02152/AdmissiblePrescribable/Results/OrbitCollapse.lean) |

**Prescribability.** The encodings are the library's (`TopComb`). The paper prescribes faces of
dimensions exactly `dᵢ` (§2). The library's `TopPrescribable` and `AffPrescribable` prescribe
dimensions `≤ dᵢ`; the exact notions are proved equivalent to them (`topPrescribableEq_iff`,
`affPrescribableEq_iff`), by monotonicity in `N` and padding of faces. The first half of
Conjecture 2.3 is `TopComb.PorStatement` (library).

**Faces.** `Δ_N` is `Simplex N ⊆ ℝ^{N+1}`; a face is a vertex set `σ : Finset (Fin (N + 1))`, and
`dim σ = dᵢ` is `#σ = dᵢ + 1`. `ImagesMeet f σ` says `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`.

**Affine maps.** An affine map `Δ_N → ℝ^d` is given by its vertex images `p : Fin (N + 1) → ℝ^d`,
which may repeat. The paper's equivalent point-set form is `affPrescribableEq_iff_points`, for
sequences of points (repetitions allowed); this is at least as strong as the form for sets.

**Joins and chessboard complexes.** `(Δ_n)^{*r}_Δ ≅ [r]^{*(n+1)}` is the deleted join `J r n`,
`W_r^{⊕d}` is `W r d` (tuples of vectors with sum zero), its sphere is `SW r d`, and the symmetric
multiple chessboard complex `Σ_{N+1,r}^{d₁+1,…,d_r+1}` is `SigmaSet r N dd` (realization) and
`sigmaCx r N dd` (abstract complex). The `ℤ/r`-action on `[r]^{*(n+1)}` is the `r`-cycle
`finRotate r`; affine maps on it are `joinAff p`; `CollapsesOrbit f z` says `f` is constant on the
orbit of `z`.

**Multiple chessboard complexes.** `multiChessCx m k` has the vertex set
`{v : Fin m × Fin n // 0 < k v.2}`. Its faces are the nonempty rook configurations with at most
one rook in each row and at most `k i` rooks in column `i`. The underlying face predicate is
`Chessboard.legalPre Finset.univ k`; restricting to this vertex set excludes the squares in
zero-capacity columns. Under the size bound of Theorem 3.1 and with `∑ i, k i > 0`, its
dimension is `∑ i, k i - 1`. If all capacities are zero, the complex has no nonempty faces.

**Symmetric multiple chessboard complexes.** `symmetricMultiChessCx m k` allows a rook
configuration if some permutation of `k` bounds its column sizes. Its balanced-capacity condition
is `∀ i j, k i ≤ k j + 1`. When the total capacity is positive, all board squares are vertices,
since the capacities may be permuted; when it is zero, the vertex type is empty and the shelling
is empty. The same dimension convention as for `multiChessCx` applies under the size bound.
`theorem_3_2_sigmaCx` states the result for `sigmaCx r N e`, whose board has `N + 1` rows and
capacities `e i + 1`. `Chessboard.mem_sigmaCx_iff_image_mem_symmetricPre` proves exact agreement
of the faces under the product-to-indexed-join vertex bijection.

**Continuous relaxation of Conjecture 2.3.** `TopBLN r d` asks that every colorful partition
occur, for every continuous map `Δ_N → ℝ^d` with `N` large, along an order embedding of the index
set into the vertices of `Δ_N`.

**Cohomology spheres.** In [`TopComb.Volovikov`](../../lib/TopComb/Volovikov/CohomologySphere.lean),
`AcyclicThrough k X n` means that ordinary singular cohomology over the field `k` has rank
one in degree zero and vanishes in degrees `1` through `n`. This is equivalent to nonemptiness
and vanishing reduced homology through `n`. The predicate `IsCohomologySphere k Y n` requires
rank one in degrees zero and `n` and vanishing elsewhere for `n > 0`. For `n = 0` the rank in
degree zero is two. A space is `TopComb.Cech.Finitistic` if every open cover has an open
refinement with finite-dimensional nerve.

## Differences from the paper

**Section 2, before Conjecture 2.1.** The paper shows with points on the moment curve that sets of
at most `⌊d/2⌋` points do not take part in Tverberg partitions, and concludes that prescribable
tuples have `dᵢ ≥ ⌊d/2⌋`. `half_le_of_affPrescribableEq` and `half_le_of_topPrescribableEq` state
this conclusion, for `r ≥ 2`. This reading is confirmed by the author.

**Conjecture 2.3.** The paper calls a point set generic if it avoids the zero set of a finite
family of polynomials expressing geometric predicates, following Bukh–Loh–Nivasch.
`Conjecture_2_3` reads "generic" as general position of the lifted sequence: any `p ≤ d + 1` of
the vectors `(1, xᵢ) ∈ ℝ^{d+1}`, cut to their first `p` coordinates, are linearly independent
(`TopComb.GP`, `TopComb.lift`). This is a finite family of polynomial conditions, and the generic
sequences of every length are dense (`TopComb.dense_generic`). `conjecture_2_3` proves both halves
for `r ≥ 2` from Pór's theorem (`TopComb.por_occurs`, `TopComb.por_not_occurs`). This reading is
confirmed by the author.

**Theorem 2.4.** `theorem_2_4` states the cases of Bukh–Loh–Nivasch as instances of
`conjecture_2_3`: `d ≤ 2`, and `d = 3` for partitions whose classes have sizes `2, 3, 4, …, 4`,
with the labels of the classes in this order. Such colorful partitions exist
(`exists_colorful_tup123`). This encoding is confirmed by the author.

**Remark before Problem 2.6.** The paper remarks that `(r−1)(d+2)+1` points are optimal for
balanced Tverberg admissible tuples. `problem_2_6_balanced_optimal` proves it for `r` a prime power
(the case of Theorem 2.12) and tuples with all `dᵢ < d`, from Sarkaria's configuration
(`TopComb.exists_sarkaria_config_two`), which gives an affine map of `Δ_N`, `N < (r−1)(d+2)`,
without the Tverberg partition. Balanced tuples with some `dᵢ = d` are not covered; they occur only
for `d ≤ r`. This version is confirmed by the author.

**Problem 2.6.** `Problem_2_6 r d dd` is the question for one tuple, for sequences of
`(r−1)(d+2)+1` points that may repeat; a positive answer for sequences gives one for sets.
`problem_2_6_of_balanced` and `problem_2_6_two` answer it for balanced tuples with `r` a prime
power and for `r = 2`. This reading is confirmed by the author.

**Theorem 2.7.** The first half of Conjecture 2.3 says that every colorful partition occurs as a
Tverberg partition in every sufficiently long sequence of generic points. `TopComb.PorStatement`
states the consequence that the proofs use: for every colorful partition there is a length `M`
such that the sequences of `M` points in which it occurs are dense. The first half of the
conjecture implies it, because generic sequences are dense.
`TopComb.exists_dense_occurs_of_colorful` proves this form for all `r` and `d`. The paper proves
that Conjecture 2.3 implies Conjecture 2.2; `theorem_2_7` assumes only this form. This version is
confirmed by the author.

**Remark after Corollary 2.9.** The maps of Theorem 2.8 are affine on the simplices of the first
barycentric subdivision. `theorem_2_8_tame` writes such a map as `z ↦ ∑_S λ_S(z) w_S`, where
`λ_S(z)` (`TopComb.lam`) are the coordinates of `z` in the barycentric subdivision; the distance to
the skeleton in the proof of Theorem 2.8 is replaced by the weight `∑_{|S| > k+1} λ_S(z)`, which
vanishes exactly on the `k`-skeleton. It is stated for faces of dimensions `≤ dᵢ`, which includes
the exact dimensions. This encoding is confirmed by the author.

**Lemma 2.11, Corollary 2.13 and Theorems 4.1, 4.2 and 4.4.** The Lean statements omit printed
hypotheses that the proofs do not use. `lemma_2_11` and `theorem_4_4` do not assume `d ≥ 1`.
`corollary_2_13` assumes `d ≤ r` but not `d ≥ 2`. `theorem_4_1` and `theorem_4_2` assume `r ≥ 1`
in place of `r ≥ 2`, and do not assume `d ≥ 1`.

**Remark after Corollary 2.13.** The paper refers to Theorem 4.2 of arXiv:1510.07984 for constant
tuples that are not prescribable when `r` is not a prime power. `corollary_2_13_not_isPrimePow`
states the case `((r−1)k, …, (r−1)k)` in dimension `rk`, `k ≥ 2`, for every `r ≥ 2` that is not a
prime power; it follows from Theorem 1.4 (b) of arXiv:2612.02152. This reading is confirmed by the
author.

**Lemma 3.3, cohomology spheres.** `lemma_3_3_cohomologySphere` uses mod-`p` singular
cohomology, a nonempty source and a finitistic paracompact Hausdorff target. This includes
compact Hausdorff targets and paracompact Hausdorff targets of finite covering dimension.
Only the target must lack a global fixed point. The cohomology groups alone cannot suffice
for arbitrary spaces. For nontrivial `G` and `n > 0`, the free space `EG × Sⁿ` has the
cohomology of `Sⁿ` and receives an equivariant map from the contractible space `EG`
([`cohomologySphere_counterexample`](../../lib/TopComb/Volovikov/InfiniteExample.lean)).
This reading is confirmed by the author.

**Lemmas 3.3 and 4.3.** Lemma 3.3 is formalized for linear representation spheres: `lemma_3_3`
takes `Y = S(V)` for a real representation `V` of dimension `n + 1` without nonzero fixed vectors
(equivalently, without fixed points on `S(V)`), and an `n`-connected space `X` in place of the
mod-`p` cohomology hypothesis; `X` need not be fixed-point free. A `G`-map to `S(V)` is encoded as
a `G`-map to `V` without zeros. `lemma_4_3` is Lemma 4.3 for an `n`-connected topological space
with a continuous action in place of an `n`-connected CW complex, and `V` of dimension at most
`n + 1`. This reading is confirmed by the author. The proof of Theorem 3.4 uses the case
`TopComb.Volovikov.not_equivariant_of_isNConnected`: an elementary abelian `p`-subgroup of `𝔖_r`
acting on `Y = S(W_r^{⊕D})`. The proof of Theorem 4.4 uses the case `TopComb.lemma_9_6_cyclic`:
`G = ℤ/p` acting on `K = [p]^{*(n+1)}` with `(p−1)d ≤ n`, and `V = W_p^{⊕d}`. These two cases are
confirmed by the author.

**Theorem 3.4.** The paper's complex on `n` vertices is the complex on the vertices of `Δ_N` in
`theorem_3_4`, with `n = N + 1`. So the statement assumes `n ≥ 1`, as the paper implicitly does,
and the condition `n ≥ m + 2` reads `(r−1)(d+1) ≤ N`. This convention is confirmed by the author.

**Remark after Theorem 4.4.** In `theorem_4_4_cycleJoin`, `n + 1 = 2k` is written as `n = 2m + 1`,
and `C_{2r}^{*k}` is the subset `TopComb.CycleJoin r n` of the deleted join model `J r n`: the
points whose labels `x` in a coordinate `2b` and `y` in the coordinate `2b + 1` satisfy `x = y` or
`x = y + 1`. Its connectivity is proved for the polyhedron of the corresponding subcomplex of
`[r]^{*(n+1)}` (`TopComb.isConnBelow_poly_cycPre`). This encoding is confirmed by the author.

**Theorem 4.5.** The paper states: for a composite `r ≥ 4`, an integer `d ≥ 1` and `n = (r−1)d`,
there is a continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit to a point.
`theorem_4_5` states this for `d ≥ 3`, as does Theorem 9.8 of arXiv:2612.02152
(`AdmissiblePrescribable.Final.theorem_9_8`). For `(r, d) = (4, 1), (4, 2)` and `(9, 1)`, with
`n = (r−1)d`, it does not hold. There, `[r]^{*(n+1)}` is `(n−1)`-connected and `n`-dimensional with
a free `ℤ/r`-action. So a continuous map that collapses no orbit is the same as a `ℤ/r`-map
`[r]^{*(n+1)} → S(W_r^{⊕d})`. Such a map exists if and only if the Euler class `e(W_r^{⊕d})`
vanishes in `Hⁿ(Bℤ/r)`. This class is `a·u` for `(4, 1)`, `2u³` for `(4, 2)` and `24u⁴ = 6u⁴ ≠ 0`
(in `ℤ/9`) for `(9, 1)`; here `u` generates `H²(Bℤ/r; ℤ)` and `a` generates `H¹` with twisted
coefficients. None vanishes, so in these cases every continuous map collapses an orbit. Özaydin's
construction, which the proof quotes, gives the map for `d ≥ 3`. `theorem_4_5_le` gives the statement
for every `n ≤ (r−1)d`. This correction is confirmed by the author.

`theorem_4_5_iff` treats all dimensions: for composite `r ≥ 4`, `d ≥ 1` and `n = (r−1)d` the map
exists if and only if `(r, d)` is none of `(4, 1)`, `(4, 2)`, `(9, 1)`. For these three pairs every
continuous map collapses an orbit, for all `n ≥ (r−1)d` (`exists_collapsesOrbit_four_one`,
`exists_collapsesOrbit_four_two`, `exists_collapsesOrbit_nine_one`); the proof uses degrees of
`ℤ/r`-maps between spheres in place of the Euler class.

**Remarks after Theorem 4.5.** The paper states that for `r` with two distinct prime divisors the
map of Theorem 4.5 exists for every `n` (Basu–Ghosh). `theorem_4_5_basuGhosh` proves this, and the
`𝔖_r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})` behind it, for `r` not a prime power and `d ≥ 3`, the range
of `theorem_4_5`; the library's `𝔖_r`-maps on deleted products need the target dimension
`d − 1 ≥ 2`. The cases `d ∈ {1, 2}` are not covered. This version is confirmed by the author.

## Dependencies

The cohomology-sphere form of Lemma 3.3 uses
[`TopComb.Volovikov.FinitisticSphere`](../../lib/TopComb/Volovikov/FinitisticSphere.lean).
The proof compares equivariant singular chains with the resolution from `EG` and uses
a finite family of character functions to detect the absence of global fixed points.

This package requires [`lib/`](../../lib/README.md) and
[`papers/2612.02152`](../2612.02152/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from 2612.02152 (namespace `AdmissiblePrescribable.Final`): `Final.theorem_9_2` (affine
  prescribability, from Pór), `Final.theorem_4_1` (the lower bound), `Final.theorem_8_1`,
  `Final.lemma_8_2`, `Final.corollary_8_3` (balanced case), `Final.theorem_8_4` (chessboard
  complexes), `Final.theorem_9_4`, `9_5`, `9_7`, `9_8` (orbit collapsing), and the conditional
  `AdmissiblePrescribable.theorem_9_2` for Theorem 2.7; `Final.theorem_9_1` (Pór),
  `Final.problem_9_3_two`, `Final.problem_9_3_optimal`, `Final.theorem_9_7_cycleJoin`,
  `Final.theorem_9_8_basuGhosh` and `Final.theorem_1_4_b`;
* from the library: `exists_dense_occurs_of_colorful`, `por_occurs`, `por_not_occurs`,
  `isClosed_occurs`, `exists_colorful`, `not_exists_srMap_of_isPrimePow`,
  `isTverbergTuple_stretchedPts_iff` (the stretched moment curve), `exists_sarkaria_config_two`
  (Sarkaria's configuration), `lam` (the barycentric subdivision), `exists_strongGenPos`,
  `exists_eq_zero_of_representation` (Volovikov), `exists_eq_zero_of_freeRepresentation` (Dold),
  `exists_sharp_radon_faces`;
* from the library: `Combinatorics/Chessboard/` for the rook model, extension of faces to
  facets, `isShellable_multiChessCx` and `isShellable_symmetricMultiChessCx`; the formal proof
  uses a recursive order based on the first column, the least unused row, and the occupied
  squares below that row. The symmetric shelling orders the capacity patterns by decreasing
  lexicographic order and transfers a rook between columns when the patterns differ;
* from the vendored PaperLib: the definition of shellability and its facet exchange criterion
  (`PaperLib.AlgebraicTopology.SimplicialComplex.Shellability`), with provenance in
  [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE);
* from the library, the modules specific to this paper: `TopComb/Prescribable/Exact.lean` (exact
  dimensions, monotonicity in `N`, padding, face inclusions, the point-set form) and
  `TopComb/Prescribable/Balanced.lean` (chessboard complexes of balanced tuples).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`Chessboard.lean`](../../lib/Audit/Chessboard.lean) and replays the modules of
`TopComb.Combinatorics.Chessboard`. The cohomology-sphere modules are checked by
[`VolovikovSphere.lean`](../../lib/Audit/VolovikovSphere.lean) and replayed individually.
[`verification.log`](verification.log) is the output of a run.
The packages it requires have their own
checks (`../../lib/scripts/verify.sh`, `../2612.02152/scripts/verify.sh`).

## Layout

```
AffineTverbergType/Defs.lean       TvAdmissible, APConj, AffAPConjEq, TopOccurs, TopBLN, tup123,
                                   Conjecture_2_3, Problem_2_6
AffineTverbergType/Section2.lean   Theorems 2.5, 2.7, 2.8, Corollary 2.9, Lemmas 2.10, 2.11,
                                   Theorem 2.12, Corollary 2.13
AffineTverbergType/Chessboard.lean Theorem 3.1
AffineTverbergType/SymmetricChessboard.lean
                                   Theorem 3.2 and the indexed-join model
AffineTverbergType/Volovikov.lean  Lemma 3.3 for cohomology spheres
AffineTverbergType/Section3.lean   Theorem 3.4
AffineTverbergType/Section4.lean   Theorems 4.1, 4.2, 4.4, 4.5
AffineTverbergType/LowDimensions.lean
                                   Theorem 4.5 for all d ≥ 1 except three pairs (r, d)
AffineTverbergType/LowDimensionsSharp.lean
                                   the three exceptional pairs
AffineTverbergType/Remarks.lean    Conjecture 2.3, Theorem 2.4, Problem 2.6, Lemmas 3.3, 4.3 and
                                   the remarks of Sections 2 and 4
Audit.lean                         statements and axiom checks
scripts/verify.sh                  verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
