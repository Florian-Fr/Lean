# Intersection patterns of finite sets and of convex sets

> F. Frick, *Intersection patterns of finite sets and of convex sets*, Proc. Amer. Math. Soc.
> 145 (2017), 2827–2842, [arXiv:1607.01003](https://arxiv.org/abs/1607.01003).

This package formalizes the constraint theorem and its graph, hypergraph, colored, and
equivariant consequences in Sections 3–4, together with Theorems 2.3 and 2.4, Kříž's
Theorem 4.3 with Dol'nikov's theorem, the remarks after Corollaries 4.6 and 4.7, Examples 4.8 and
4.9; Section 5 (Theorem 5.1, Lemma 5.2, Theorem 5.3, Corollary 5.4, and the
facts on cyclic and neighborly polytopes they use); and Section 6 (the statements on stable
Kneser hypergraphs, Theorem 6.2, Lemma 6.3, Lemma 6.4 on part of its range and Theorem 6.5).
Theorem 2.4 uses the total-vertex hypothesis described under "Differences from the paper".
Conjectures 4.12 and 6.1 and the open problem after Corollary 5.4 are represented by
propositions; the results outside this scope are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`IntersectionPatterns`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.3, generalized van Kampen–Flores | `theorem_2_3` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 2.4, colored Tverberg | `theorem_2_4` | [`Colored.lean`](IntersectionPatterns/Colored.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 3.2, Kneser's conjecture | `theorem_3_2`, `theorem_3_2_family`, `theorem_3_2_graph`, `theorem_3_2_chromatic` | [`Kneser.lean`](IntersectionPatterns/Kneser.lean) |
| End of Section 3, Dol'nikov's theorem | `dolnikov` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean) |
| Lemma 4.1 | `lemma_4_1` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 4.3 (Kříž, cited) | `theorem_4_3`, `theorem_4_3_colorable` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean), [`KrizWidth.lean`](../../lib/TopComb/Kneser/KrizWidth.lean) |
| Lemma 4.4 | `lemma_4_4` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 4.5 | `theorem_4_5` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Corollary 4.6 | `corollary_4_6` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Remark after Corollary 4.6 | `corollary_4_6_tverbergNumber` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean) |
| Corollary 4.7 | `corollary_4_7` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Remark after Corollary 4.7, Kříž's bound | `kriz_le_corollary_4_7`, `sum_card_le_of_faces`, `krizWidth_minNonfaces_le` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean), [`StrongGenPosFaces.lean`](../../lib/TopComb/LinAlg/StrongGenPosFaces.lean) |
| Example 4.8 | `example_4_8`, `example_4_8_corollary_4_7` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean) |
| Example 4.9, `K ≅ B^{t−2} × S¹` | `example_4_9_homeomorph`, `SolidTorus.nonempty_homeomorph_fib` | [`CyclicIntervalsTorus.lean`](IntersectionPatterns/CyclicIntervalsTorus.lean), [`SolidTorus.lean`](IntersectionPatterns/SolidTorus.lean) |
| Example 4.9, `K` embeds into `ℝ^{t−1}` | `example_4_9_embedding`, `exists_embedding_solidTorus` | [`CyclicIntervalsTorus.lean`](IntersectionPatterns/CyclicIntervalsTorus.lean) |
| Example 4.9, `χ(KG²(K,Δ_N)) = N − t + 1` | `example_4_9_of_odd`, `example_4_9_ge_of_odd`, `example_4_9`, `example_4_9_le`, `example_4_9_ge`, `cycIntervals_subset_cyclicPolytope` | [`CyclicIntervalsTorus.lean`](IntersectionPatterns/CyclicIntervalsTorus.lean), [`CyclicIntervals.lean`](IntersectionPatterns/CyclicIntervals.lean) |
| Example 4.9, Kříž's bound | `example_4_9_kriz` | [`CyclicIntervals.lean`](IntersectionPatterns/CyclicIntervals.lean) |
| Remark 4.10, greedy coloring | `remark_4_10`, `remark_4_10_labeled` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Example 4.11 | `example_4_11`, `counterexampleComplex_colorable`, `counterexampleComplex_chromatic`, `not_corollary_4_7`, `not_corollary_4_7_colorability` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Conjecture 4.12, prime powers | `conjecture_4_12_of_isPrimePow` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean) |
| Corollary 4.13 | `corollary_4_13` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Theorem 4.14 (Mabillard–Wagner, cited) | `theorem_4_14` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Corollary 4.15 | `corollary_4_15`, `corollary_4_15_not_colorable` | [`Equivariant.lean`](IntersectionPatterns/Equivariant.lean) |
| Theorem 5.1 (Schrijver, cited), chromatic number | `theorem_5_1`, `theorem_5_1_graph`, `theorem_5_1_of_theorem_5_3` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean) |
| Theorem 5.1 (Schrijver, cited), vertex-criticality | `theorem_5_1_critical`, `theorem_5_1_critical_graph`, `theorem_5_1_vertexCritical` | [`SchrijverCritical.lean`](IntersectionPatterns/SchrijverCritical.lean), [`SchrijverCritical.lean`](../../lib/TopComb/Kneser/SchrijverCritical.lean) |
| Section 5, cyclic polytopes | `gale_evenness_criterion`, `cyclicPolytope_neighborly`, `cyclicPolytope_face_iff`, `section_5_minNonfaces`, `section_5_stableKneser`, `cyclicPolytope_simplicial`, `cyclicPolytope_interior_nonempty` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean) |
| Lemma 5.2 (Shemer, cited) | `lemma_5_2`, `corollary_5_4_le_card`, `TopComb.Polytope.card_eq_of_mem_minNonfaces` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean), [`Neighborly.lean`](../../lib/TopComb/Polytope/Neighborly.lean) |
| Theorem 5.3 | `theorem_5_3`, `theorem_5_3_polytope`, `theorem_5_3_cone_minNonfaces`, `theorem_5_3_cone_embedding` | [`Spheres.lean`](IntersectionPatterns/Spheres.lean) |
| Section 5, boundaries of simplicial polytopes | `boundary_sphere`, `neighborly_simplicial` | [`Spheres.lean`](IntersectionPatterns/Spheres.lean) |
| Corollary 5.4 | `corollary_5_4`, `corollary_5_4_cyclic` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean) |
| Section 6, Conjecture 6.1 for `r = 2` | `conjecture_6_1_two` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean) |
| Section 6, product step (Alon–Drewnowski–Łuczak) | `conjecture_6_1_mul`, `TopComb.stableKneserBound_mul_stable` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean), [`StableConjecture.lean`](../../lib/TopComb/Kneser/StableConjecture.lean) |
| Section 6, powers of two; primes suffice | `conjecture_6_1_two_pow`, `conjecture_6_1_of_prime` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean) |
| Section 6, Meunier's theorem | `meunier_almostStable` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean) |
| Theorem 6.2 (Alishahi–Hajiabolhassan, cited) | `theorem_6_2` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean) |
| Section 6, stable sets are stable on average | `avgStable_of_isStable` | [`StableAverage.lean`](IntersectionPatterns/StableAverage.lean) |
| Lemma 6.3 | `lemma_6_3`, `TopComb.MomentCurve.exists_alternating` | [`Cyclic.lean`](IntersectionPatterns/Cyclic.lean), [`MomentCurve.lean`](../../lib/TopComb/Convex/MomentCurve.lean) |
| Lemma 6.4 | `lemma_6_4`, `lemma_6_4_stretched` | [`Cyclic.lean`](IntersectionPatterns/Cyclic.lean) |
| Theorem 6.5 | `theorem_6_5` | [`Cyclic.lean`](IntersectionPatterns/Cyclic.lean) |

**Not formalized:** the remarks after Corollary 5.4 on Padrol's neighborly polytopes and on equal
numbers of `d`-faces (cited background); Lemma 6.4 for
`r(k − 3)/(2(k − 1)) + 1 < t < (r − 1)⌊d/2⌋/(k − 1) + 1` (the formal proof covers the smaller
range described under "Differences from the paper"); the approach to Conjecture 6.1 at the end of
Section 6 (informal). Conjecture 4.12 is stated and proved only for prime powers `r`, and
Conjecture 6.1 for `r = 2`, products and powers of two (open conjectures); the open problem after
Corollary 5.4 is stated as `OpenProblem_5_4`, not solved (open). The cited background Theorems
2.1, 2.2, and 2.5 are used through library theorems and have no separate numbered declarations in
this package (cited).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Intersection hypergraph `[G,r]` | `TopComb.NoDisjointFamily`, `TopComb.FamilyColorable`, `TopComb.familyChromatic` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Kneser graph | `TopComb.kneserGraph` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Minimal nonfaces | `TopComb.Cx.minNonfaces` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Generalized Kneser hypergraph coloring | `TopComb.KGColorable` | [`Sarkaria.lean`](../../lib/TopComb/Kneser/Sarkaria.lean) |
| Complex defined by forbidden faces | `TopComb.Cx.avoid`, `TopComb.Cx.ofMissing` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Ambient intersection property | `TopComb.TverbergCx`, `TopComb.CxUnavoidable` | [`Ambient.lean`](../../lib/TopComb/Tverberg/Constraints/Ambient.lean) |
| Join `C_1 * ⋯ * C_m` | `TopComb.Cx.rainbow` | [`RainbowComplex.lean`](../../lib/TopComb/Tverberg/Constraints/RainbowComplex.lean) |
| Tverberg number `N(r,d)` | `TopComb.tverbergNumber` | [`Number.lean`](../../lib/TopComb/Tverberg/Number.lean) |
| Kříž's `r`-width `ω(G,r)` | `TopComb.krizWidth` | [`KrizWidth.lean`](../../lib/TopComb/Kneser/KrizWidth.lean) |
| Strong general position | `TopComb.StrongGenPos` | [`Inputs.lean`](../../lib/TopComb/Prescribable/Inputs.lean) |
| Example 4.11 skeleton | `counterexampleComplex` | [`Obstructions.lean`](IntersectionPatterns/Obstructions.lean) |
| Complex of cyclic intervals (Example 4.9) | `cycIntervals`, `cycInterval` | [`CyclicIntervals.lean`](IntersectionPatterns/CyclicIntervals.lean) |
| Weights on windows of consecutive integers (Example 4.9) | `Screw.WinSupp`, `Screw.clsSum`, `Screw.mean` | [`ScrewWindows.lean`](IntersectionPatterns/ScrewWindows.lean) |
| Fibre simplex and the map `K → B × ℝ/(N+1)ℤ` (Example 4.9) | `SolidTorus.vtxPt`, `SolidTorus.B`, `SolidTorus.fibHomeo`, `SolidTorus.psi` | [`FiberSimplex.lean`](IntersectionPatterns/FiberSimplex.lean), [`SolidTorus.lean`](IntersectionPatterns/SolidTorus.lean) |
| Conjecture 4.12 | `Conjecture_4_12` | [`Core.lean`](IntersectionPatterns/Core.lean) |
| Stable set (Schrijver) | `TopComb.IsStable 2` | [`Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |
| Polytope `P = conv p` and its boundary complex `∂P` | `TopComb.Polytope.hull`, `TopComb.Polytope.boundaryCx` | [`BoundaryCx.lean`](../../lib/TopComb/Polytope/BoundaryCx.lean) |
| Simplicial polytope | `TopComb.Polytope.IsSimplicialConfig` | [`BoundaryCx.lean`](../../lib/TopComb/Polytope/BoundaryCx.lean) |
| Neighborly polytope | `TopComb.Polytope.IsNeighborly`, `TopComb.Polytope.IsExactFace` | [`BoundaryCx.lean`](../../lib/TopComb/Polytope/BoundaryCx.lean) |
| Moment curve `(s, s², …, s^d)` | `TopComb.MomentCurve.point`, `TopComb.Polytope.momentPt` | [`MomentCurve.lean`](../../lib/TopComb/Convex/MomentCurve.lean), [`Cyclic.lean`](../../lib/TopComb/Polytope/Cyclic.lean) |
| Cyclic polytope `C_D(N + 1)` | `cyclicPolytope`, `TopComb.Polytope.cyclicPts` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean), [`Cyclic.lean`](../../lib/TopComb/Polytope/Cyclic.lean) |
| Cone over a complex | `TopComb.Cx.cone` | [`SphereKneser.lean`](../../lib/TopComb/Kneser/SphereKneser.lean) |
| Open problem after Corollary 5.4 | `OpenProblem_5_4` | [`CyclicPolytopes.lean`](IntersectionPatterns/CyclicPolytopes.lean) |
| Conjecture 6.1 | `Conjecture_6_1`, `TopComb.StableKneserConjecture` | [`StableKneser.lean`](IntersectionPatterns/StableKneser.lean), [`StableConjecture.lean`](../../lib/TopComb/Kneser/StableConjecture.lean) |
| `s`-stable, almost stable and `k`-element sets | `TopComb.IsStable`, `TopComb.IsAlmostStable`, `TopComb.kSets` | [`Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |
| Largest gap, `t`-stable on average, vertices of `KG^r(k, n; t)` | `maxGap`, `AvgStable`, `avgStableSets` | [`CyclicGaps.lean`](IntersectionPatterns/CyclicGaps.lean) |
| Deleted product | `TverbergCounterexamples.deletedProduct` | [`Defs.lean`](../1502.00947/TverbergCounterexamples/Defs.lean) |

**Complexes and maps.** `Cx N` records nonempty faces as finite subsets of `Fin (N + 1)`.
A map on its realization is an ambient function with `ContinuousOn f K.space`. Euclidean
coordinates are functions `Fin d → ℝ`. Pairwise disjoint supports express points in pairwise
disjoint faces. In Lemma 3.1, the condition `card (supp x) < n` describes the `(n - 2)`-skeleton,
including the empty `(-1)`-skeleton when `n = 1`.

**Solid tori and embeddings.** `B^{t−2} × S¹` is the product of the closed unit ball of
`ℝ^{t−2}` (`EuclideanSpace ℝ (Fin (t - 2))`) and Mathlib's unit circle `Circle`; `K ≅ B^{t−2} × S¹`
is a homeomorphism from `K.space`. An embedding of `K` into `ℝ^{t−1}` is a map that is continuous
and injective on `K.space`; since `K.space` is compact, it is a topological embedding. This
convention is confirmed by the author.

**Hypergraphs and chromatic numbers.** A hypergraph is represented by its vertex family of
finite sets; a hyperedge is an `r`-tuple of pairwise disjoint members. Colorings take values in
`ℕ` below `k`, and `familyChromatic` is the least admissible `k`. It is zero for the empty
family. Every finite family of nonempty sets has a coloring for `r ≥ 2`, and the least coloring
is attained. Thus `KGColorable r k K L` is equivalent to the paper's `χ(KG^r(K,L)) ≤ k`.
Graph chromatic numbers use Mathlib's `ℕ∞`-valued `SimpleGraph.chromaticNumber`.

**Kříž's width.** `TopComb.krizWidth r G` is `N + 1` minus the largest size of a union of `r`
sets, not necessarily disjoint, none of which contains a member of `G`; this is Kříž's
`ω(G, r)`. It equals the colorability defect `TopComb.colorabilityDefect r G`
(`TopComb.krizWidth_eq_colorabilityDefect`).

**Dimension and equivariance.** A dimension bound `dim K ≤ m` is encoded by requiring every
face to have at most `m + 1` vertices. The metastable inequality is `(r + 1) * m + 3 ≤ r * d`,
with `m : ℕ`. A lower bound `dim K ≥ q` is expressed by a face with at least `q + 1`
vertices. `IsSrMap tupAct tupAct (deletedProduct K) (SW r d) g` requires continuity on
the deleted product, the sphere-valued condition, and equivariance under coordinate permutations.

**Polytopes and spheres.** A polytope on `N + 1` vertices is given by points
`p : Fin (N + 1) → ℝ^d` (`EuclideanSpace ℝ (Fin d)`); it is a `d`-polytope if its convex hull has
interior points. Its boundary complex `boundaryCx p : Cx N` has as faces the nonempty vertex sets
whose points all lie on a supporting hyperplane `{ℓ = max ℓ}` with `ℓ ≠ 0`. It is simplicial if
the points of every face are affinely independent. It is `m`-neighborly if every set of at most
`m` vertices is exactly the set of points on some supporting hyperplane. A triangulation of
`S^{d−1}` on `N + 1` vertices is a complex `K : Cx N` with `K.space` homeomorphic to the unit
sphere of `ℝ^d`. The cyclic polytope `cyclicPolytope N D` has the vertices
`γ(0), γ(1), …, γ(N)` of the moment curve `γ(s) = (s, s², …, s^D)`; the library results hold for
any strictly increasing parameters.

**`t`-stable on average.** The largest gap `g_k` is the largest number of cyclically
consecutive elements of `{1, …, n}` outside `σ` (`maxGap`). Since the gaps add up to `n - k`,
the printed condition `t ≤ (g₁ + ⋯ + g_{k-1})/(k - 1) + 1` is stated as
`(k - 1)(t - 1) ≤ n - k - g_k` (equivalent for `k ≥ 2`); `t` is rational. The hypergraph
`KG^r(k, n; t)` is represented by its vertex family `avgStableSets n k t`, and the complex `K` of
Lemma 6.4 is `Cx.ofMissing (avgStableSets (N + 1) k t)` on `n = N + 1` vertices.

## Differences from the paper

**Theorem 2.4.** The printed statement assumes `|C_i| ≤ 2r - 1` and
`(r - 1)(d + k + 1) + 1 < r(k + 2)` for `k + 1` classes, without a lower bound on their total
size. `theorem_2_4` also assumes `|C_0 ∪ ⋯ ∪ C_k| ≥ (r - 1)(d + m + 1) + 1`, where `m = k + 1`
is the number of classes. This is the vertex bound used in the deduction after Corollary 4.6.
For `r = 2`, `d = k = 0`, and `|C_0| = 1`, the printed hypotheses hold, but the domain has no
two nonempty disjoint faces. This correction is confirmed by the author.

**Lemma 3.1 and Theorem 3.2.** `lemma_3_1` and the graph statements `theorem_3_2_graph` and
`theorem_3_2_chromatic` assume `n ≥ 1`, as the paper implicitly does. This convention is
confirmed by the author.

**End of Section 3, Dol'nikov's theorem.** The paper names Dol'nikov's theorem without stating
it. `dolnikov` states it in its usual form, `χ(KG(G)) ≥ ω(G, 2)` for the Kneser graph of a
system `G` of nonempty sets, with Mathlib's `ℕ∞`-valued chromatic number.

**Theorem 4.3.** The inequality `χ ≥ ω / (r - 1)` is stated as `ω ≤ (r - 1) χ`
(`theorem_4_3`).

**Remark after Corollary 4.7.** The paper chooses the dimension `d` from `dim K`.
`kriz_le_corollary_4_7` chooses it from `s`, the largest number of vertices of `r` pairwise
disjoint faces of `K`, as the least `d₀` with `(r - 1) d₀ > s - r`; since `s = N + 1 - ω(K, r)`,
this is `d₀ = ⌊(N - ω(K, r)) / (r - 1)⌋`. The codimension count then applies to every `K`; with
`dim K` it needs `r` pairwise disjoint faces of dimension `dim K` (for `r = 2`, `N = 5` and `K`
consisting of the six vertices and one edge, `ω(K, 2) = 3`, while `N + 1 - r dim K - r = 2`). The
statement assumes that `K` has a vertex (otherwise `ω(K, r) = N + 1`) and
`(r - 1)(d₀ + 1) ≤ N`, the hypothesis of Corollary 4.7. It asserts that points in strong general
position in `ℝ^{d₀}` give an affine map without `r`-fold coincidences on disjoint faces, that
Corollary 4.7 gives `χ ≥ ⌊N / (r - 1)⌋ - d₀`, and that for `r - 1 ∣ N` this bound is at least
Kříž's: `ω(K, r) ≤ (r - 1)(N / (r - 1) - d₀)`. This reading is confirmed by the author.

**Example 4.8.** Kříž's bound `χ ≥ 3/2` is recorded as `2 ≤ χ`. `example_4_8_corollary_4_7`
also exhibits the map to `ℝ^1` for which Corollary 4.7 gives `χ ≥ 1`.

**Example 4.9.** The faces of `cycIntervals N t` are all nonempty subsets of the cyclic intervals
of `t` vertices. The homeomorphism `K ≅ B^{t−2} × S¹` (`example_4_9_homeomorph`) and the chromatic
number (`example_4_9_of_odd`) are stated for odd `N ≥ 2t + 1`, as printed, and `t ≥ 2`, which the
paper leaves implicit (`B^{t−2}` needs `t ≥ 2`). The embedding into `ℝ^{t−1}`
(`example_4_9_embedding`) is stated for `t ≥ 3`: for `t = 2`, `K` is a cycle, which does not embed
into `ℝ¹`. These readings are confirmed by the author. For even `t = 2m ≤ N`, `example_4_9` also gives the chromatic number without a parity
condition on `N`, from `K ⊆ ∂C_t(N + 1)` and Theorem 5.3. Kříž's bound `N − 2t + 1` is stated as
`ω(K, 2) = N + 1 − 2t` for `2t ≤ N + 1` (`example_4_9_kriz`).

**Theorem 4.14.** The printed conclusion reads `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`; the formalization
uses the intended `= ∅`, expressed in `theorem_4_14` by `¬ ImagesMeet f σ`. This reading is
confirmed by the author.

**Theorem 4.14 and Corollary 4.15.** The dimension bounds in `theorem_4_14` and
`corollary_4_15` use a natural-number bound `m`; the negative-dimensional boundary cases
consisting only of the void complex are outside this encoding. This convention is confirmed
by the author.

**Theorem 5.1.** The vertices of `KG'(n, 2n + k)` are the `n`-subsets of `Fin (2n + k)` without
two cyclically consecutive elements (`TopComb.IsStable 2`); the induced subgraph on a set `G` of
vertices is `kneserGraph G`. Both halves are stated in family form (`theorem_5_1`,
`theorem_5_1_critical`) and for the stable Kneser graph (`theorem_5_1_graph`,
`theorem_5_1_critical_graph`), for `n ≥ 1` and every `k ≥ 0`; the paper has `k ≥ 1`. The paper's
derivation `theorem_5_1_of_theorem_5_3` assumes `n ≥ 2`: for `n = 1` the polytope `C_{2n−2}` has
dimension `0`. The assumption `n ≥ 1` is a convention, as the paper implicitly does. This
convention is confirmed by the author.

**Section 5, faces of cyclic polytopes.** "σ is a `d`-face if and only if it contains one pair
`i, i + 1 ∈ σ` or `n, 1 ∈ σ`" is read as "at least one such pair" (`cyclicPolytope_face_iff`),
for `(d + 1)`-sets and `n ≥ 2d + 2` vertices. This reading is confirmed by the author. Gale's
evenness criterion is stated for `D`-sets of `C_D(N + 1)` with `1 ≤ D ≤ N`, for every `D`.

**Lemma 5.2.** Missing faces are the minimal nonfaces of the boundary complex, which does not
contain the polytope itself. For the simplex (`N + 1 = 2d + 1`) the whole vertex set is then a
minimal nonface with `2d + 1` vertices, while among the faces of the polytope, as in Shemer's
convention, the simplex has no missing face; so `lemma_5_2` assumes `N + 1 ≥ 2d + 2`, the case
used in Corollary 5.4. A neighborly `2d`-polytope is read as in Corollary 5.4. This reading is
confirmed by the author.

**Theorem 5.3.** A triangulation of `S^{d−1}` on `N + 1` vertices is read as a complex
`K : Cx N` whose realization is homeomorphic to the unit sphere of `ℝ^d`. This reading is
confirmed by the author. `theorem_5_3` assumes neither that every vertex of `Δ_N` is a vertex of
`K` nor `d ≥ 1`: the lower bound holds for the cone over any such `K`, and every such `K` has a
face with `d` vertices (invariance of domain), which is what the greedy upper bound of Remark 4.10
uses.

**Corollary 5.4.** A neighborly `2d`-polytope on `N + 1` vertices distinct from the simplex is
read as `d`-neighborly points `p : Fin (N + 1) → ℝ^{2d}` whose hull has interior points, with
`N + 1 ≥ 2d + 2`. The subgraph clause is stated as the inclusion of the family of missing faces in
the family of `(d + 1)`-subsets, and `χ(KG(d + 1, N + 1))` is the chromatic number of that family.
This reading is confirmed by the author.

**Open problem after Corollary 5.4.** `OpenProblem_5_4` reads vertex-criticality as: for every
neighborly `2d`-polytope on `N + 1 ≥ 2d + 2` vertices and every missing face `σ`, the missing
faces other than `σ` have a proper coloring with `N − 2d` colors, one less than the chromatic
number given by `corollary_5_4`. This reading is confirmed by the author.

**Conjecture 6.1 and Meunier's theorem.** `Conjecture_6_1 r` is the library proposition
`TopComb.StableKneserConjecture r` for `r ≥ 2`, quantified over all `k ≥ 1` and `n ≥ r k`; it is
the same statement as Conjecture 3.9 of arXiv:1710.09434. The product step of Alon, Drewnowski
and Łuczak reads "if Conjecture 6.1 holds for `p` and for `q` (for all `k` and `n`), it holds
for `p q`". Meunier's theorem is stated as the equality of the chromatic numbers of the almost
stable `k`-sets and of all `k`-sets for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, as Conjecture 6.1
assumes. This convention is confirmed by the author.

**Theorem 6.2.** `theorem_6_2` assumes `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, as Conjecture 6.1 does.
This convention is confirmed by the author. Its hypothesis "`r` even or `n ≢ k (mod r - 1)`" is
kept in `theorem_6_2` but not used: the library proves the equality for every `r ≥ 2`
(Theorem 3.6 of arXiv:1710.09434).

**Section 6, stable sets are stable on average.** The remark "any `t`-stable set is `t`-stable on
average" is proved for the library's `s`-stable sets (`TopComb.IsStable`, natural `s`: distinct
elements at cyclic distance at least `s`) and nonempty `σ` (`avgStable_of_isStable`); for
`σ = ∅` and `s = 0` the inequality of `AvgStable` does not hold. This convention is confirmed by the
author.

**Lemma 6.3.** The points on the moment curve are given by their parameters: two finite sets
`A, B ⊆ ℝ` (pairwise distinct points) and the points `(s, s², …, s^d)`. `lemma_6_3` assumes `A`
and `B` disjoint, as the paper implicitly does. This convention is confirmed by the author. The
two sizes `⌊d/2 + 1⌋ = d/2 + 1` and `⌈d/2 + 1⌉ = (d + 1)/2 + 1` are stated as an unordered pair:
which subset gets the larger size depends on the points (in `ℝ³`, one point of `A` in the hull
of three points of `B` needs `|A'| = 2`, `|B'| = 3`, and the roles can be swapped). This reading is
confirmed by the author. "The vertices alternate along the moment curve" is stated as: between
any two points of `A'` lies a point of `B'`, and between any two points of `B'` a point of `A'`.

**Lemma 6.4.** `lemma_6_4` is proved for `r ≥ 2`, `k ≥ 2`, `(r - 1)d > r(k - 2)` and
`t ≤ r(k - 3)/(2(k - 1)) + 1`. Under `(r - 1)d > r(k - 2)` this bound is below the printed bound
`(r - 1)⌊d/2⌋/(k - 1) + 1`, since `r(k - 3)/2 < (r - 1)(d - 1)/2`; the range contains the `t` of
Theorem 6.5. The printed range is not formalized. This restriction is confirmed by the author. The
affine map sends the vertices to the stretched moment curve (`lemma_6_4_stretched`), not to
points of the moment curve in strong general position; the affine map is given by the images of
the vertices.

**Theorem 6.5.** `theorem_6_5` assumes `r k ≤ n + 1`, as Conjecture 6.1 assumes `n ≥ r k`. This
convention is confirmed by the author. The ceiling `⌈a/(r - 1)⌉` is written `(a + r - 2)/(r - 1)`.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Finite-set Kneser theorem including `n = 0` | `theorem_3_2` | [`Kneser.lean`](IntersectionPatterns/Kneser.lean) |
| Prime-power Kneser-hypergraph lower bounds from general position | `kneserHypergraph_lower_bound`, `kneserHypergraph_chromatic_lower_bound`, `TopComb.not_familyColorable_kneserHypergraph`, `TopComb.le_familyChromatic_kneserHypergraph` | [`Kneser.lean`](IntersectionPatterns/Kneser.lean), [`Hypergraph.lean`](../../lib/TopComb/Kneser/Hypergraph.lean) |
| Covers by families with no `r` pairwise disjoint members | `TopComb.sarkaria` | [`Sarkaria.lean`](../../lib/TopComb/Kneser/Sarkaria.lean) |
| The chromatic number in Example 4.8 is `2` | `example_4_8_chromatic` | [`Kriz.lean`](IntersectionPatterns/Kriz.lean) |
| A colorful tuple has a class with a `k`-set stable on average | `exists_avgStable_of_isColorfulTuple` | [`CyclicGaps.lean`](IntersectionPatterns/CyclicGaps.lean) |
| Removal lemma for sets meeting every cyclic run | `exists_subset_hits`, `exists_erase_hits` | [`CyclicGaps.lean`](IntersectionPatterns/CyclicGaps.lean) |
| Affine dependences on the moment curve alternate in sign | `TopComb.MomentCurve.mul_neg_of_consecutive`, `TopComb.MomentCurve.card_le_of_sum_eq_zero` | [`MomentCurve.lean`](../../lib/TopComb/Convex/MomentCurve.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/1502.00947`](../1502.00947/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Kneser` and `TopComb.Tverberg.Constraints.Ambient` for the color constraints;
* `TopComb.Tverberg.Number` for `tverbergNumber_le_iff`;
* `TopComb.PLApprox.Unconditional` for `exists_isGP_isStrongGP_approx` and general position;
* `TopComb.Kneser.Hypergraph` for the prime-power Kneser-hypergraph bounds;
* `TopComb.ColoredTverberg.Main` for `optimal_colored_tverberg`;
* `TopComb.Kneser.KrizWidth`, `TopComb.Kneser.SchrijverCritical` and
  `TopComb.Kneser.StableConjecture` for Kříž's theorem, Schrijver's vertex-criticality and the
  product step of Alon, Drewnowski and Łuczak;
* `TopComb.Convex.MomentCurve` for Lemma 6.3, and `TopComb.Kneser.Stretched`,
  `TopComb.Por.StretchedTuples` and `TopComb.Kneser.AFL` for the stretched moment curve, colorful
  tuples and the Alon–Frankl–Lovász coloring in Lemma 6.4 and Theorem 6.5;
* `TopComb.Polytope.BoundaryCx`, `TopComb.Polytope.Cyclic` and `TopComb.Polytope.Neighborly` for
  boundary complexes of polytopes, cyclic polytopes and Shemer's theorem, and
  `TopComb.Kneser.SphereKneser` for Theorem 5.3 and for injective maps in Example 4.9;
* `AdmissiblePrescribable.MWPos.LMLFinal` for `AdmissiblePrescribable.Final.mwInput`, through
  [`papers/2612.02152`](../2612.02152/README.md);
* `TverbergCounterexamples.Counterexample` for `amsw_almost_embedding` and
  `TverbergCounterexamples.Defs` for the deleted-product translations.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(Sections 2–4) and [`AuditPart2.lean`](AuditPart2.lean) (Example 4.9 and Sections 5–6), which
give the statement of every result and a `#print axioms` guard for each, and replays the modules
of this package through Lean's kernel with `leanchecker`. Each audit file imports only the modules
it checks. [`verification.log`](verification.log) is the output of a run.
The library statements used here are checked in [`Kneser.lean`](../../lib/Audit/Kneser.lean),
[`Polytope.lean`](../../lib/Audit/Polytope.lean) and [`Convex.lean`](../../lib/Audit/Convex.lean);
`scripts/verify.sh` also runs these audits and replays the library modules of Sections 4–6.

## Layout

```
IntersectionPatterns.lean                    root module; imports the files below
IntersectionPatterns/Core.lean               constraints and prime-power/colored consequences
IntersectionPatterns/Colored.lean            colored Tverberg with the total-vertex hypothesis
IntersectionPatterns/Kneser.lean             Kneser graphs and hypergraph lower bounds
IntersectionPatterns/Kriz.lean               Theorem 4.3, Dol'nikov, remarks, Example 4.8
IntersectionPatterns/Obstructions.lean       deleted-product criterion and counterexamples
IntersectionPatterns/Equivariant.lean        Corollary 4.15 for all multiplicities
IntersectionPatterns/CyclicIntervals.lean    Example 4.9 for even t, Kříž's bound
IntersectionPatterns/ScrewWindows.lean       weights on windows of consecutive integers
IntersectionPatterns/FiberSimplex.lean       the fibre simplex and its rotations
IntersectionPatterns/SolidTorus.lean         the homeomorphism from K onto B × ℝ/(N+1)ℤ
IntersectionPatterns/CyclicIntervalsTorus.lean  Example 4.9: K ≅ B^{t−2} × S¹, embedding, χ
IntersectionPatterns/SchrijverCritical.lean  vertex-criticality in Theorem 5.1
IntersectionPatterns/Spheres.lean            Theorem 5.3, boundaries of simplicial polytopes
IntersectionPatterns/CyclicPolytopes.lean    cyclic and neighborly polytopes, 5.1, 5.2, 5.4
IntersectionPatterns/StableKneser.lean       Conjecture 6.1, Meunier, Theorem 6.2
IntersectionPatterns/StableAverage.lean      stable sets are stable on average (Section 6)
IntersectionPatterns/CyclicGaps.lean         cyclic gaps, sets stable on average
IntersectionPatterns/Cyclic.lean             Lemmas 6.3, 6.4 and Theorem 6.5
Audit.lean                                   statements and axiom checks, Sections 2–4
AuditPart2.lean                              statements and axiom checks, Example 4.9, Sections 5–6
scripts/verify.sh                            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
