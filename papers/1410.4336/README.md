# Nerve complexes of circular arcs

> M. Adamaszek, H. Adams, F. Frick, C. Peterson, C. Previte-Johnson, *Nerve complexes of
> circular arcs*, Discrete Comput. Geom. 56 (2016), 251–273,
> [arXiv:1410.4336](https://arxiv.org/abs/1410.4336).

This package formalizes the circular nerve and clique classifications in Sections 3 and 8, the
boundary manifolds of `N(n,k)` (Remark 3.7), Corollary 4.2 on circular complete graphs, Gale's
evenness condition (Theorem 5.2) and the trigonometric cyclic polytope (Proposition 5.4), the
theorem of Gilbert and Smyth on positive homogeneous trigonometric polynomials (Theorem 5.6) with
Corollary 5.7 and Theorem 5.12, the embedded boundary of the cyclic polytope in the odd-sphere
regime (Lemma 5.8 and Theorem 5.9), the dual generator of Remark 5.10, Conjecture 5.11 as a
proposition, the minimal generators of the even-dimensional homology (Proposition 6.1) with Remark
6.2, the automorphism group of the circular nerves and its action on homology (Lemma 7.1,
Propositions 7.2 and 7.3), and the classification of arbitrary finite circular-arc families in
Section 9. It includes the finite nerve theorem, the metric identifications and examples, the
endpoint domination criteria, and the existence statement of Theorem 9.7.
The other results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`NerveArcs`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.2 (Björner, cited) | `theorem_2_2` | [`Models.lean`](NerveArcs/Models.lean) |
| After Definition 3.2 | `nerveModel_zero`, `nerveModel_simplex`, `nerveModel_boundary`, `nerveModel_circle` | [`Models.lean`](NerveArcs/Models.lean) |
| Equation (2) | `equation_2_cech`, `equation_2_arcs` | [`MetricModels.lean`](NerveArcs/MetricModels.lean) |
| Example 3.3, homotopy type | `example_3_3` | [`Models.lean`](NerveArcs/Models.lean) |
| Example 3.3, intersection and maximal faces | `example_3_3_intersection`, `example_3_3_maximal_faces` | [`Examples.lean`](NerveArcs/Examples.lean) |
| Lemma 3.4 | `lemma_3_4`, `lemma_3_4_stable` | [`Models.lean`](NerveArcs/Models.lean) |
| Proposition 3.5 | `proposition_3_5`, `proposition_3_5_stable` | [`Models.lean`](NerveArcs/Models.lean) |
| Theorem 3.6 | `theorem_3_6_odd`, `theorem_3_6_even`, `theorem_3_6_regimes` | [`Models.lean`](NerveArcs/Models.lean) |
| Remark 3.7 | `remark_3_7` | [`BoundaryManifold.lean`](NerveArcs/BoundaryManifold.lean) |
| Remark 3.7, the faces of the boundary of `N(n,k)` | `mem_pureBoundary_nervePre_iff`, `isPure_nervePre` | [`BoundaryFaces.lean`](NerveArcs/BoundaryFaces.lean) |
| Section 4, chromatic number | `chromaticNumber_circularComplete`, `chromaticNumber_circularComplete_eq_ceil` | [`CircularGraph.lean`](NerveArcs/CircularGraph.lean) |
| Section 4, neighborhood complex | `neighborhoodPre_circularComplete` | [`CircularGraph.lean`](NerveArcs/CircularGraph.lean) |
| Corollary 4.2 | `corollary_4_2`, `corollary_4_2_ite` | [`Connectivity.lean`](NerveArcs/Connectivity.lean) |
| Equation (3) | `equation_3_rips`, `equation_3_arcs` | [`MetricModels.lean`](NerveArcs/MetricModels.lean) |
| After Equation (3), simplex regime | `cliqueModel_simplex` | [`MetricModels.lean`](NerveArcs/MetricModels.lean) |
| Theorem 5.2 (Gale, cited) | `theorem_5_2` | [`CyclicPolytopes.lean`](NerveArcs/CyclicPolytopes.lean) |
| After Theorem 5.2, even dimension | `theorem_5_2_even` | [`CyclicPolytopes.lean`](NerveArcs/CyclicPolytopes.lean) |
| Proposition 5.4 (Gale, cited) | `proposition_5_4`, `trigCyclic_facet_iff` | [`CyclicPolytopes.lean`](NerveArcs/CyclicPolytopes.lean) |
| Theorem 5.6 (Gilbert–Smyth, cited) | `theorem_5_6` | [`TrigPolynomials.lean`](NerveArcs/TrigPolynomials.lean) |
| Corollary 5.7 | `corollary_5_7` | [`TrigPolynomials.lean`](NerveArcs/TrigPolynomials.lean) |
| Lemma 5.8 | `lemma_5_8` | [`CyclicBoundary.lean`](NerveArcs/CyclicBoundary.lean) |
| Theorem 5.9 | `theorem_5_9` | [`PolytopeEquivalence.lean`](NerveArcs/PolytopeEquivalence.lean) |
| Theorem 5.9, the map `f` avoids the origin | `polytopeMap_ne_zero` | [`PolytopeEquivalence.lean`](NerveArcs/PolytopeEquivalence.lean) |
| Remark 5.10, `β̃` is a cocycle | `isCocycle_oddBeta` | [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Remark 5.10, the only common facet of the support of `β̃` and `∂C_{2l+2}(n)` | `remark_5_10_facet` | [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Remark 5.10, `⟨[β̃], [∂C_{2l+2}(n)]⟩ = ±1` and the generators | `pair_oddBeta_fundCycle`, `remark_5_10` | [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Conjecture 5.11 (open), as a proposition | `Conjecture_5_11` | [`CyclicBoundary.lean`](NerveArcs/CyclicBoundary.lean) |
| Theorem 5.12 | `theorem_5_12` | [`TrigPolynomials.lean`](NerveArcs/TrigPolynomials.lean) |
| Section 6, `Δ` is a minimal non-face | `erase_deltaSet_mem`, `deltaSet_notMem` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Section 6, `β̃` is a cocycle | `isCocycle_betaCochain` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Proof of Proposition 6.1, `⟨β̃, gⁱ ∂Δ⟩` | `betaPair_eq`, `betaPair_zero`, `betaPair_neg_one`, `alphaCycle_add` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Proposition 6.1 | `proposition_6_1` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Remark 6.2, first claim | `remark_6_2`, `isEvenBlockSet_rot_delta` | [`EvenBoundary.lean`](NerveArcs/EvenBoundary.lean) |
| Remark 6.2, the cycles `gⁱ ∂Δ` bound in `∂C_{2l+2}(n)`, `ι_* = 0`, the first arrow is surjective | `remark_6_2_mayerVietoris` | [`EvenIntersection.lean`](NerveArcs/EvenIntersection.lean) |
| Remark 6.2, `N(n,k) ∩ ∂C_{2l+2}(n) ↪ N(n,k)` is a homotopy equivalence, `N(n,k) ∩ ∂C_{2l+2}(n) ≃ ⋁^{n-k-1} S^{2l}` | `remark_6_2_homotopy` | [`EvenIntersection.lean`](NerveArcs/EvenIntersection.lean) |
| Lemma 7.1 | `lemma_7_1`, `lemma_7_1_eq` | [`Automorphisms.lean`](NerveArcs/Automorphisms.lean) |
| Proof of Proposition 7.2, `εΔ = (-1)^{l+1} g⁻¹Δ` | `chainMap_neg_delta` | [`HomologyAction.lean`](NerveArcs/HomologyAction.lean) |
| Proposition 7.2 | `proposition_7_2` | [`HomologyAction.lean`](NerveArcs/HomologyAction.lean) |
| Proposition 7.3 | `proposition_7_3` | [`HomologyAction.lean`](NerveArcs/HomologyAction.lean) |
| Theorem 8.2 (Adamaszek, cited) | `theorem_8_2_odd`, `theorem_8_2_even` | [`Models.lean`](NerveArcs/Models.lean) |
| Example 8.3, homotopy type | `example_8_3` | [`Models.lean`](NerveArcs/Models.lean) |
| Example 8.3, maximal faces | `example_8_3_tetrahedra`, `example_8_3_triangles`, `example_8_3_maximal_faces` | [`Examples.lean`](NerveArcs/Examples.lean) |
| Theorem 8.5 | `theorem_8_5` | [`Models.lean`](NerveArcs/Models.lean) |
| Remark 8.6 | `remark_8_6` | [`MetricModels.lean`](NerveArcs/MetricModels.lean) |
| Lemma 9.1 | `lemma_9_1` | [`ClosedArcs.lean`](NerveArcs/ClosedArcs.lean) |
| Proposition 9.2, distinct endpoint representation | `exists_closed_distinct_model` | [`ClosedModel.lean`](NerveArcs/ClosedModel.lean) |
| Proposition 9.2 | `proposition_9_2`, `proposition_9_2_card` | [`Main.lean`](NerveArcs/Main.lean) |
| Lemma 9.3 | `lemma_9_3` | [`Reduction.lean`](NerveArcs/Reduction.lean) |
| Theorem 9.4 | `theorem_9_4`, `theorem_9_4_types` | [`Main.lean`](NerveArcs/Main.lean) |
| Corollary 9.6 | `corollary_9_6` | [`Main.lean`](NerveArcs/Main.lean) |
| Theorem 9.7, subfamily existence | `theorem_9_7` | [`Main.lean`](NerveArcs/Main.lean) |

**Not formalized:**

* Theorem 4.1 (Lovász, cited) is not needed: Corollary 4.2 is proved by a direct calculation.
* Conjecture 5.11 is open; it is stated as the proposition `Conjecture_5_11`, with no proof
  asserted.
* Remark 8.4 and the gluing description in Example 8.3 are informal and not used by the
  classifications.
* Remark 9.5 attributes the reductions to Golumbic and Hammer. The running times in Theorem 9.7,
  Remark 9.8 and Corollary 9.9 are not precise mathematical statements: the paper fixes no model
  of computation, so they are not formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 2.1, nerve | `AbstractSimplicialComplex.nerve` | [`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| Definition 2.3, clique complex of a nerve | `cliqueOfNerve` | [`Models.lean`](NerveArcs/Models.lean) |
| Section 2, domination and minimality | `Dominated`, `IsMinimal` | [`DiscreteArcs.lean`](NerveArcs/DiscreteArcs.lean) |
| Definition 3.1, cyclic interval | `discreteInterval` | [`Models.lean`](NerveArcs/Models.lean) |
| Definition 3.2, circular nerve | `nerveModel` | [`Models.lean`](NerveArcs/Models.lean) |
| Remark 3.7, boundary of a pure complex | `pureBoundary` | [`BoundaryFaces.lean`](NerveArcs/BoundaryFaces.lean) |
| Remark 3.7, twisted sphere product `S^m ×~ S¹` | `TwistedSphereProduct`, `twistedCover` | [`BoundaryManifold.lean`](NerveArcs/BoundaryManifold.lean) |
| Definition 8.1, circular clique complex | `cliqueModel` | [`Models.lean`](NerveArcs/Models.lean) |
| Section 4, circular complete graph | `circularComplete`, `neighborhoodPre`, `neighborhoodComplex` | [`CircularGraph.lean`](NerveArcs/CircularGraph.lean) |
| Definition 5.1, cyclic polytope `C_d(n)` | `cyclicPolytope`, `TopComb.Polytope.momentPt` | [`CyclicPolytopes.lean`](NerveArcs/CyclicPolytopes.lean) |
| Definition 5.3, trigonometric moment curve `γ̃_{2d}` | `TopComb.Circle.trigMomentCurve` | [`TrigPoly.lean`](../../lib/TopComb/Circle/TrigPoly.lean) |
| Section 5, points of `C_{2d}(n)` on `γ̃_{2d}` | `TopComb.Polytope.trigCyclicPts` | [`TrigCyclic.lean`](../../lib/TopComb/Polytope/TrigCyclic.lean) |
| Section 5, `∂C_{2d}(n)` | `cyclicBoundary`, `TopComb.Polytope.IsEvenBlockSet` | [`CyclicBoundary.lean`](NerveArcs/CyclicBoundary.lean), [`EvenBlocks.lean`](../../lib/TopComb/Polytope/EvenBlocks.lean) |
| Proof of Theorem 5.9, the map `f` | `polytopeMap` | [`PolytopeEquivalence.lean`](NerveArcs/PolytopeEquivalence.lean) |
| Remark 5.10, `(n,k)`-admissible sets and the cochain `β̃` | `IsAdmissible`, `IsAdmissibleSeq`, `oddBeta` | [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Remark 5.10, the facet `⋃ᵢ {i(n-k) - 1, i(n-k)}` | `oddDeltaSet` | [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Remark 5.10, the fundamental cycle of `∂C_{2d}(n)` and its class in `H̃_{2l+1}(N(n,k))` | `fundCycle`, `fundClass` | [`FundamentalCycle.lean`](NerveArcs/FundamentalCycle.lean), [`OddDual.lean`](NerveArcs/OddDual.lean) |
| Definition 5.5, homogeneous trigonometric polynomial `p_z` | `TopComb.Circle.homTrigPoly` | [`TrigPoly.lean`](../../lib/TopComb/Circle/TrigPoly.lean) |
| Conjecture 5.11, simplicial collapse | `PreAbstractSimplicialComplex.CollapsesTo` (TauCeti) | [`Collapse/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean) |
| Section 6, simplex `Δ`, cycles `gⁱ ∂Δ`, classes `αᵢ` | `deltaList`, `delta`, `alphaCycle`, `alphaClass` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Section 6, cochain `β̃` and its support `𝔅` | `betaCochain`, `IsBetaFace` | [`EvenGenerators.lean`](NerveArcs/EvenGenerators.lean) |
| Section 6, reduced homology `H̃_d(N(n,k); ℤ)` | `TopComb.SetChain.RedHom ℤ (nerveFaces n k) d` | [`OrientedChains.lean`](../../lib/TopComb/Simplicial/OrientedChains.lean) |
| Remark 6.2, `N(n,k) ∩ ∂C_{2l+2}(n)` and `N(n,k) ∪ ∂C_{2l+2}(n)` | `interComplex`, `unionComplex` | [`EvenIntersection.lean`](NerveArcs/EvenIntersection.lean) |
| Section 7, dihedral group `D_{2n}` | `DihedralGroup n` (Mathlib), `dihedralAut` | [`Automorphisms.lean`](NerveArcs/Automorphisms.lean) |
| Section 7, the action on homology | `dihedralRedHom`, `dihedralRealization`, `singularH` | [`HomologyAction.lean`](NerveArcs/HomologyAction.lean) |
| Proof of Proposition 7.3, rotation `R` and reflection `E` | `blockRot`, `blockRefl` | [`HomologyAction.lean`](NerveArcs/HomologyAction.lean) |
| Section 9, circular arcs | `UnitAddCircle` (Mathlib), `IsArc` | [`Arcs.lean`](NerveArcs/Arcs.lean) |
| Section 9, closed arcs and endpoint order | `closedArc`, `clockwiseIco`, `clockwiseIoc`, `ArcLE` | [`ClosedArcs.lean`](NerveArcs/ClosedArcs.lean) |
| Corollary 9.6, metric complexes | `closedCechComplex`, `closedRipsComplex` | [`MetricModels.lean`](NerveArcs/MetricModels.lean) |
| Theorem 9.4, homotopy types | `HasArcHomotopyType` | [`HomotopyTypes.lean`](NerveArcs/HomotopyTypes.lean) |

**Circular models.** The ratio conditions of `theorem_3_6_odd`, `theorem_3_6_even`,
`lemma_5_8`, `polytopeMap_ne_zero`, `theorem_5_9`, `isCocycle_oddBeta`, `remark_5_10_facet`,
`pair_oddBeta_fundCycle`, `remark_5_10`, `Conjecture_5_11`, `proposition_6_1`, `remark_6_2`,
`remark_6_2_mayerVietoris`, `remark_6_2_homotopy`, `proposition_7_2`, `proposition_7_3`,
`theorem_8_2_odd` and `theorem_8_2_even` are written with the positive denominators cleared, as
equalities and inequalities of natural numbers.

**Clique complexes.** `cliqueOfNerve U hU` (Definition 2.3) is `(nerve U hU).flagClosure` by
definition, and `K.flagClosure` is the clique complex `K.oneSkeleton.cliqueComplex` of the
one-skeleton by definition; the results are stated with `flagClosure`.

**Neighborhood complex.** `neighborhoodPre G` has the nonempty vertex sets with a common
neighbor; `neighborhoodComplex G` is the same complex for a graph without isolated vertices.
Corollary 4.2 is stated with its polyhedron `TopComb.Nerve.Poly (neighborhoodPre G)` in the
weak realization of the full simplex.

**Cyclic polytopes.** `cyclicPolytope N d` lists the vertices `γ(0), …, γ(N)` of `C_d(n)`,
`n = N + 1`. Its boundary complex `TopComb.Polytope.boundaryCx` has as faces the nonempty vertex
sets in a supporting hyperplane; in `theorem_5_2` the maximal simplices of `∂C_d(n)` are its faces
with `d` vertices, and "simplicial" is `TopComb.Polytope.IsSimplicialConfig` (the vertices of every
face are affinely independent).

**The trigonometric cyclic polytope.** `trigCyclicPts N d` lists the points `γ̃_{2d}(v/n)`,
`v = 0, …, N`, `n = N + 1`. `cyclicBoundary n d` is generated by the disjoint unions of `d` sets
`[i, i + 1]_n` (`IsEvenBlockSet d σ`: `σ = s ∪ (s + 1)` with `|s| = d` and no two elements of
`s` consecutive). `mem_cyclicBoundary_iff_mem_boundaryCx` identifies `cyclicBoundary (N + 1) d`
with the boundary complex of `trigCyclicPts N d`, and `trigCyclic_facet_iff` states that the
maximal simplices of that complex are the even block sets. A simplicial collapse is TauCeti's
`PreAbstractSimplicialComplex.CollapsesTo`, the reflexive–transitive closure of elementary
collapses. In `theorem_5_9` both complexes are polyhedra `TopComb.Nerve.Poly` in the weak
realization of the full simplex on `Fin n`; `TopComb.Nerve.InclusionHomotopyEquiv P Q` states a
homotopy equivalence `e` that is the inclusion (`IsInclusion e.toFun`).

**Trigonometric polynomials.** `trigMomentCurve d t` lies in `EuclideanSpace ℝ (Fin (2 * d))`;
its coordinates `2j` and `2j + 1` (from `0`) are `cos (2π (j + 1) t)` and `sin (2π (j + 1) t)`.
`homTrigPoly z t` is the inner product `⟪z, trigMomentCurve d t⟫`. In Corollary 5.7 a hyperplane
`H` with `γ̃_{2d}(I)` strictly on one side is given by a normal vector `z ≠ 0` with
`⟪z, γ̃_{2d}(t)⟫ > 0` for `t ∈ I`, as in the paragraph before Definition 5.5.

**Automorphisms.** The automorphism group of `N(n,k)` in `lemma_7_1` is the vendored
`PreAbstractSimplicialComplex.SimplicialAut` of `nerveModel n k` (its underlying precomplex
`nervePre n k`, the name used by `lemma_7_1_eq` and `dihedralAut`), the group of bijections of
`Fin n` that preserve and reflect faces. The rotation `r i` of `DihedralGroup n` acts by
`x ↦ x + i`, the reflection `sr i` by `x ↦ -x - i`; the paper's generators are `g = r 1` and
`ε = sr 0`.

**Homology.** Propositions 6.1 and 7.2 are stated in reduced simplicial homology with integer
coefficients: `TopComb.SetChain.RedHom ℤ (nerveFaces n k) d` is the module of cycles on the
faces of `N(n,k)` with `d + 1` vertices modulo boundaries, for the augmented boundary (so that
degree `0` is reduced). An oriented simplex `[v₀, …, vₘ]` is
`TopComb.SetChain.oriented ℤ [v₀, …, vₘ]`, and `h ∈ D_{2n}` acts through the chain map
`[v₀, …, vₘ] ↦ [h v₀, …, h vₘ]` (`dihedralRedHom`). The classes `αᵢ = [gⁱ ∂Δ]` are defined for
every `i : ℤ` (`alphaClass`), with `αᵢ = α_{i+(n-k)}` (`alphaCycle_add`). In `proposition_6_1`
the basis is stated as linear independence together with spanning, and
`H̃_{2l}(N(n,k)) = ℤ^{n-k-1}` as a linear equivalence. Proposition 7.3 is stated in singular
homology `singularH m` of the realization, where `h ∈ D_{2n}` acts by
`dihedralRealization n k h`, the realization of the simplicial automorphism. In `remark_6_2` the
maximal faces of `∂C_{2l+2}(n)` are the even block sets with `l + 1` blocks, and `gⁱΔ` is the
image of the vertex set of `Δ` under `rot n i`.

**Remark 3.7.** `pureBoundary K d` is the subcomplex generated by the faces of `K` with `d`
vertices that lie in exactly one maximal face (`Maximal (· ∈ K)`); `remark_3_7` applies it to
`nervePre n k` with `d = k`, the number of vertices of a `(k-1)`-face. `S^{k-2} × S¹` is
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1 × Circle`. The twisted sphere product
`TwistedSphereProduct m` is the set of `(w, y, z) ∈ ℂ × ℝ^m × S¹` with `|w|² + |y|² = 1` and
`w² = |w|² z`; `twistedCover_surjective` and `twistedCover_eq_iff` identify it with the quotient
of `S^m × ℝ` by `((a, y), t) ∼ ((-a, y), t + 1)`, the mapping torus of a reflection of `S^m`.

**Remark 5.10.** An `(n,k)`-admissible set is a set of vertices `a₁ < ⋯ < a_{2l+2}` of `ℤ/n`
(represented by `0, …, n - 1`) with the printed conditions for `a₀ = 0` (`IsAdmissibleSeq`), and
`oddBeta n k l` is the cochain with value `1` on admissible sets, each listed in increasing order,
and `0` elsewhere. The fundamental cycle `fundCycle n d` of `∂C_{2d}(n)` is the elementary
symmetric polynomial `e_d(E₀, …, E_{n-1})` in the oriented edges `E_j = [j, j + 1]`; its
coefficient is `±1` on every facet and `0` elsewhere (`fundCycle_apply_of_isEvenBlockSet`,
`fundCycle_apply_of_not`), and `fundClass` is its class in `H̃_{2l+1}(N(n,k); ℤ)` (Lemma 5.8).

**Remark 6.2.** `N(n,k) ∩ ∂C_{2l+2}(n)` is `nervePre n k ⊓ cyclicBoundary n (l + 1)` in
`remark_6_2_homotopy`, with polyhedra in the full simplex as in `theorem_5_9`, and
`interComplex` as an abstract simplicial complex; `N(n,k) ∪ ∂C_{2l+2}(n)` is `unionComplex`. The
maps on `H̃_{2l}` are `TopComb.SetChain.redHomInclusion`. For `n - k = 2` (so `n = 2l + 2`) the
cyclic polytope `C_{2l+2}(n)` is not defined; `cyclicBoundary n (l + 1)` is then the full simplex,
and the statements hold because every face of `N(n,k)` lies in it.

**Circular arcs.** The circle is Mathlib's `UnitAddCircle`, that is `AddCircle (1 : ℝ)`, with
circumference one. `IsArc U` means that `U` is the nonempty image of an order-connected interval
of `ℝ`. Endpoint arcs use clockwise coordinates in `[0,1)`, with `closedArc a a = {a}`.
Complexes have nonempty faces; the realizations are weak simplicial realizations.

**Subfamilies.** A finite subfamily is a `Finset` of the original index type. Its nerve is the
restriction to the corresponding subtype, identified with the nerve of the restricted family
by `nerve_restrict`. In `theorem_9_7` the first model parameter is the cardinality of that subtype,
and the homotopy equivalence's forward map equals `restrictInclusion.realizationMap`.

**Metric complexes.** `closedCechComplex p r hr` is the nerve of the closed balls of radius `r`.
`closedRipsComplex p r hr` has all nonempty faces whose pairwise distances are at most `r`.
`HasArcHomotopyType` states contractibility, a homotopy equivalence to an odd-dimensional
sphere, or a homotopy equivalence to a wedge of `m ≥ 1` even-dimensional spheres. Dimension zero
is included.

## Differences from the paper

**Theorem 2.2.** The paper states the Nerve Theorem for a simplicial complex `K` and a covering
`𝒰` by subcomplexes: if every nonempty finite intersection of members of `𝒰` is contractible,
then `N(𝒰) ≃ K`. `theorem_2_2` assumes in addition that `K` is finite and that the covering
family is finite, the form used for the circular models. This version is confirmed by the
author.

**Remark 3.7.** The paper obtains the boundary manifolds from Kühnel–Lassmann and
Bagchi–Datta. `remark_3_7` proves them directly, and reads "is a triangulation of" as a
homeomorphism from the polyhedron of the boundary onto the named space; the PL structure is not
addressed. It also states that `N(n,k)` is pure of dimension `k`, as the definition of the
boundary requires.

**Lemma 3.4.** The paper states that if `K` is the union of two contractible subcomplexes `K₁`
and `K₂`, then `K ≃ Σ(K₁ ∩ K₂)`. `lemma_3_4` states this with the simplicial suspension, whose
suspension of the void complex is two points, so the case `K₁ ∩ K₂ = ∅` (with `K ≃ S⁰`) is
included. This convention is confirmed by the author.

**Corollary 4.2.** The paper defines `conn(Y)` as the minimum `k` such that `Y` is
`k`-connected; the formalization uses the intended largest such `k` (`TopComb.conn`, in
`WithTop ℤ`), and assumes `d ≥ 1`, as the paper implicitly does. `corollary_4_2` states that the
chromatic number is finite and compares it, coerced to `WithTop ℤ`, with the connectivity. This
reading is confirmed by the author.

**Proposition 5.4.** The paper states that for `n ≥ 2d + 1` the cyclic polytope `C_{2d}(n)` is
combinatorially equivalent to the convex hull of the points `γ̃_{2d}(v/n)`, `0 ≤ v < n`.
`proposition_5_4` makes "combinatorially equivalent" precise for the same vertex labels: the
trigonometric points are in simplicial position, and their boundary complex equals that of
`C_{2d}(n)` (vertex `v` corresponding to `γ̃_{2d}(v/n)` and to `γ(v)`). This reading is confirmed by
the author.

**Theorem 5.6 and Corollary 5.7.** `theorem_5_6` and `corollary_5_7` assume `d ≥ 1`, as the
paper implicitly does: for `d = 0` there is no nonzero coefficient vector `z ∈ ℝ^0`. This
convention is confirmed by the author.

**Lemma 5.8.** The paper assumes `l/(l+1) < k/n` and `n ≥ 2l + 3` and concludes
`∂C_{2l+2}(n) ⊆ N(n,k)` for the natural ordering of the vertices. `lemma_5_8` assumes only
`l/(l+1) < k/n`; the hypothesis `n ≥ 2l + 3` is not used by the inclusion.

**Theorem 5.9.** The formal proof uses a different argument for the homotopy equivalence: the
Hopf classification of self-maps of `S^{2l+1}` in place of Whitehead's theorem. This proof is
confirmed by the author.

**Proposition 6.1.** The paper assumes `k/n = l/(l+1)` for some `l ≥ 0`. `proposition_6_1`
assumes in addition `k ≤ n − 2`, as Theorem 3.6 and the paper implicitly do; for `k = n − 1` the
simplex `Δ` has repeated vertices and `H̃_{2l}(N(n, n−1)) = 0`. This convention is confirmed by
the author.

**Remark 5.10.** The paper concludes that `[β̃]` and `[∂C_{2l+2}(n)]` are the generators of
`H^{2l+1}(N(n,k)) = ℤ` and `H_{2l+1}(N(n,k)) = ℤ`. `remark_5_10` states that the fundamental class
spans `H̃_{2l+1}(N(n,k); ℤ)` and that the Kronecker pairing with `β̃` is an isomorphism
`H̃_{2l+1}(N(n,k); ℤ) → ℤ`, in place of a statement in cohomology. This reading is confirmed by
the author.

**Remark 6.2.** The paper assumes `k/n = l/(l+1)`; `remark_6_2_mayerVietoris` and
`remark_6_2_homotopy` assume in addition `k ≤ n - 2`, as `proposition_6_1`. The paper's
Mayer–Vietoris argument states that the first arrow
`H̃_{2l}(N(n,k) ∩ ∂C_{2l+2}(n)) → H̃_{2l}(N(n,k)) ⊕ H̃_{2l}(∂C_{2l+2}(n))` is a surjection
`ℤ^{n-k-1} → ℤ^{n-k-1}`. `remark_6_2_mayerVietoris` states that its first component is surjective
(the second summand is zero), together with the vanishing of the last arrow on `H̃_{2l}(N(n,k))`;
the Mayer–Vietoris sequence itself is not stated. This version is confirmed by the author.

**Section 9.** The paper works with circular arcs `[a, b]` in `S¹`, and in the proof of
Proposition 9.2 allows open, half-open or closed arcs. In `lemma_9_1`, `proposition_9_2` and
`theorem_9_4` an arc is the image in `ℝ/ℤ` of a nonempty interval of `ℝ` (closed, open or
half-open, points and the whole circle included), and the closed arc `[a,a]` is `{a}`. This
convention is confirmed by the author.

**Theorem 9.7.** The paper states that for `n` circular arcs one can compute in time
`O(n log n)` a subcollection `𝒰′` with `N(𝒰′) ≅ N(|𝒰′|, k)` for some `k` and with the inclusion
`N(𝒰′) ↪ N(𝒰)` a homotopy equivalence. `theorem_9_7` states the existence of such a subfamily,
with the inclusion a homotopy equivalence for the nerve and also for its clique complex. It does
not assert the running-time bound. This version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Circle metric classification at every nonnegative scale | `circle_metric_classification` | [`Main.lean`](NerveArcs/Main.lean) |
| Simultaneous inclusion equivalences for arbitrary finite complexes | `exists_minimal_restriction` | [`Reduction.lean`](NerveArcs/Reduction.lean) |
| Exact connectivity of spheres and finite bouquets | `conn_sphere`, `conn_sphereBouquet` | [`Connectivity.lean`](NerveArcs/Connectivity.lean) |
| `N(n,k) ∩ ∂C_{2l+2}(n) ↪ N(n,k)` induces isomorphisms on all reduced homology groups `H̃_d`, `d ≥ 1`, for `k/n = l/(l+1)`, `l ≥ 1`, `n - k ≥ 3` | `bijective_redHomInclusion` | [`EvenIntersection.lean`](NerveArcs/EvenIntersection.lean) |
| An even block set with fewer than `n` vertices determines its blocks | `blockSet_injective` | [`FundamentalCycle.lean`](NerveArcs/FundamentalCycle.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Nerve.Circular` for the circular models, suspension recurrence, sphere and bouquet
  classifications, and the specified map of Theorem 8.5;
* `TopComb.Nerve.NerveLemma`, `Gluing`, and `MappingCylinder` for the finite nerve theorem and
  the homotopy equivalences induced by deleting dominated vertices;
* `TopComb.Index.Conn`, sphere connectivity, and reduced homology of sphere bouquets for the
  exact connectivity in Corollary 4.2;
* `TopComb.Circle.Arcs` (`TopComb.AddCircle.exists_coe_eq_sub`, `dist_coe_coe`,
  `norm_coe_le_abs`) for the metric of `ℝ/ℤ`;
* `TopComb.Polytope.Cyclic` (`gale_evenness`, `isSimplicialConfig_cyclicPts`) for Theorem 5.2;
* `TopComb.Polytope.EvenBlocks` and `TopComb.Polytope.TrigCyclic` for the faces of `C_{2d}(n)`
  as subsets of even block sets and for the trigonometric cyclic polytope (Proposition 5.4);
* `TopComb.Polytope.BoundaryPoly` (the realization of a boundary complex, and the homotopy
  equivalence with `ℝ^D ∖ {0}`) and `TopComb.Homotopy.SphereFactor` (a factorization criterion
  for homotopy equivalences between spaces homotopy equivalent to a sphere, from the Hopf
  classification) for Theorem 5.9;
* `TopComb.Circle.TrigPoly` for homogeneous trigonometric polynomials and the theorem of Gilbert
  and Smyth (Theorem 5.6, Corollary 5.7 and Theorem 5.12);
* `TopComb.Simplicial.OrientedChains` for oriented simplices, signed chain maps, reduced
  simplicial homology and its comparison with singular homology (Propositions 6.1 and 7.2,
  Remarks 5.10 and 6.2), and TauCeti's action of linear isometries on the homology of spheres by
  the sign of the determinant (Proposition 7.3);
* `TopComb.Simplicial.SubcomplexHomology` (the homology of the inclusion of a subcomplex, from
  simplicial to singular homology), `TopComb.Connectivity.Skeleton` (connectivity is detected by a
  skeleton) and the vendored homological Whitehead theorem for Remark 6.2;
* the metric, clique, simplicial-map, and homology code in the vendored PaperLib modules,
  described in [`lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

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
NerveArcs/Models.lean             numbered standard-model results
NerveArcs/MetricModels.lean       circle metric identifications and inclusions
NerveArcs/Examples.lean           intersections and maximal-face counts
NerveArcs/CircularGraph.lean      graph coloring and the neighborhood complex
NerveArcs/Connectivity.lean       exact connectivity and Corollary 4.2
NerveArcs/Arcs.lean               finite witnesses and cyclic traces of arcs
NerveArcs/FiniteModel.lean        nerve-preserving finite models
NerveArcs/ClosedArcs.lean         endpoint order and Lemma 9.1
NerveArcs/ClosedRealization.lean  realization of discrete endpoint intervals
NerveArcs/ClosedModel.lean        closed models with pairwise distinct endpoints
NerveArcs/DiscreteArcs.lean       finite interval and domination definitions
NerveArcs/Minimal.lean            classification of minimal discrete arc nerves
NerveArcs/Reduction.lean          simultaneous deletion of dominated vertices
NerveArcs/Realization.lean        realization maps and subfamily inclusions
NerveArcs/HomotopyTypes.lean      standard model homotopy types
NerveArcs/MetricArcs.lean         closed balls and the half-scale Rips identification
NerveArcs/Main.lean               classification and metric corollaries
NerveArcs/CyclicPolytopes.lean    cyclic polytopes and Gale's evenness condition (Theorem 5.2)
NerveArcs/TrigPolynomials.lean    Theorems 5.6, 5.12 and Corollary 5.7
NerveArcs/CyclicBoundary.lean     the boundary of C_{2d}(n) in N(n,k) (Lemma 5.8, Conjecture 5.11)
NerveArcs/PolytopeEquivalence.lean  Theorem 5.9
NerveArcs/Automorphisms.lean      automorphisms of the circular nerves (Lemma 7.1)
NerveArcs/EvenGenerators.lean     minimal generators of the even homology (Proposition 6.1)
NerveArcs/EvenBoundary.lean       facets of the cyclic polytope in N(n,k) (Remark 6.2, first claim)
NerveArcs/HomologyAction.lean     the dihedral action on homology (Propositions 7.2, 7.3)
NerveArcs/FundamentalCycle.lean   the fundamental cycle of the boundary of C_{2d}(n)
NerveArcs/OddDual.lean            the dual generator of the odd homology (Remark 5.10)
NerveArcs/EvenIntersection.lean   N(n,k) ∩ ∂C_{2l+2}(n) (Remark 6.2)
NerveArcs/BoundaryFaces.lean      the faces of the boundary of N(n,k) (Remark 3.7)
NerveArcs/BoundaryCover.lean      windows of the universal cover of the boundary
NerveArcs/BoundaryFourier.lean    real Fourier coordinates on ℤ/k
NerveArcs/BoundaryCoords.lean     global coordinates on the boundary
NerveArcs/BoundaryManifold.lean   the boundary manifolds (Remark 3.7)
Audit.lean                        statements and axiom checks
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
