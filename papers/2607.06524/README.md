# Lower Bounds for Approximating the Vietoris–Rips Filtration

> K. McCabe, *Lower Bounds for Approximating the Vietoris–Rips Filtration*,
> [arXiv:2607.06524](https://arxiv.org/abs/2607.06524).

The formalization covers the lower bounds of Sections 3.1 to 3.3: Theorem 3.3 with the bound
`4^(|X|/5)` for `c ∈ [1, √2)`, Theorem 3.8 with the bound `Ω(|X|^(1 + α(c)))` for every `c ≥ 1`, and
Corollaries 3.2, 3.11, 3.12, 3.14 and 3.15 for homotopy approximations, the intrinsic Čech
filtration and bifiltrations. Lemma 3.6 is formalized in part, as a bound for first homology. The
results that are left out are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`RipsApproximation`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 2.1 | `lemma_2_1` | [`GraphSpaces.lean`](RipsApproximation/GraphSpaces.lean) |
| Section 2.3, size of a filtration | `size_ofMonotone` | [`Filtrations.lean`](RipsApproximation/Filtrations.lean) |
| Section 2.3, bounds for `β₀(C_i F)` | `lemma_3_1` | [`Factorization.lean`](RipsApproximation/Factorization.lean) |
| Lemma 3.1 | `lemma_3_1`, `IsApproximation.structureRank_le` | [`Factorization.lean`](RipsApproximation/Factorization.lean) |
| Corollary 3.2 | `corollary_3_2`, `corollary_3_2_two_parameters`, `corollary_3_2_size` | [`HomotopyApproximations.lean`](RipsApproximation/HomotopyApproximations.lean) |
| Theorem 3.3 (i) | `theorem_3_3_i` | [`Exponential.lean`](RipsApproximation/Exponential.lean) |
| Theorem 3.3 (ii) | `theorem_3_3_ii`, `mul_pow_card_spaceY_le` | [`Exponential.lean`](RipsApproximation/Exponential.lean) |
| Lemma 3.6, rank in first homology | `card_edgeSet_add_one_le` | [`LargeGirth.lean`](RipsApproximation/LargeGirth.lean) |
| Lemma 3.7, for coset graphs | `lemma_3_7` | [`LargeGirth.lean`](RipsApproximation/LargeGirth.lean) |
| Theorem 3.8 | `theorem_3_8`, `alpha_eq` | [`Superlinear.lean`](RipsApproximation/Superlinear.lean), [`LargeGirth.lean`](RipsApproximation/LargeGirth.lean) |
| Section 3.1, other graphs of large girth | `card_edgeSet_add_one_le`, `IsApproximation.structureRank_le` | [`LargeGirth.lean`](RipsApproximation/LargeGirth.lean), [`Factorization.lean`](RipsApproximation/Factorization.lean) |
| Remark 3.10, values | `remark_3_10_k`, `remark_3_10_table` | [`Exponent.lean`](RipsApproximation/Exponent.lean) |
| Remark 3.10, bounds and asymptotics | `dc_bounds`, `remark_3_10_bounds`, `remark_3_10_asymptotics`, `remark_3_10_asymptotics_cech` | [`Exponent.lean`](RipsApproximation/Exponent.lean) |
| Corollary 3.11 (1) | `corollary_3_11_i` | [`Exponential.lean`](RipsApproximation/Exponential.lean) |
| Corollary 3.11 (2) | `corollary_3_11_ii`, `mul_pow_card_spaceY_le` | [`Exponential.lean`](RipsApproximation/Exponential.lean) |
| Corollary 3.12 | `corollary_3_12` | [`Superlinear.lean`](RipsApproximation/Superlinear.lean) |
| Lemma 3.13 | `lemma_3_13` | [`Slices.lean`](RipsApproximation/Slices.lean) |
| Corollary 3.14 | `corollary_3_14_X`, `corollary_3_14_Y` | [`Slices.lean`](RipsApproximation/Slices.lean) |
| Corollary 3.15 | `corollary_3_15_rips`, `corollary_3_15_cech` | [`Superlinear.lean`](RipsApproximation/Superlinear.lean) |
| Section 4, `VR(X)` approximates itself | `isApproximation_refl`, `isFinitelyPresented_rips`, `size_rips` | [`Filtrations.lean`](RipsApproximation/Filtrations.lean) |

**Not formalized:** the homotopy equivalence `VR(X)_1 → VR(X)_j` of Lemma 3.6, which is the cited
Proposition 2.2 of Adamaszek; the join formula for homology (Lemma 2.2) and Alexander duality (Lemma
2.3), for which the proofs here use explicit cycles and cocycles; the existence and uniqueness of
minimal presentations over products of total orders, which the paper cites; the graphs `CD(k, q)` of
Lazebnik, Ustimenko and Woldar, and so Lemma 3.7 for these graphs, in whose place coset graphs are
used; the remarks on memory in Section 2.3; the description in Section 2.4 of `c`-interleavings of
filtrations by inclusions; Remark 3.4 on Turán graphs, Remark 3.5 on the optimality of the argument
and Remark 3.9 on generalized polygons; the discussion of extremal graph theory in Remark 3.10; the
examples of bifiltrations in Remark 3.16; and Conjectures 4.1 and 4.2 with the comments on them in
Section 4, such as the bound `1 + 1/⌊3⌊c²⌋/2⌋ ≤ 4/3` for the exponent of the girth argument.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `SCpx` | `SCpx` | [`Basic.lean`](RipsApproximation/Basic.lean) |
| free modules, presentations | `TopComb.PersistenceModules.freeModule`, `TopComb.PersistenceModules.FreePresentation` | [`PersistenceModules/FreePresentations.lean`](../../lib/TopComb/PersistenceModules/FreePresentations.lean) |
| Betti numbers `β₀`, `β₁` | `TopComb.PersistenceModules.betti₀`, `TopComb.PersistenceModules.betti₁` | [`PersistenceModules/FreePresentations.lean`](../../lib/TopComb/PersistenceModules/FreePresentations.lean) |
| `C_i F`, `H_i(F)` | `chains`, `homology` | [`Basic.lean`](RipsApproximation/Basic.lean) |
| finitely presented functor, size | `IsFinitelyPresented`, `size` | [`Basic.lean`](RipsApproximation/Basic.lean) |
| interleavings | `TopComb.PersistenceModules.IsInterleaved` | [`PersistenceModules/PreorderInterleavings.lean`](../../lib/TopComb/PersistenceModules/PreorderInterleavings.lean) |
| `c`-approximation (Definition 2.4) | `IsApproximation`, `IsApproximation₂` | [`Basic.lean`](RipsApproximation/Basic.lean) |
| weak equivalence (Definition 2.5) | `WeaklyEquivalent` | [`HomotopyApproximations.lean`](RipsApproximation/HomotopyApproximations.lean) |
| homotopy `c`-approximation (Definition 2.6) | `IsHomotopyInterleaved`, `IsHomotopyApproximation`, `IsHomotopyApproximation₂` | [`HomotopyApproximations.lean`](RipsApproximation/HomotopyApproximations.lean) |
| `VR(X)`, `I(X)` | `rips`, `cech` | [`Basic.lean`](RipsApproximation/Basic.lean) |
| graph as a complex, clique complex, graph power, `V(G)` as a metric space | `graphComplex`, `cliqueComplex`, `graphPower`, `graphSpace` | [`GraphSpaces.lean`](RipsApproximation/GraphSpaces.lean) |
| the spaces `X_n`, `Y_n` of Theorem 3.3 | `spaceX`, `spaceY` | [`Exponential.lean`](RipsApproximation/Exponential.lean) |
| rank of a structure map | `structureRank` | [`Factorization.lean`](RipsApproximation/Factorization.lean) |
| `k(c)`, `d(c)`, `α(c)` | `kc`, `dc`, `alpha` | [`LargeGirth.lean`](RipsApproximation/LargeGirth.lean) |
| containing a filtration as a slice | `slice`, `ContainsSlice` | [`Slices.lean`](RipsApproximation/Slices.lean) |

**Functors.** The functors to `SCpx` may have infinite simplicial complexes as values. The complexes
of a finitely presented functor are finite (`IsFinitelyPresented.finite_carrier`), as in the paper.
Simplicial homology is that of the chain complex with the simplices as a basis; it is naturally
isomorphic to the singular homology of the realization
(`TopComb.SimplicialComplexCat.homologyIsoSingular`).

**Betti numbers.** `betti₀ M` and `betti₁ M` are the least ranks of `F₀` and of `F₁` among the
finite presentations `F₁ → F₀ → M → 0`, each minimum taken by itself. If one presentation attains
both, it is a minimal presentation in the sense of the paper, and the numbers are its ranks
(`TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq` and `.betti₁_eq`). By the result
that the paper cites, this is the case over products of total orders, so that the numbers and the
size are the printed ones there. In general the size defined here is at most the size computed from
any presentations, and a lower bound for it is a lower bound for both.

**Approximation factors.** The number `c` is a nonnegative real number with `1 ≤ c`, and the
half-line `[0, ∞)` is the type `ℝ≥0`.

**Interleavings.** An interleaving is a functor on the thin category with two copies of the index
set, as in the paper. Its restrictions to the two copies are isomorphic to the given functors, where
the paper has equalities; the two notions are equivalent, as a functor can be transported along
isomorphisms of its values.

## Differences from the paper

**Two parameters.** The index set `T` is an arbitrary preorder, and `B` is an arbitrary functor on
`T × [0, ∞)`; in the paper `T` is totally ordered, and `B` is a bifiltration in Lemma 3.13 and
Corollaries 3.14 and 3.15. In the same way `G` is an arbitrary functor in Lemma 3.1.

**Coefficients.** The field `k` belongs to the universe `Type` in the results on realizations and
slices, which are Corollaries 3.2, 3.14 and 3.15. In the other results it belongs to any universe.

**Lemma 2.1.** The graph has finitely many vertices, as its vertex set is used as a finite metric
space.

**Section 2.3.** `size_ofMonotone` is stated for a filtration on a finite vertex set, over any
preorder, in which every simplex has a birth and one index is above all births.

**Corollary 3.2.** The corollary adds that the lower bounds of the paper hold for homotopy
`c`-approximations. For Lemma 3.1 this is `corollary_3_2_size`. For the other bounds it follows by
composing them with `corollary_3_2` or `corollary_3_2_two_parameters`, and there are no separate
statements.

**Theorem 3.3 and Corollaries 3.11 and 3.14.** The families are the spaces `spaceX n` for `n ≥ 2`
and `spaceY i n` for `i ≥ 1` and `n ≥ 1` (the paper's proof has `n ≥ 3`). They do not depend on `c`
or on `k`. Theorem 3.3 and Corollary 3.11 include the bound for the rank of the structure map in the
degree that the paper names. The estimate `(|Y| / (i + 1) - 1)^(i + 1) = Ω(|Y|^(i + 1))` is
`mul_pow_card_spaceY_le`, with an explicit constant.

**Lemma 3.6.** The paper prints that `VR(X)_1 → VR(X)_j` is a homotopy equivalence if the girth is
at least `3j + 1`. `card_edgeSet_add_one_le` is the consequence that is used for Theorem 3.8: for
`j = ⌊c²⌋` the rank of `H₁(VR(X)_1) → H₁(VR(X)_{c²})` is at least `|E| - |V| + 1`.

**Lemma 3.7.** The graphs are not the graphs `CD(k(c), q)` of Lazebnik, Ustimenko and Woldar but
coset graphs of two subgroups of a group of `2 × 2` matrices over truncated polynomials. They have
the properties that the paper uses, with the same exponent: they are connected and bipartite, the
girth is at least `k(c) + 5`, and `|V| ≤ 2 q^d(c)` and `|E| = q |V| / 2`. The lemma is stated as the
existence of such a graph for every `c ≥ 1` and every prime `q`. The estimate
`dim H₁(G) = Ω(|V|^(1 + 1/d(c)))` has the constant `1/12`, for `q ≥ 3` and every field.

**Theorem 3.8 and Corollaries 3.12 and 3.15.** The bound `Ω(|X|^(1 + α))` for an infinite family is
stated as follows: there are `C > 0` and a sequence of finite metric spaces `X` with `|X| → ∞` such
that `C |X|^(1 + α)` is a lower bound for each of them. The spaces and `C` do not depend on `k` or
on the approximation, and the proof has `C = 1/12`. The spaces are the vertex sets of the graphs of
Lemma 3.7. Theorem 3.8 and Corollary 3.12 include the bound for the rank in first homology. For
Corollary 3.12 the formal proof compares the ranks for the two filtrations, and the approximation is
not rescaled.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `I(X)` is finitely presented of size `2^∣X∣ - 1` | `isFinitelyPresented_cech`, `size_cech` | [`Filtrations.lean`](RipsApproximation/Filtrations.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/PersistenceModules/`: free presentations and Betti numbers of persistence modules over a
  preorder, and interleavings of functors on a preorder;
* `TopComb/Simplicial/`: the chain complex and the homology of simplicial complexes as functors, the
  chains of filtrations, and lower bounds for ranks in homology by alternating cocycles;
* `TopComb/Girth/`: coset graphs with large girth and many edges, and the first homology of
  complexes of short distances in graphs of large girth.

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
RipsApproximation/Basic.lean                   sizes, approximations, VR(X) and I(X)
RipsApproximation/Factorization.lean           Lemma 3.1
RipsApproximation/Filtrations.lean             finite presentation and size of VR(X) and I(X)
RipsApproximation/GraphSpaces.lean             graphs as metric spaces, Lemma 2.1
RipsApproximation/Exponential.lean             Theorem 3.3 and Corollary 3.11
RipsApproximation/HomotopyApproximations.lean  Corollary 3.2
RipsApproximation/Slices.lean                  Lemma 3.13 and Corollary 3.14
RipsApproximation/LargeGirth.lean              the exponent, Lemma 3.7 and the rank in H₁
RipsApproximation/Superlinear.lean             Theorem 3.8, Corollaries 3.12 and 3.15
RipsApproximation/Exponent.lean                Remark 3.10
Audit.lean                                     statements and axiom checks
scripts/verify.sh                              verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
