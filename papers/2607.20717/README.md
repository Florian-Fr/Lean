# Shellability of relative squeezed balls and spheres

> L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*,
> [arXiv:2607.20717](https://arxiv.org/abs/2607.20717).

The package formalizes all numbered theorems, propositions, lemmas and corollaries of the paper.
These are the shellability of relative squeezed balls and of relative squeezed spheres, with the
explicit shelling orders and the restriction faces, the generalized shelling orders of squeezed
spheres, and the lemmas on shellings in the appendix. The cited theorems of Kalai, of Lee and of
Novik and Zheng are included. The remaining parts are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SqueezedShellings`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Section 2.2, shellings by intersections | `isShellingOrder_iff_intersections` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Section 2.2, shellable complexes are constructible | `TopComb.IsShellable.isConstructible` | [`Evasive/Decomposable.lean`](../../lib/TopComb/Evasive/Decomposable.lean) |
| Lemma 2.2, restriction face criterion | `lemma_2_2` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Section 2.2, interval of added faces | `added_iff_mem_interval` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Section 2.2, `h`-numbers from restriction faces | `hNumber_eq_card` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Lemma 2.3, Gale's evenness condition | `lemma_2_3` | [`CyclicPolytopes.lean`](SqueezedShellings/CyclicPolytopes.lean) |
| Section 2.4, the set `𝓕^{[1,n]}_{2t}` | `mem_image_family_iff`, `mem_image_family_iff_even` | [`CyclicPolytopes.lean`](SqueezedShellings/CyclicPolytopes.lean) |
| Theorem 2.4 (Kalai, cited) | `theorem_2_4` | [`RelativeBalls.lean`](SqueezedShellings/RelativeBalls.lean) |
| Section 2.4, squeezed balls are balls | `isSimplicialBall_ball` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Theorem 2.5 (Lee, cited) | `theorem_2_5` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| Theorem 2.7 (Novik–Zheng, cited) | `theorem_2_7` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Proposition-Definition 3.1, facets of `S(I)` | `proposition_3_1`, `proposition_3_1_left`, `facetsOf_sphere` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| Remark 3.3 | `remark_3_3` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| Theorem 3.4 (Lee, cited) | `theorem_3_4` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| Theorem 3.5, generalized shelling | `theorem_3_5`, `isStrictTotalOrder_sphereLT` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| Proposition 3.7, the order `<_J` | `proposition_3_7` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Remark 3.8 | `remark_3_8` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Proposition 3.9 | `proposition_3_9` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Proposition-Definition 3.10, facets of `S(I, J)` | `proposition_3_10`, `proposition_3_10_left`, `proposition_3_10_right`, `facetsOf_relSphere` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| Proposition 3.11, matching sets | `proposition_3_11`, `W₂_eq` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| Theorem 3.12, relative squeezed spheres | `theorem_3_12`, `theorem_3_12_order` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| Section 4, `F ∈ B(I)` in terms of prefixes | `mem_idealFrom_restrict_iff` | [`Links.lean`](SqueezedShellings/Links.lean) |
| Proposition 4.5 | `proposition_4_5` | [`Translations.lean`](SqueezedShellings/Translations.lean) |
| Corollary 4.6 | `corollary_4_6` | [`Translations.lean`](SqueezedShellings/Translations.lean) |
| Definition 4.7, `B'` and `F' ∈ B'` | `prec_next`, `shiftTail_mem_next` | [`BallOrder.lean`](SqueezedShellings/BallOrder.lean) |
| Definition 4.7, `<_B` is a total order | `isStrictTotalOrder_ballLT` | [`BallOrder.lean`](SqueezedShellings/BallOrder.lean) |
| Remark 4.8 | `remark_4_8` | [`BallOrder.lean`](SqueezedShellings/BallOrder.lean) |
| Notation 4.9, formulas for `F^j` and `I^j` | `notation_4_9` | [`Tower.lean`](SqueezedShellings/Tower.lean) |
| Theorem 4.10, relative squeezed balls | `theorem_4_10` | [`RelativeBalls.lean`](SqueezedShellings/RelativeBalls.lean) |
| Section 4, `X_B(F)` is the restriction face | `isRestrictionFace_XB` | [`RelativeBalls.lean`](SqueezedShellings/RelativeBalls.lean) |
| Proposition 4.13 | `proposition_4_13` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Proposition 4.14 | `proposition_4_14` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Remark 4.15 | `remark_4_15`, `remark_4_15_sub` | [`RelativeBalls.lean`](SqueezedShellings/RelativeBalls.lean) |
| Lemma A.1, prefix replacement | `lemma_A_1` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Lemma A.2, reversibility | `lemma_A_2` | [`Shellings.lean`](SqueezedShellings/Shellings.lean) |
| Lemma B.1 | `lemma_B_1` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Lemma B.2 | `lemma_B_2` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Lemma B.3 | `lemma_B_3` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Lemma B.4 | `lemma_B_4` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |

**Not formalized:** the background in Section 1 on neighborly spheres, the Upper Bound Theorem and
the reconstruction of spheres; the examples of constructible balls that are not shellable, cited in
Section 2.2; the facts that `C_d(n)` is simplicial and `⌊d/2⌋`-neighborly and that its combinatorial
type does not depend on the parameters, cited in Section 2.3; the identity `|∂Δ| = ∂|Δ| ≅ S^{d-1}`
of Section 2.1 for arbitrary simplicial balls (for relative squeezed balls, `theorem_3_12` contains
that the boundary is a sphere); the description of the sets of facets of `B(I) ∖ B(I - 1)` with a
given minimum as joins, after Definitions 4.7 and 4.11; the statement of Remark 4.15 that `B(I, J)`
is a proper subcomplex of the boundary of the cyclic polytope; and Figures 1–5 with the explanations
of the diagrams.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simplicial ball, simplicial sphere | `IsSimplicialBall`, `IsSimplicialSphere` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| facets of a complex | `facetsOf` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| boundary complex `∂Δ` | `PreAbstractSimplicialComplex.pseudomanifoldBoundary` | [`Pseudomanifold.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/Pseudomanifold.lean) |
| constructible complex | `TopComb.IsConstructible` | [`Evasive/Decomposable.lean`](../../lib/TopComb/Evasive/Decomposable.lean) |
| shelling order | `PreAbstractSimplicialComplex.IsShellingOrder` | [`Shellability.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/Shellability.lean) |
| shelling of `Δ` | `IsShellingOf` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| Definition 2.1, restriction face | `TopComb.Shelling.IsRestrictionFace` | [`Shelling/RestrictionFaces.lean`](../../lib/TopComb/Shelling/RestrictionFaces.lean) |
| left set | `leftSet` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| right set | `rightSet` | [`CyclicPolytopes.lean`](SqueezedShellings/CyclicPolytopes.lean) |
| the set `𝓕^{[1,n]}_{2t}` | `family` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| initial set `𝓕(I)` | `ideal` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| `B(I)`, `S(I)` | `ball`, `sphere` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| Notation 2.6, `ℓ`, `L`, `r`, `R` | `ell`, `setL`, `arr`, `setR` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| `I - 1`, `J ≺_p I` | `sub`, `Prec` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| `B(I, J)`, `S(I, J)` | `relBall`, `relSphere` | [`Definitions.lean`](SqueezedShellings/Definitions.lean) |
| `U_1(I)`, `U_2(I)` | `U₁`, `U₂` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| Definition 3.2, the order `<_{tot,RL}` | `sphereLT` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| revlex order `<_{RL}` | `TopComb.Squeezed.RevLex` | [`SqueezedComplexes/SphereOrder.lean`](../../lib/TopComb/SqueezedComplexes/SphereOrder.lean) |
| Definition 3.6, the order `<_J` | `orderJ` | [`RelativeSpheres.lean`](SqueezedShellings/RelativeSpheres.lean) |
| `U_11`, `U_12`, `W_1`, `W_2`, `W_3` | `U₁₁`, `U₁₂`, `W₁`, `W₂`, `W₃` | [`Ridges.lean`](SqueezedShellings/Ridges.lean) |
| Notation 4.1, `F_{[1,2j]}`, `F_{[2j+1,2t]}` | `pre`, `tailFrom` | [`Links.lean`](SqueezedShellings/Links.lean) |
| Notation 4.2, `S_M(I)` and `I(M)` | `extensions`, `restrict` | [`Links.lean`](SqueezedShellings/Links.lean) |
| Notation 4.3, `B(I, k)` | `ballFrom`, `idealFrom` | [`Links.lean`](SqueezedShellings/Links.lean) |
| Notation 4.4, `φ_k(I)` | `phi` | [`Translations.lean`](SqueezedShellings/Translations.lean) |
| Definition 4.7, the order `<_B` | `ballLT` | [`BallOrder.lean`](SqueezedShellings/BallOrder.lean) |
| the total orders `<_{tot}` in Definition 4.7 | `IsTotalOrderFamily` | [`BallOrder.lean`](SqueezedShellings/BallOrder.lean) |
| Notation 4.9, `F^j` and `I^j` | `towerTuple`, `towerAntichain` | [`Tower.lean`](SqueezedShellings/Tower.lean) |
| Definition 4.11, `m` and `X_B(F)` | `mIndex`, `XB` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |
| Definition 4.12, `G_B(F, x)` | `GB` | [`RestrictionFaces.lean`](SqueezedShellings/RestrictionFaces.lean) |

**Facets as tuples.** An element `(a_1, a_1 + 1, …, a_t, a_t + 1)` of `𝓕^{[1,n]}_{2t}` is given by
the tuple `a : Fin t → ℕ` of its left ends, and `TopComb.Squeezed.facet a` is the set. The partial
order `≤_p` is the order of the entries. `mem_image_family_iff` states that for `1 ≤ 2t < n` these
sets are the facets of the cyclic polytope `C_{2t}(n)` with a left set and a right set of even size;
the middle sets have even size by Gale's condition.

**Indices of vertices.** The vertex `a_i` of a facet with the printed index `i`, `1 ≤ i ≤ 2t`, is
`vtx a k` for `k : Fin (2 * t)` with `i = k + 1`. The set `F - a_i` is `del (a, k)`. The orders and
restriction faces of squeezed spheres are defined for the pairs `(a, k)`; each facet of `S(I)` comes
from one pair (`del_injOn`).

**Initial sets and complexes.** `ideal I` consists of the tuples of `𝓕` below an element of `I`. The
bound `n` is not part of the definition, since a set below an element of `𝓕^{[1,n]}_{2t}` has all
its vertices in `[1, n]`. Complexes consist of nonempty faces.

**Balls and spheres.** `IsSimplicialBall K d` says that `K` is pure of dimension `d` and that its
space `TopComb.Nerve.Poly K` is homeomorphic to the closed unit ball of `EuclideanSpace ℝ (Fin d)`.
For `IsSimplicialSphere K d` the space is homeomorphic to the unit sphere of dimension `d`.

**Shellings and increasing lists.** `IsShellingOf K d F` says that `F : Fin m → Finset ι` is a
shelling order with facets of dimension `d` and that `K` is the complex of the faces of the sets
`F j`. `IsIncreasingList S r e` says that `e` lists the elements of `S`, each once, in increasing
order for the relation `r`. That an order is a shelling order is expressed as follows: every
increasing list of the facets is a shelling order. The orders are strict total orders on finite
sets, so that there is an increasing list (`exists_sphere_list`, `exists_ball_list`).

**Constructible complexes.** `TopComb.IsConstructible K n` refers to complexes of dimension `n - 1`,
so that a constructible complex of dimension `2t - 1` satisfies `IsConstructible K (2 * t)`.

**Sets `S_M(I)` and prefixes.** The elements `N` of `S_M(I)` are given by tuples of length `s`. In
the statements with a prefix `F_{[1,2j]}`, the number `t` of pairs is written as `s + j`.

**The sets `X_B(F)` and `G_B(F, x)`.** They depend on `I` and not on `J`. The value `∅` of `X_B(F)`
for `t = 1`, which the paper states for the first case of Definition 4.11, arises from the value `∅`
for the empty tuple, `t = 0`. In the recursion, `next k I` is the antichain
`φ_{k+1}(I({k, k + 1}))`.

## Differences from the paper

**All results.** The dimension of the balls is written as `2t - 1` with `t ≥ 1`. In place of
antichains, the statements allow arbitrary finite sets `I` and `J` of tuples, except in
Notation 4.9, where the antichain is needed; the complexes depend only on the initial sets `𝓕(I)`
and `𝓕(J)`. The statements about balls and spheres assume that `I` is not empty, as the paper
implicitly does.

**Section 2.2, shellings.** In `isShellingOrder_iff_intersections` the dimension is at least one and
the intersection with the complex of the previous facets is nonempty. In dimension zero,
`IsShellingOrder` holds for every order of distinct points. That shellable complexes are
constructible is stated for nonempty complexes.

**Theorem 2.7.** The cited theorem is proved here, in the stronger form for combinatorial balls
(`TopComb.Squeezed.isCombinatorialBall_relativeBall`), from a shelling and the fact that every
ridge lies in at most two facets, as in Remark 4.15. Theorems 3.12 and 4.10 use this.

**Theorem 3.5.** The total order `<_{tot}` is a relation that is a strict total order on `𝓕(I)` and
extends `<_p` there; its values on other sets do not matter. The restriction faces of the order are
given in addition (see "Beyond the paper").

**Propositions 3.7 and 3.9 and Proposition-Definition 3.10.** The hypothesis `J ≺_p I` is not needed
and is omitted.

**Proposition 3.11.** The hypothesis `J ≺_p I` is assumed for all four parts; part (2) without it is
`W₂_eq`.

**Theorem 3.12.** `theorem_3_12_order` states the shelling order of the proof: the facets of
`U_2(J)` in the reverse of an order `<_{tot,RL}` of `S(J)`, followed by the facets of `S(I)` outside
`U_11(I, J)` in the order `<_{J,RL}`, in which the order `<_J` is formed with any total order that
extends `<_p`. There `J` is not empty. For empty `J` the sphere is `S(I)`, and `theorem_3_12`
contains this case.

**Definition 4.7.** The paper fixes a total order `<_{tot}` and applies the definition recursively
to balls `B'` of lower dimension, and leaves open which total order is used for `B'`. The formal
order takes a family of total orders, one for each list of the removed pairs (`IsTotalOrderFamily`),
so that Theorem 4.10 holds for all choices. Two instances are an arbitrary total order in every
dimension (`isTotalOrderFamily_const`) and the orders induced by the order on `𝓕^{[1,n]}_{2t}`, in
which `F'` and `G'` are compared like `F` and `G` (`isTotalOrderFamily_induced`).

**Theorem 4.10.** The set `I` is a subset of `𝓕^{[1,n]}_{2t}` for some `n`, since the total orders
are total orders of these sets. The statement contains that `<_B` is a strict total order on the
facets.

**Remark 4.15.** That a ball of dimension `2t - 1` is `k`-stacked is stated as in the definition of
stacked balls: all faces of dimension at most `2t - 1 - k - 1` belong to the boundary.

**Lemma A.1.** All printed hypotheses are in the statement. The hypotheses that `Δ_1` and `Δ_2` are
balls are not used; they are the arguments `_hΔ₁` and `_hΔ₂`.

**Lemmas B.1–B.4.** That a set `F_{[2j+1,2t]}` belongs to a complex `B(I', k) ∖ B(I'', k)` is stated
for its tuple, which belongs to the corresponding difference of sets of facets. In Lemmas B.2 and
B.3 the condition `j ≤ r` is stated as `G_{[1,2j]} = F_{[1,2j]}`. In Lemma B.4, `G` is a facet of
`B(I)`, and the set `B(J)` does not occur.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Restriction faces of the order `<_{tot,RL}` | `isRestrictionFace_sphereRestriction` | [`SqueezedSpheres.lean`](SqueezedShellings/SqueezedSpheres.lean) |
| Relative squeezed balls are combinatorial balls | `TopComb.Squeezed.isCombinatorialBall_relativeBall` | [`SqueezedComplexes/RelativeBalls.lean`](../../lib/TopComb/SqueezedComplexes/RelativeBalls.lean) |
| Relative squeezed spheres are combinatorial spheres | `TopComb.Squeezed.isCombinatorialSphere_boundary` | [`SqueezedComplexes/RelativeBalls.lean`](../../lib/TopComb/SqueezedComplexes/RelativeBalls.lean) |

The set `sphereRestriction (a, k)` in the first result is the restriction face of `F - a_i`,
`i = k + 1`. For odd `i`, where the paper refers to Lee's article, this description is not in the
paper. The library results are checked in
[`lib/Audit/SqueezedComplexes.lean`](../../lib/Audit/SqueezedComplexes.lean).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.SqueezedComplexes`: squeezed complexes in terms of tuples, the shelling orders
  (`IsInitialSet.isShellingOrder_ridge`, `isShellingOrder_facet`, `isShellingOrder_relativeSphere`)
  and the `h`-numbers (`hNumber_relativeBall_eq_zero`);
* `TopComb.Shelling.RestrictionFaces`, `TopComb.Shelling.PrefixReplacement` and
  `TopComb.Shelling.Reversal`: the restriction face criterion, the replacement of an initial segment
  (`IsShellingOrder.replace_prefix`) and the reversal of shellings (`IsShellingOrder.comp_rev`);
* `TopComb.LocalHomology.BallRidges` and `TopComb.Rigidity.Pseudomanifold`: ridges and links of
  triangulated balls (`isWeakPseudomanifold_of_homeomorph_closedBall`) and spheres
  (`isNormalPseudomanifold_of_homeomorph_sphere`);
* `TopComb.Polytope.Cyclic`: Gale's evenness condition (`gale_evenness`);
* `TopComb.Evasive.Decomposable`: constructible complexes (`IsShellable.isConstructible`).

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
SqueezedShellings/Definitions.lean        balls, spheres, squeezed complexes, L(F, j) and R(F, j)
SqueezedShellings/CyclicPolytopes.lean    Lemma 2.3 and the facets of the cyclic polytope
SqueezedShellings/Shellings.lean          Lemmas 2.2, A.1 and A.2
SqueezedShellings/Pushing.lean            the sets L(F, j) and R(F, j) for unions of pairs
SqueezedShellings/Ridges.lean             Proposition-Definitions 3.1 and 3.10, Proposition 3.11
SqueezedShellings/SqueezedSpheres.lean    Theorems 2.5, 3.4 and 3.5, Remark 3.3
SqueezedShellings/RelativeSpheres.lean    Theorems 2.7 and 3.12, Propositions 3.7 and 3.9
SqueezedShellings/Links.lean              the antichains I(M) and the complexes B(I, k)
SqueezedShellings/Translations.lean       Proposition 4.5 and Corollary 4.6
SqueezedShellings/BallOrder.lean          Definition 4.7 and Remark 4.8
SqueezedShellings/Tower.lean              Notation 4.9
SqueezedShellings/RestrictionFaces.lean   Propositions 4.13 and 4.14, Lemmas B.1–B.4
SqueezedShellings/RelativeBalls.lean      Theorems 2.4 and 4.10, Remark 4.15
Audit.lean                                statements and axiom checks
scripts/verify.sh                         verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
