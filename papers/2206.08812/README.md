# Vietoris thickenings and complexes have isomorphic homotopy groups

> H. Adams, F. Frick, Ž. Virk, *Vietoris thickenings and complexes have isomorphic homotopy
> groups*, [arXiv:2206.08812](https://arxiv.org/abs/2206.08812).

The formalization covers all numbered results of Sections 2–5 and Theorems 1 and 2: the Vietoris
complex and thickening, the descriptions of Vietoris–Rips and Čech complexes as Vietoris complexes,
Lemmas 2.1 and 2.2, the cover `M_𝒰` of Section 3, Definitions 4.1 and 4.2, Lemma 4.3, Proposition
4.4, Lemmas 5.1 and 5.2, and Theorems 1 and 2. The statement of Proposition 4.4 on `n`-skeleta is
proved under the printed bound on `p` for a suitable choice of the radii in the construction of
`M̃_U`, and for every choice under a stronger bound (see "Differences from the paper"). The results
that are not formalized are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`VietorisThickening`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Section 2, Vietoris–Rips complex as Vietoris complex | `vietorisComplex_ripsCover`, `uniformlyBounded_ripsCover` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| Section 2, Čech complex as Vietoris complex and nerve | `vietorisComplex_ballCover`, `nerve_ballCover`, `uniformlyBounded_ballCover` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| Lemma 2.1 | `lemma_2_1` | [`Coupling.lean`](VietorisThickening/Coupling.lean) |
| Lemma 2.2 | `lemma_2_2` | [`Coupling.lean`](VietorisThickening/Coupling.lean) |
| Section 3, `M_Y` is contractible | `contractibleSpace_M` | [`GoodCover.lean`](VietorisThickening/GoodCover.lean) |
| Section 3, `M_𝒰` is a good cover | `iUnion_mCover`, `iInter_mCover`, `contractibleSpace_iInter_mCover`, `nerve_mCover` | [`GoodCover.lean`](VietorisThickening/GoodCover.lean) |
| Section 3, footnote, `M_U` need not be open | `not_isOpen_mCover` | [`GoodCover.lean`](VietorisThickening/GoodCover.lean) |
| Lemma 4.3 | `lemma_4_3` | [`Pumping.lean`](VietorisThickening/Pumping.lean) |
| Proposition 4.4 | `proposition_4_4`, `proposition_4_4_exists`, `proposition_4_4_nerve` | [`OpenCover.lean`](VietorisThickening/OpenCover.lean) |
| Lemma 5.1 | `lemma_5_1`, `lemma_5_1_mulEquiv` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |
| Lemma 5.2 | `lemma_5_2` | [`Separable.lean`](VietorisThickening/Separable.lean) |
| Theorem 1 | `theorem_1` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |
| Theorem 1, Vietoris–Rips and Čech forms | `theorem_1_vietorisRips`, `theorem_1_cech` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |
| Theorem 2 | `theorem_2` | [`LocallyContractible.lean`](VietorisThickening/LocallyContractible.lean) |

**Not formalized:** Remark 6.1, which explains a figure; Questions 7.1–7.6, which are open
questions. The first parts of Questions 7.1 and 7.2 follow from the weak homotopy equivalence
`isWeakHomotopyEquivalence_toThickening` (see "Beyond the paper"); Question 7.5 is answered in the
cited work of Gillespie, as the paper notes.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Vietoris complex `𝒱(𝒰)` | `vietorisComplex` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| Vietoris thickening `𝒱^m(𝒰)` | `Thickening` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| uniformly bounded cover | `UniformlyBounded` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| laws supported in `Y`, `M_Y` | `M` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| mass `μ(Y)` of a set | `FiniteProbability.mass` | [`Basic.lean`](VietorisThickening/Basic.lean) |
| partial coupling | `FiniteProbability.PartialCoupling` | [`Coupling.lean`](VietorisThickening/Coupling.lean) |
| the cover `M_𝒰` | `mCover` | [`GoodCover.lean`](VietorisThickening/GoodCover.lean) |
| Definition 4.1, mass concentration `MCP(p, U)` | `MCP` | [`Pumping.lean`](VietorisThickening/Pumping.lean) |
| Definition 4.2, `U`-pumping convexity | `PumpingConvex` | [`Pumping.lean`](VietorisThickening/Pumping.lean) |
| pump along `φ` | `FiniteProbability.pump` | [`Pumping.lean`](VietorisThickening/Pumping.lean) |
| admissible radii `r_μ` for `M̃_U` | `IsAdmissibleRadius`, `tildeRadius` | [`OpenCover.lean`](VietorisThickening/OpenCover.lean) |
| the sets `M̃_U` | `mTilde`, `mTildeCover`, `mTildeOpen` | [`OpenCover.lean`](VietorisThickening/OpenCover.lean) |
| isomorphic homotopy groups | `HomotopyGroupsIso` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |

**Vietoris thickening.** `Thickening U hU` is the metric thickening `TopComb.ComplexThickening` of
`vietorisComplex U hU`: the finitely supported probability laws on `X` whose support is a face,
with the first Wasserstein metric of `TopComb.FiniteProbability`. A cover is a family
`U : ι → Set X` with `⋃ i, U i = univ`. Uniform boundedness is a common bound on the distances
within the sets.

**The sets `M̃_U`.** `mTildeStage` is the paper's increasing sequence of sets of laws, alternately
thickened by balls `B(μ; r_μ)` and closed under pumping into `U`; `mTilde` is its union, and
`mTildeOpen` the corresponding subset of the Vietoris thickening. The radii are a parameter: a
choice is admissible for `p` (`IsAdmissibleRadius`) if `0 < r_μ < (μ(U) − p) d(supp μ ∩ U, X ∖ U)`
whenever `μ(U) > p`, the distance being the infimum over `supp μ ∩ U` and `X ∖ U`; `tildeRadius`
is one admissible choice. The radius of a law is the same at every stage, as the notation `r_μ`
suggests. The family structure used in Proposition 4.4 is `IsPumpingFamily`.

**Isomorphic homotopy groups.** `HomotopyGroupsIso Y Y'` is the paper's notion: a bijection `e`
between the path components of `Y` and `Y'` such that `π_k(Y, y) ≅ π_k(Y', y')` as groups for every
`k ≥ 1` whenever `e` maps the component of `y` to that of `y'`. The weak realization `|K|` of a
complex is TauCeti's `AbstractSimplicialComplex.Realization`. The `n`-skeleton of a nerve consists
of its faces of dimension at most `n`, the faces `s` with `s.card ≤ n + 1`.

**Local contractibility.** `theorem_2` states local contractibility in the form the proof gives:
for every law `μ` and every `s > 0` there is `0 < s' < s/2` such that the inclusion
`B(μ; s') → B(μ; s)` is nullhomotopic. This convention is confirmed by the author.

**Vietoris–Rips and Čech forms.** `theorem_1_vietorisRips` and `theorem_1_cech` assume `r > 0`, as
the definitions in Section 2 do; for `r = 0` both sides are empty. This convention is confirmed by
the author.

## Differences from the paper

**Lemma 4.3.** The paper assumes `0 < p < 1` and `U` open. `lemma_4_3` assumes only `p ≥ 0` and
does not need `U` open; the distances within `U` are bounded, as the finite diameter in the paper
requires.

**Proposition 4.4.** The paper assumes `n ≥ 2`, `1 − 1/n < p < 1` and a uniformly bounded cover,
builds `M̃_U` with radii `r_μ` as above, and states that the cover `(M̃_{U i})` is open and good
up to level `n` and that the `n`-skeleta of the nerves of `(M̃_{U i})` and `𝒰`, their faces of
dimension at most `n`, coincide. The Lean statements hold for every `n ≥ 1` and every admissible
choice of radii, and assume only that each set of the cover is bounded. With the printed bound
`1 − 1/n < p`, `proposition_4_4` states that the cover is open and good up to level `n` and that
the two nerves have the same faces of dimension at most `n − 1`, the intersections of at most `n`
sets; this is the range of the mass bound `μ(U₁ ∩ ⋯ ∩ U_k) > 1 − k(1 − p)` in the paper's proof.
`proposition_4_4_nerve` assumes `1 − 1/(n + 1) < p < 1`, under which the mass bound covers
`n + 1` sets, and states that the `n`-skeleta coincide for every admissible choice of radii. This
version is confirmed by the author. Under the printed bound, the statement on the faces of
dimension `n` is read as holding for a suitable choice of the radii: `proposition_4_4_exists`
gives admissible radii for which, in addition, the `n`-skeleta coincide. There are radii
admissible for both `p` and some `p' > 1 − 1/(n + 1)` (an admissible choice for `p'` on the laws
with `μ(U) > p'`, and for `p` on the others), and with them `proposition_4_4_nerve` applies at
`p'`. For other admissible choices the faces of dimension `n` can differ. For instance, cover
the three-point space `{a, b, c}` with the discrete metric by `{a, c}`, `{a, b}`, `{b, c}` and the
whole space, and take `n = 2` and `1/2 < p < 2/3`: for a suitable choice of the radii, the uniform
law on `{a, b, c}` lies in the sets `M̃_U` of the first three sets, which have no common point.
This reading is confirmed by the author.

**Lemma 5.1.** The paper states Lemma 5.1 for `n ≥ 2` and a uniformly bounded open cover of a
separable metric space. The Lean statements (`lemma_5_1`, and `lemma_5_1_mulEquiv` for the group
structure) hold for every `n ≥ 1` and every admissible choice of radii, and assume neither
separability nor uniform boundedness: the sets of the cover are nonempty, bounded and open. For
`0 ≤ k ≤ n − 1`, as printed, they give a bijection between `π_k(𝒱^m(𝒰), μ)` and `π_k` of the
realization of the nerve of the sets `M̃_{U i}` at the vertex of any `M̃_{U i}` containing `μ`, a
group isomorphism for `k ≥ 1`. The space `X` and the index type of the cover are in one universe,
which includes the paper's setting of a cover indexed by its members. The formal proof uses a
different argument in place of Nagórko's carrier theorem, which needs neither separability nor
local contractibility: Hatcher's homotopy colimit, cut down to at most `n` sets of the cover at each point
(`TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp`, `Nerve/LevelNSharp.lean`).

**Theorem 1.** The paper assumes that `X` is separable. The Lean statement (`theorem_1`) has no
separability hypothesis. The formal proof uses a different argument, which needs neither Lemma 5.1
nor Lemma 5.2: it shows that the barycentric map `|𝒱(𝒰)| → 𝒱^m(𝒰)` is a weak homotopy
equivalence (`isWeakHomotopyEquivalence_toThickening`). This version is confirmed by the author.
For Vietoris–Rips complexes of arbitrary metric spaces, the weak homotopy equivalence is a theorem of
P. Gillespie, *Vietoris thickenings and complexes are weakly homotopy equivalent*,
[arXiv:2303.01019](https://arxiv.org/abs/2303.01019).

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| the sets `{μ(U i) > p}` satisfy Proposition 4.4 | `isPumpingFamily_massGt` | [`OpenCover.lean`](VietorisThickening/OpenCover.lean) |
| finitely supported laws on a separable space | `separableSpace_finiteProbability` | [`Separable.lean`](VietorisThickening/Separable.lean) |
| the barycentric map is a weak homotopy equivalence (Questions 7.1, 7.2) | `isWeakHomotopyEquivalence_toThickening` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |
| Theorem 1 for every cover by bounded open sets | `homotopyGroupsIso_of_eq_vietorisComplex` | [`WeakEquivalence.lean`](VietorisThickening/WeakEquivalence.lean) |
| Virk ([Theorem 3.9](https://arxiv.org/abs/1906.04028)). If the nonempty finite sets contained in a member of the cover are exactly the sets of diameter less than `r`, the nerve is homotopy equivalent to the strict Rips complex. The closed inequalities give the closed Rips version. The support variants discard empty members. | `virk_theorem_3_9_lt_support`, `virk_theorem_3_9_le_support` | [`RipsNerve.lean`](VietorisThickening/RipsNerve.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/MetricThickening/`: finitely supported probability laws with the first Wasserstein
  metric, couplings and their costs (`TopComb.FiniteProbability.Coupling`, `wasserstein1`,
  `exists_cost_lt`), integration of functions (`TopComb.FiniteProbability.linearExt`), convex
  combinations (`TopComb.FiniteProbability.mix`, `dist_mix_le_abs_sub`, `continuous_mix`), laws
  on few atoms (`TopComb.FiniteProbability.simplexLaw`) and metric thickenings of simplicial
  complexes with the Vietoris–Rips and Čech complexes (`TopComb.ComplexThickening`,
  `vietorisRipsLtComplex`, `cechLtComplex`), and the barycentric map from the weak realization
  (`TopComb.ComplexThickening.toThickening`, `ofRealization_bijective`);
* `TopComb/Nerve/`: Hatcher's homotopy colimit of a cover and its levels
  (`TopComb.Nerve.exists_homotopyEquiv_stage`), and the comparison of homotopy groups through a
  level of the nerve (`TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp`,
  `bijective_homotopyGroupMap_of_levelN`);
* TauCeti: weak realizations of simplicial complexes, the connectivity of skeleta of CW complexes,
  homotopy groups, base point change and weak homotopy equivalences;
* vendored code: `PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex` (the nerve of a
  cover, `AbstractSimplicialComplex.nerve`), copied verbatim from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also replays the library modules
`TopComb.Nerve.HomotopyNerveMap`, `TopComb.Nerve.LevelN` and `TopComb.Nerve.LevelNSharp`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
VietorisThickening.lean                       root module; imports the files below
VietorisThickening/Basic.lean                 Vietoris complexes and thickenings, masses, Section 2
VietorisThickening/Coupling.lean              Lemmas 2.1, 2.2
VietorisThickening/GoodCover.lean             the cover M_𝒰 of Section 3
VietorisThickening/Pumping.lean               Definitions 4.1, 4.2, Lemma 4.3
VietorisThickening/OpenCover.lean             the sets M̃_U, Proposition 4.4
VietorisThickening/Separable.lean             Lemma 5.2
VietorisThickening/LocallyContractible.lean   Theorem 2
VietorisThickening/WeakEquivalence.lean       Lemma 5.1, Theorem 1
Audit.lean                                    statements and axiom checks
scripts/verify.sh                             verification of this package
VietorisThickening/RipsNerve.lean               Rips complexes as nerves
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
