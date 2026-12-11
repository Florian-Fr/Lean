# The admissible-prescribable conjecture

> P. V. M. Blagojević, F. Frick, N. Sadovek, *The admissible-prescribable conjecture*,
> [arXiv:2612.02152](https://arxiv.org/abs/2612.02152).

Every numbered theorem, lemma and corollary of the paper is formalized, including three results
the paper quotes from the literature, in the form the paper uses: Lemma 6.2
(Avvakumov–Mabillard–Skopenkov–Wagner), Theorem 9.1 (Pór) and Lemma 9.6 (Dold). The literature
results the paper cites, such as the theorems of Özaydin, Volovikov, Avvakumov–Karasev–Skopenkov
and Pór, the surgery and Whitney lemmas of Avvakumov–Mabillard–Skopenkov–Wagner, and the case of
Skopenkov's theorem used in codimension at least 3, are all proved, in the forms the paper uses
(see "Dependencies"). Problem 9.3, the general statement of Lemma 6.2 and the second half of
Theorem 9.1 are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`AdmissiblePrescribable.Final`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2 (i) | `theorem_1_2_i` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.2 (ii.a) | `theorem_1_2_ii_a`, `theorem_1_2_ii_a_eq`, `theorem_1_2_ii_a_dhat` | [`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean), [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.2 (ii.b) | `theorem_1_2_ii_b` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_bk` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.4 (a) | `theorem_1_4_a`, `theorem_1_4_a_eq`, `theorem_1_4_a_dhat` | [`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean), [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.4 (b) | `theorem_1_4_b` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.4, explicit counterexamples | `counterexample_3_8`, `counterexample_3_20`, `counterexample_6_18`, `not_topAPConjecture_3_8`, `not_topAPConjecture_3_20`, `not_topAPConjecture_6_18` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.5 (= Theorem 3.1) | `theorem_1_5` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.6 (a) | `theorem_1_6_a`, `theorem_1_6_a_eq` | [`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean), [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.6 (b) | `theorem_1_6_b` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 1.8 (= Theorem 9.2) | `theorem_1_8`, `theorem_9_2`, `theorem_9_2_admissible` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Lemma 2.3 | `TopComb.exists_srMap_Sigma_of_Pi` | [`Spaces/JoinLift.lean`](../../lib/TopComb/Spaces/JoinLift.lean) |
| Lemma 3.4 | `AdmissiblePrescribable.exists_srMap_caseA` | [`OnlyIf/CaseA.lean`](AdmissiblePrescribable/OnlyIf/CaseA.lean) |
| Theorem 4.1 | `theorem_4_1` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 4.2 | `theorem_4_2` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 4.3, "only if" | `theorem_4_3_onlyIf` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 4.3, "if" | `theorem_4_3`, `mwInput`, `theorem_4_3_eq` | [`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean), [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Lemma 5.1, Corollary 5.2 | `lemma_5_1`, `corollary_5_2` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 6.1 | `theorem_6_1_stmt`, `theorem_6_1` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Lemma 6.2 (Avvakumov–Mabillard–Skopenkov–Wagner, cited) | `TopComb.surgeryCone`, `TopComb.whitneyCone` | [`PLTop/Surgery/SAsm.lean`](../../lib/TopComb/PLTop/Surgery/SAsm.lean), [`PLTop/Whitney/Proof.lean`](../../lib/TopComb/PLTop/Whitney/Proof.lean) |
| Theorems 7.1, 7.2 | `theorem_7_1`, `theorem_7_2`, `theorem_7_2_of_not_isPrimePow` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 8.1, Lemma 8.2, Corollary 8.3 | `theorem_8_1`, `lemma_8_2`, `corollary_8_3` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 8.4 | `theorem_8_4`, `theorem_8_4_unbalanced` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Theorem 9.1 (Pór, cited) | `TopComb.porInput` | [`Por/Main.lean`](../../lib/TopComb/Por/Main.lean) |
| Theorems 9.4, 9.5 | `theorem_9_4`, `theorem_9_5` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Lemma 9.6 (Dold, cited) | `TopComb.lemma_9_6_cyclic` | [`Prime/Ozaydin.lean`](../../lib/TopComb/Prime/Ozaydin.lean) |
| Theorems 9.7, 9.8 | `theorem_9_7`, `theorem_9_8` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) |
| Skopenkov's Theorem 4.1 (cited) | `TopComb.mwPosInput`, `AdmissiblePrescribable.MWPos.mwInput_all` | [`MW/Main/LMLFinal.lean`](../../lib/TopComb/MW/Main/LMLFinal.lean), [`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean) |

**Not formalized:** Problem 9.3, an open problem. The general statement of Lemma 6.2, of which
the two forms Theorem 6.1 uses are proved, and the second half of Theorem 9.1 (Pór), which the
paper does not use (see "Differences from the paper").

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `𝔖_r`-action on tuples, `𝔖_r`-maps | `TopComb.tupAct`, `TopComb.IsSrMap` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| `W_r^{⊕d}`, its unit sphere, supports | `TopComb.W`, `TopComb.SW`, `TopComb.supp` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| simplex `Δ_N`, deleted product, deleted join | `TopComb.Simplex`, `TopComb.X`, `TopComb.J` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| cones, joins, realizations, `k₁` | `TopComb.Cone`, `TopComb.Join`, `TopComb.Realization`, `TopComb.k1` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| inputs of Özaydin and Avvakumov–Karasev–Skopenkov | `TopComb.OzaydinInput`, `TopComb.AKSInput` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| objects of Theorem 1.3, model of `hocolim(G)` | `AdmissiblePrescribable.Q`, `AdmissiblePrescribable.Y`, `AdmissiblePrescribable.Hocolim`, `AdmissiblePrescribable.hAct`, `AdmissiblePrescribable.cellDim` | [`Statement.lean`](AdmissiblePrescribable/Statement.lean) |
| Bousfield–Kan model of `hocolim(G)` | `AdmissiblePrescribable.HocolimG` | [`Spaces/BKModel.lean`](AdmissiblePrescribable/Spaces/BKModel.lean) |
| simplicial complexes, `Π`, `Σ` | `TopComb.Cx`, `TopComb.PiK`, `TopComb.SigmaK` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| prescribability, admissible and balanced tuples | `TopComb.TopPrescribable`, `TopComb.AffPrescribable`, `TopComb.Admissible`, `TopComb.Balanced` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| AP-conjectures | `TopComb.TopAPConjecture`, `TopComb.AffAPConjecture` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| `d̂` | `TopComb.dhat` | [`Combinatorics/Tuple.lean`](../../lib/TopComb/Combinatorics/Tuple.lean) |
| inputs of Skopenkov's theorem, coincidence-free maps | `TopComb.MWPosInput`, `TopComb.MWInput`, `TopComb.NoCoincidence` | [`Prescribable/Inputs.lean`](../../lib/TopComb/Prescribable/Inputs.lean) |
| symmetric multiple chessboard complex | `TopComb.sigmaCx` | [`Spaces/Chessboard.lean`](../../lib/TopComb/Spaces/Chessboard.lean) |
| PL cells | `TopComb.IsCell`, `TopComb.IsPiCell` | [`PL/Cochain.lean`](../../lib/TopComb/PL/Cochain.lean) |
| general position, local signs, intersection cochain | `TopComb.IsGP`, `TopComb.localSign`, `TopComb.phi` | [`PL/Intersection.lean`](../../lib/TopComb/PL/Intersection.lean) |
| strong general position | `TopComb.IsStrongGP` | [`PL/StrongGP.lean`](../../lib/TopComb/PL/StrongGP.lean) |
| finger moves, global disjunction | `TopComb.FingerMove`, `TopComb.GlobalDisjunction`, `TopComb.GlobalDisjunctionStmt` | [`PL/Moves.lean`](../../lib/TopComb/PL/Moves.lean), [`PLTop/Disjunction.lean`](../../lib/TopComb/PLTop/Disjunction.lean) |

**Trusted surface.** [`Statement.lean`](AdmissiblePrescribable/Statement.lean) and the library's
[`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) are together the trusted surface of
Theorem 1.3: the library file has the general definitions, `Statement.lean` the objects of
Theorem 1.3.

**PL topology.** The definitions of `PL/` and `PLTop/` of the library are used by the
codimension-2 results.

**Homotopy colimit.** `hocolim(G)` of Theorem 1.3 is a concrete join model in a
finite-dimensional real vector space (`Hocolim`), and `theorem_1_3` is stated for it. Theorem 1.3
is also stated for the paper's Bousfield–Kan model `HocolimG` (`theorem_1_3_bk`), which is proved
`𝔖_r`-homeomorphic to it (`HocolimG.homeomorph`). [`docs/blueprint.md`](docs/blueprint.md) is the
mathematical blueprint of Theorem 1.3 that the Lean proof follows; comments in the code cite it
as "Blueprint".

## Differences from the paper

**Simplicial complexes.** They are subcomplexes of a simplex `Δ_N` (`Cx N`), so they are finite,
as the paper implicitly does. Finiteness matters in Theorem 7.2: a disjoint union of more than
continuum many `d_r`-simplices has no map to `ℝ^d` without `r`-fold coincidences. This convention is
confirmed by the author.

**Theorems 1.2 (ii.a) and 1.4 (a).** The case where `d̂` is not admissible
(`theorem_1_2_ii_a_dhat`, `theorem_1_4_a_dhat`) holds without the range hypothesis
`2 ≤ dᵢ ≤ (rd−3)/(r+1)`. It follows from Theorem C (see "Beyond the paper").

**Theorem 3.1.** `theorem_1_5` holds for tuples in any order, with
`d̂ᵢ = min(dᵢ, minⱼ dⱼ + 1)`, and without `d ≥ 2`.

**Theorem 4.2.** `theorem_4_2` assumes only `∑ d̂ᵢ < (r−1)d`, without the range hypothesis and
without admissibility. It also follows from Theorem C.

**Theorem 4.3.** The "only if" part (`theorem_4_3_onlyIf`) has no dimension hypotheses.

**Theorem 6.1.** `theorem_6_1_stmt` holds without the hypothesis `⌊d/2⌋ ≤ d₁`. The formalization
reads "general position PL-map" as `IsGP` together with `IsStrongGP`, which asks that every set
of multiple points have the expected dimension. `IsGP` alone constrains only the `r`-fold
coincidences on cells and would not suffice for the statement; the docstring of
`GlobalDisjunctionStmt` (`PLTop/Disjunction.lean` of the library) gives an example. This
convention is confirmed by the author.

**Lemma 6.2.** It is proved in the two forms that the proof of Theorem 6.1 uses
(`TopComb.surgeryCone`, `TopComb.whitneyCone`), with hypotheses that hold there. The general
statement of Avvakumov–Mabillard–Skopenkov–Wagner is not formalized. This version is confirmed by
the author.

**Theorem 8.4.** It holds for every unbalanced tuple with `∑ dᵢ = (r−1)d` and `r` a prime power
(`theorem_8_4_unbalanced`), without the hypotheses `⌊d/2⌋ ≤ dᵢ ≤ d−2` and `d_r ≥ 3`.

**Theorem 9.1.** The first half of Pór's theorem says that every colorful partition occurs in
every sufficiently long sequence of generic points. `TopComb.PorInput` states the consequence that
Theorem 9.2 uses: for every colorful partition there is a length `M` such that the sequences of
`M` points in which it occurs are dense. `TopComb.porInput` proves it for all `r` and `d`. The
second half is not used and not formalized. This version is confirmed by the author.

**Lemma 9.6.** `TopComb.lemma_9_6_cyclic` is Dold's theorem in the case the paper uses: `ℤ/p`
acting on `[p]^{*(n+1)}` with `(p−1)d ≤ n`, and `V = W_p^{⊕d}`. This version is confirmed by the
author.

**Skopenkov's Theorem 4.1.** Only the case the paper uses is formalized: `TopComb.MWPosInput r d`
is the case `∑ dᵢ > (r−1)d` of Skopenkov's Theorem 4.1
([arXiv:1704.00143v5](https://arxiv.org/abs/1704.00143)), with `E₀ = ∅` and
`E₁ = Π_r^{d₁,…,d_r}(K)`, applied to `sk_k(K)` for `k = max dᵢ`. `TopComb.mwPosInput` proves it
for all `r` and `d` ([`MW/Main/LMLFinal.lean`](../../lib/TopComb/MW/Main/LMLFinal.lean)). This
version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem C: coincidence-free maps when `∑ d̂ᵢ < (r-1)d` | `theorem_C` | [`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean), [`Results/TheoremC.lean`](AdmissiblePrescribable/Results/TheoremC.lean) |
| `MWPosInput 2 d` for every `d`, by a separate proof | `TopComb.MW.mwPosInput_two` | [`MW/Main/Unknotting.lean`](../../lib/TopComb/MW/Main/Unknotting.lean) |
| `MWInput` through the paper's split (`Final.mwInput_of_mwPosInput`) | `AdmissiblePrescribable.MWPos.mwInput_two`, `AdmissiblePrescribable.MWPos.mwInput_all_of_lml`, `AdmissiblePrescribable.MWPos.mwInput_all_of_open` | [`MWPos/Final.lean`](AdmissiblePrescribable/MWPos/Final.lean) |

Theorem C says: if `∑ d̂ᵢ < (r-1)d`, then there is a continuous map `Δ_N → ℝ^d` with no `r`-fold
coincidence on pairwise disjoint faces of dimensions `d₁, …, d_r`.

The forms `theorem_1_2_ii_a_eq`, `theorem_1_4_a_eq`, `theorem_1_6_a_eq` and `theorem_4_3_eq` prove
the cases `∑ dᵢ = (r-1)d` from the paper's Theorem 6.1, without Skopenkov's theorem.
[`Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean) states the general forms with
`MWPosInput r d` as a hypothesis (`theorem_4_3_of_mwPosInput`, `theorem_1_6_a_of_mwPosInput`,
`theorem_1_4_a_of_mwPosInput`, `theorem_1_2_ii_a_of_mwPosInput`, `mwInput_of_mwPosInput`), and
[`MWPos/LMLFinal.lean`](AdmissiblePrescribable/MWPos/LMLFinal.lean) discharges it with
`TopComb.mwPosInput`. The two are separate modules because a module importing both
`Results/Final.lean` and the library's proof of `MWPosInput` would exceed the memory-map limit of a
default Linux system when its proofs are replayed by `leanchecker`.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the shared library `TopComb` (namespace `TopComb`) for the general part of the formalization:
  equivariant topology, PL topology, obstruction theory and the literature results. By topic:
  `Basic/`, `Spaces/`, `Decomp/`, `Prescribable/`, `Combinatorics/` for the actions, spaces, the
  superlevel decomposition, the constraint map and prescribability; `Prime/`, `Volovikov/`,
  `AKS/`, `Cyclic/` for Dold, Özaydin, Volovikov and AKS; `Por/`, `LinAlg/` for Pór and
  Perles–Sigron; `PL/`, `PLTop/`, `PLApprox/`, `CoreLemma/`, `PLGen/`, `RelCore/`, `RegNbhd/` for
  the PL topology of Lemma 5.1, Theorem 6.1 and Lemma 6.2; `MW/` for Skopenkov's theorem
  (`MWPosInput`); `Obstruction/`, `DiffCochain/` for tom Dieck's obstruction theory. This package
  holds the paper's own results and the model of `hocolim(G)` of Theorem 1.3;
* from the library, Özaydin's theorem for prime powers, via Volovikov's theorem: `ozaydinInput`,
  `Volovikov.volovikovInput` (namespace `TopComb`, as in the following items);
* Avvakumov–Karasev–Skopenkov, Theorem 2.2 (`r` not a prime power): `AKS.aksInput`;
* Özaydin's `ℤ/r`-map for composite `r`: `ozaydinCyclicInput`;
* Pór's theorem (the occurrence direction): `porInput`;
* Perles–Sigron strong general position: `perlesSigronInput`;
* tom Dieck, obstruction theory (II.3.10) and difference cochains (II.3.14): `obstructionInput`,
  `differenceCochainInput`;
* PL approximation in strong general position: `plApproxInput`, from a Core Lemma,
  `transverseInput`, via Brakensiek–Gopi–Makam;
* Avvakumov–Mabillard–Skopenkov–Wagner, Lemma 2.1 (a), (b) (= Lemma 6.2): `surgeryCone`,
  `whitneyCone`, in the forms Theorem 6.1 uses;
* Rourke–Sanderson, regular neighbourhoods and relative general position: `regNbhdConeInput`,
  `gpExtendInput`, `gpApproxRelInput`, for the polyhedra that occur;
* Skopenkov, Theorem 4.1, case `∑ dᵢ > (r-1)d`: `mwPosInput`;
* TauCeti for PL maps, triangulations, singular and local homology; the revisions pinned in the
  library's `lakefile.toml` are those used by `google-deepmind/formal-papers`;
* PaperLib modules vendored in the library (`../../lib/Vendor/PaperLib`), copied unmodified from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) under the
  Apache License 2.0 (`Vendor/PaperLib/LICENSE`; provenance and commits in
  `Vendor/PaperLib/NOTICE`). This formalization uses Dold's theorem (simplicial form),
  indexed-join connectivity, Bárány's colorful Carathéodory theorem, Kozlov's theorem on shellable
  complexes and the connectivity of sphere bouquets (commit `e40841e3`), and Brouwer degree,
  sphere degree and the Hopf classification theorem (commit `b2c4f738`).

An earlier release of this formalization that does not use the library is commit `0a85d7b` of
[Florian-Fr/Lean](https://github.com/Florian-Fr/Lean).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. [`Audit.lean`](Audit.lean) also guards
the main intermediate results of the paper and, at its end, the modules in `MWPos/`.
`../../lib/scripts/verify.sh` replays the library's modules, including the vendored ones, and its
`Audit/` files check the axioms of the literature results and the other main results of the
library, those of Skopenkov's theorem in `lib/Audit/LML.lean` and `lib/Audit/MW.lean`
(`../../scripts/verify-all.sh` runs both scripts). Without `fetch-cache.sh`,
Lake compiles the needed part of TauCeti (about 700 modules) from source, which takes hours.

## Layout

```
AdmissiblePrescribable/      about 8,900 lines of Lean in 43 files
  Statement.lean, Main.lean  Theorem 1.3: definitions and statement
  Combinatorics/Poset.lean   §3 of the blueprint: the poset Q and the dimension of 𝓗
  Spaces/                    Model.lean: the actions, Y and the model 𝓗 = X * Y of hocolim(G);
                             BKModel.lean, Hocolim.lean, ClassicalJoin.lean: the Bousfield–Kan
                             model and its homeomorphism to 𝓗
  Decomp/                    the staircase and order-statistic decompositions (§4)
  OnlyIf/, If/               Theorem 1.3: Lemma 3.4 and the "only if" part; the "if" part
  Results/                   the paper's results; Final.lean holds the final forms, the other
                             files intermediate forms, some with hypotheses proved elsewhere in
                             the formalization; their docstrings point to the final forms
  MWPos/                     the general codimension-3 forms from the library's proof of
                             MWPosInput (namespace AdmissiblePrescribable.MWPos):
                             LMLFinal.lean: the final forms; Final.lean: MWInput through the
                             paper's split; Global.lean, GlobalEndpoints.lean: Theorems 1.2 (ii.a),
                             1.4 (a), 1.6 (a), 4.2, 4.3 from the interface statements of the
                             globalization (TopComb.MW.LocalInputs); Results.lean: aliases of the
                             Results/ endpoints used by these modules and by papers/1502.00947
Audit.lean                   statements and axiom checks
docs/                        blueprint of Theorem 1.3; note on the routes that differ from the paper
scripts/verify.sh            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The vendored PaperLib modules in
the library keep their own license and notice (`../../lib/Vendor/PaperLib/`). The Lean code was
written by AI coding agents under the direction of Florian Frick. Its correctness is checked by
machine (build, axiom audit, kernel replay); the correspondence of the Lean statements with the
paper is described above.
