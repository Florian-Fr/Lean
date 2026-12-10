# The admissible-prescribable conjecture in Lean

A Lean 4 / Mathlib formalization of

> P. V. M. Blagojević, F. Frick, N. Sadovek, *The admissible-prescribable conjecture*,
> [arXiv:2612.02152](https://arxiv.org/abs/2612.02152).

Every numbered theorem, lemma and corollary of the paper is formalized. Three of them are results
the paper quotes from the literature, and these are formalized in the form the paper uses:
Lemma 6.2 (Avvakumov–Mabillard–Skopenkov–Wagner), Theorem 9.1 (Pór) and Lemma 9.6 (Dold).
Problem 9.3, an open problem, is not formalized. All proofs are complete: there is no `sorry`, and
every result depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

One result from the literature is not formalized: a case of a theorem of Skopenkov. It is a
hypothesis of four results in codimension at least 3 (see below). The literature results the
paper cites, such as the theorems of Özaydin, Volovikov, Avvakumov–Karasev–Skopenkov and Pór,
and the surgery and Whitney lemmas of Avvakumov–Mabillard–Skopenkov–Wagner, are all proved here
in the forms the paper uses.

The final form of every result is in
[`AdmissiblePrescribable/Results/Final.lean`](AdmissiblePrescribable/Results/Final.lean), in the
namespace `AdmissiblePrescribable.Final`. [`formalization.yaml`](formalization.yaml) records the
same information in machine-readable form.

## What is proved unconditionally, and what is conditional

*Unconditional* means that the Lean theorem has exactly the hypotheses of the paper's statement
(sometimes fewer). *Conditional* means that it also takes `MWPosInput r d` as a hypothesis.

| Paper | Lean (`Final.`) | Status |
| --- | --- | --- |
| Theorem 1.2 (i) | `theorem_1_2_i` | unconditional |
| Theorem 1.2 (ii.a) | `theorem_1_2_ii_a` | conditional on `MWPosInput` |
| | `theorem_1_2_ii_a_eq` (case `∑ dᵢ = (r-1)d`), `theorem_1_2_ii_a_dhat` (case `d̂` not admissible) | unconditional |
| Theorem 1.2 (ii.b) | `theorem_1_2_ii_b` | unconditional |
| Theorem 1.3 | `theorem_1_3` (join model of `hocolim(G)`), `theorem_1_3_bk` (the paper's Bousfield–Kan model) | unconditional |
| Theorem 1.4 (a) | `theorem_1_4_a` | conditional on `MWPosInput` |
| | `theorem_1_4_a_eq` (case `∑ dᵢ = (r-1)d`), `theorem_1_4_a_dhat` (case `d̂` not admissible) | unconditional |
| Theorem 1.4 (b) | `theorem_1_4_b` | unconditional |
| Counterexamples `(4,6,6)` in `ℝ^8`, `(12,14,14)` in `ℝ^20`, `(15,…,15)` in `ℝ^18` | `counterexample_3_8`, `counterexample_3_20`, `counterexample_6_18`, `not_topAPConjecture_*` | unconditional |
| Theorem 1.5 = 3.1 | `theorem_1_5` | unconditional |
| Theorem 1.6 (a) | `theorem_1_6_a` | conditional on `MWPosInput` |
| | `theorem_1_6_a_eq` (case `∑ dᵢ = (r-1)d`) | unconditional |
| Theorem 1.6 (b) | `theorem_1_6_b` | unconditional |
| Theorem 1.8 = 9.2 | `theorem_1_8`, `theorem_9_2`, `theorem_9_2_admissible` | unconditional |
| Lemma 2.3 | `AdmissiblePrescribable.exists_srMap_Sigma_of_Pi` | unconditional |
| Lemma 3.4 | `AdmissiblePrescribable.exists_srMap_caseA` | unconditional |
| Theorem 4.1 | `theorem_4_1` | unconditional |
| Theorem 4.2 | `theorem_4_2` | unconditional, without the range hypothesis |
| Theorem 4.3, "only if" | `theorem_4_3_onlyIf` | unconditional, without dimension hypotheses |
| Theorem 4.3, "if" | `theorem_4_3`, `mwInput` | conditional on `MWPosInput` |
| | `theorem_4_3_eq` (case `∑ dᵢ = (r-1)d`) | unconditional |
| Lemma 5.1, Corollary 5.2 | `lemma_5_1`, `corollary_5_2` | unconditional |
| Theorem 6.1 | `theorem_6_1_stmt`, `theorem_6_1` | unconditional |
| Lemma 6.2 | `AdmissiblePrescribable.surgeryCone`, `AdmissiblePrescribable.whitneyCone` | unconditional, in the forms Theorem 6.1 uses |
| Theorems 7.1, 7.2 | `theorem_7_1`, `theorem_7_2`, `theorem_7_2_of_not_isPrimePow` | unconditional |
| Theorem 8.1, Lemma 8.2, Corollary 8.3 | `theorem_8_1`, `lemma_8_2`, `corollary_8_3` | unconditional |
| Theorem 8.4 | `theorem_8_4`, `theorem_8_4_unbalanced` | unconditional |
| Theorem 9.1 (Pór) | `AdmissiblePrescribable.porInput` | unconditional, the part Theorem 9.2 uses |
| Theorems 9.4, 9.5 | `theorem_9_4`, `theorem_9_5` | unconditional |
| Lemma 9.6 (Dold) | `AdmissiblePrescribable.lemma_9_6_cyclic` | unconditional, the simplicial form used |
| Theorems 9.7, 9.8 | `theorem_9_7`, `theorem_9_8` | unconditional |
| Problem 9.3 | — | not formalized (open problem) |
| Theorem C (not in the paper) | `theorem_C` | unconditional |

Theorem C says: if `∑ d̂ᵢ < (r-1)d`, then there is a continuous map `Δ_N → ℝ^d` with no `r`-fold
coincidence on pairwise disjoint faces of dimensions `d₁, …, d_r`. It gives Theorem 4.2, and the
cases "`d̂` not admissible" of Theorems 1.2 (ii.a) and 1.4 (a), without any input and without
the range hypothesis `(r+1)dᵢ + 3 ≤ rd`.

### The conditional input `MWPosInput`

`MWPosInput r d` (in [`Prescribable/Inputs.lean`](AdmissiblePrescribable/Prescribable/Inputs.lean))
is the case `∑ dᵢ > (r-1)d` of

> A. Skopenkov, *Eliminating higher-multiplicity intersections in the metastable dimension
> range*, [arXiv:1704.00143v5](https://arxiv.org/abs/1704.00143), Theorem 4.1,

with `E₀ = ∅` and `E₁ = Π_r^{d₁,…,d_r}(K)`, applied to `sk_k(K)` for `k = max dᵢ`. In Lean:

```lean
def MWPosInput (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 2 ≤ d → (∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) →
    (r - 1) * d < ∑ i, dd i →
    ∀ (N : ℕ) (K : Cx N),
      (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) →
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f
```

In words: let `r ≥ 2`, `d ≥ 2`, and let `2 ≤ dᵢ` with `(r+1)dᵢ + 3 ≤ rd` for all `i` and
`∑ dᵢ > (r-1)d`. If the deleted product `Π_r^{d₁,…,d_r}(K)` of a finite simplicial complex `K`
has an `𝔖_r`-equivariant map to the sphere `S(W_r^{⊕d})`, then there is a continuous map
`|K| → ℝ^d` under which no `r` pairwise disjoint faces of dimensions `d₁, …, d_r` have a common
image point.

The paper uses it through the "if" direction of Theorem 4.3 (the deleted-product criterion in
codimension at least 3), so it is a hypothesis of the general forms of Theorems 4.3, 1.6 (a),
1.4 (a) and 1.2 (ii.a). For tuples with `∑ dᵢ < (r-1)d` the criterion needs no input, and for
`∑ dᵢ = (r-1)d` it follows from the paper's own Theorem 6.1, which is proved. So the forms `_eq`
above are unconditional, and the three counterexamples to the topological AP-conjecture are
unconditional.

### Literature results proved in the formalization

The paper relies on these results; the formalization proves each in the form used.

| Result | Lean |
| --- | --- |
| Özaydin's theorem for prime powers (via Volovikov's theorem) | `ozaydinInput`, `Volovikov.volovikovInput` |
| Avvakumov–Karasev–Skopenkov, Theorem 2.2 (`r` not a prime power) | `AKS.aksInput` |
| Özaydin's `ℤ/r`-map for composite `r` | `ozaydinCyclicInput` |
| Pór's theorem (the occurrence direction) | `porInput` |
| Perles–Sigron strong general position | `perlesSigronInput` |
| tom Dieck, obstruction theory (II.3.10) and difference cochains (II.3.14) | `obstructionInput`, `differenceCochainInput` |
| PL approximation in strong general position | `plApproxInput` (from a Core Lemma, `transverseInput`, via Brakensiek–Gopi–Makam) |
| Avvakumov–Mabillard–Skopenkov–Wagner, Lemma 2.1 (a), (b) (= Lemma 6.2) | `surgeryCone`, `whitneyCone`, in the forms Theorem 6.1 uses |
| Rourke–Sanderson: regular neighbourhoods, relative general position | `regNbhdConeInput`, `gpExtendInput`, `gpApproxRelInput`, for the polyhedra that occur |

Dold's theorem, Bárány's colorful Carathéodory theorem, Kozlov's theorem on shellable complexes
and degree theory come from the vendored PaperLib library (see below).

## How the formalization differs from the paper

* **Spaces.** `hocolim(G)` is a concrete join model in a finite-dimensional real vector space
  (`Hocolim`). Theorem 1.3 is also stated for the paper's Bousfield–Kan model `HocolimG`, which
  is proved `𝔖_r`-homeomorphic to it (`HocolimG.homeomorph`).
* **Simplicial complexes** are subcomplexes of a simplex `Δ_N` (`Cx N`), so they are finite, as
  in the paper. Finiteness matters in Theorem 7.2: a disjoint union of more than continuum many
  `d_r`-simplices has no map to `ℝ^d` without `r`-fold coincidences.
* **General position.** The paper does not define a general-position PL map. The formalization
  uses `IsGP` together with `IsStrongGP`, which bounds the dimension of every set of multiple
  points. With `IsGP` alone, the point form of Theorem 6.1 is false; the counterexample is in
  the docstring of `GlobalDisjunctionStmt` (`PLTop/Disjunction.lean`).
* **Theorem 6.1** is stated in a point form: the coincidences of the new map, with their signs
  and their image points, are those of the old map except the two removed ones. The counting form
  used later is derived from it. Its proof anchors every surgery at the two points to be removed,
  as the paper does only in the last step. This supplies detail for steps of the printed argument
  whose justification the cited lemmas do not provide as stated.
* **Lemma 6.2** is proved in the two forms the proof of Theorem 6.1 uses, with hypotheses that
  hold there. The general statement of Avvakumov–Mabillard–Skopenkov–Wagner is not formalized.
* **Other routes.** Lemma 3.4 uses a piecewise-linear map with generic equivariant vertex values
  instead of obstruction theory. Theorem 3.1 uses one explicit map from `Π` to the model of
  `hocolim(G)` instead of homotopy colimits. Lemma 5.1 uses a homotopy with exactly one transverse
  crossing instead of spheres and pipes. Theorem 8.4 is derived from Theorem 3.1 and Lemma 2.3.
* **Stronger statements.** Theorem 3.1 holds for unsorted tuples. Theorem 4.2 holds without its
  range hypothesis. The "only if" part of Theorem 4.3 has no dimension hypotheses. Theorem 6.1
  holds without `⌊d/2⌋ ≤ d₁`. Theorem 8.4 holds for every unbalanced tuple with
  `∑ dᵢ = (r-1)d`.

[`docs/routes.tex`](docs/routes.tex) explains the changed routes, and the steps of the printed
proof of Theorem 6.1 for which the formalization supplies more detail. [`docs/blueprint.md`](docs/blueprint.md) is
the detailed mathematical blueprint of Theorem 1.3 that the Lean proof follows; comments in the
code cite it as "Blueprint".

## Reading the statements

The definitions needed to read the final statements are in
* [`Statement.lean`](AdmissiblePrescribable/Statement.lean) (Theorem 1.3: `W`, `SW`, `Hocolim`,
  `cellDim`, `IsSrMap`, the actions);
* [`Prescribable/Defs.lean`](AdmissiblePrescribable/Prescribable/Defs.lean) (prescribability,
  `Admissible`, `Balanced`, the AP-conjectures, `Cx`, `PiK`, `SigmaK`) and
  [`Combinatorics/Tuple.lean`](AdmissiblePrescribable/Combinatorics/Tuple.lean) (`dhat`);
* [`Prescribable/Inputs.lean`](AdmissiblePrescribable/Prescribable/Inputs.lean) (`MWPosInput`,
  `MWInput`, `NoCoincidence`);
* [`Spaces/BKModel.lean`](AdmissiblePrescribable/Spaces/BKModel.lean) (`HocolimG`) and
  [`Spaces/Chessboard.lean`](AdmissiblePrescribable/Spaces/Chessboard.lean) (`sigmaCx`);
* for the codimension-2 results, [`PL/`](AdmissiblePrescribable/PL) (cells, `IsGP`,
  `IsStrongGP`, `localSign`, `phi`, `FingerMove`, `GlobalDisjunction`) and
  [`PLTop/Disjunction.lean`](AdmissiblePrescribable/PLTop/Disjunction.lean)
  (`GlobalDisjunctionStmt`).

[`Audit.lean`](Audit.lean) prints every final statement and checks the axioms of each final
result and of the main intermediate results.

Other files in [`Results/`](AdmissiblePrescribable/Results) contain intermediate forms of the
results, some of them with hypotheses that are proved elsewhere in the project. Their
docstrings point to the final forms.

## Building and checking

```bash
scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans
scripts/verify.sh         # build, axiom audit, kernel replay of every module
```

`verify.sh` builds the library (with `warningAsError`), runs `Audit.lean`, and replays every
module, including the vendored ones, through Lean's kernel with `leanchecker`. Without
`fetch-cache.sh`, Lake compiles the needed part of TauCeti (about 700 modules) from source, which
takes hours.

## Layout

```
AdmissiblePrescribable/
  Statement.lean, Main.lean  Theorem 1.3: definitions and statement
  Basic/, Combinatorics/,    §§1–5 of the blueprint: actions, tuples, the poset Q, the spaces
  Spaces/, Decomp/, LinAlg/  X, Y, Π, Σ, joins, the Bousfield–Kan model, decompositions,
                             equivariant general position
  OnlyIf/, If/               Theorem 1.3: Lemma 3.4 and the "only if" part; the "if" part
  Prime/                     Dold's theorem for primes, the regular embedding
  Prescribable/              prescribability, the AP-conjectures, Π(K), the test map, inputs
  Results/                   the paper's results; Final.lean holds the final forms
  PL/                        cochains of Π(K), intersection numbers, φ_f, general position;
                             statements of Lemma 5.1 and Theorem 6.1
  PLTop/                     proofs of Lemma 5.1 and Theorem 6.1; Surgery/ and Whitney/ prove
                             the two forms of Lemma 6.2
  PLApprox/, CoreLemma/      PL approximation in strong general position
  PLGen/, RelCore/           relative general position (extension and approximation)
  RegNbhd/                   regular neighbourhoods of cone disks
  Obstruction/, DiffCochain/ tom Dieck's obstruction theory and difference cochains
  Volovikov/                 Volovikov's theorem
  AKS/                       Avvakumov–Karasev–Skopenkov, Theorem 2.2
  Cyclic/                    Özaydin's ℤ/r-map
  Por/                       Pór's theorem, occurrence direction
Vendor/PaperLib/             56 modules copied unmodified from google-deepmind/formal-papers
Audit.lean                   statements and axiom checks
docs/                        blueprint of Theorem 1.3; note on the routes that differ from the paper
scripts/                     cache, verification
```

The project has about 85,500 lines of Lean in 311 files, plus about 45,300 vendored lines.

## Dependencies and license

* Lean `v4.36.0`, Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) (PL maps,
  triangulations, singular and local homology), pinned in `lakefile.toml` to the revisions used
  by `google-deepmind/formal-papers`.
* `Vendor/PaperLib`: 56 modules (about 45,000 lines) copied unmodified from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) under the
  Apache License 2.0 (`Vendor/PaperLib/LICENSE`; provenance in `Vendor/PaperLib/NOTICE`). From
  commit `e40841e3`: the simplicial Dold theorem, indexed-join connectivity, Bárány's colorful
  Carathéodory theorem, Kozlov's theorem on shellable complexes and the connectivity of sphere
  bouquets. From commit `b2c4f738`: Brouwer degree, sphere degree and the Hopf classification
  theorem.
* Everything else in this repository was written for this project and is released under the
  Apache License 2.0 ([`LICENSE`](../../LICENSE)).

## How it was made

The Lean code was written by AI agents (Claude Code), working in parallel sessions under a
supervising session. Florian Frick, an author of the paper, supervised the project; formal
statements that differ from the printed ones were adopted only with the author's approval. See
`formalization.yaml` for details.

## Acknowledgements

This formalization builds on [Mathlib](https://github.com/leanprover-community/mathlib4),
[TauCeti](https://github.com/TauCetiProject/TauCeti) and the PaperLib library of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers).
