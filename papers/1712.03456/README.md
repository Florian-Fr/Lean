# On the generalized Erdős–Kneser conjecture: proofs and reductions

> J. Aslam, S. Chen, E. Coldren, F. Frick, L. Setiabrata, *On the generalized Erdős–Kneser
> conjecture: proofs and reductions*, [arXiv:1712.03456](https://arxiv.org/abs/1712.03456).

Version 1 of the paper ([arXiv:1712.03456v1](https://arxiv.org/abs/1712.03456v1)) is formalized: the
generalized Erdős–Kneser conjecture for `2 ≤ s ≤ b(r)` (Theorem 1.1) and its general form (Theorem
3.7), the partition hypergraphs of Section 2 and the reductions of Section 3 (Lemmas 2.1, 2.2, 3.1,
3.2, 3.4, Theorem 3.6), the conjecture of Abyazi Sani and Alishahi for `|A| ≤ b(r)(k − 1)` (Theorem
4.2), Remark 6.2, Remark 6.1 with windows shorter by `2(s_max − 1)` (the printed statement when all
`s_i = 1` and `(r − 1) ∣ (k − 1)`), and the conjectures of Sections 3 and 4 as propositions. Theorem
5.1 and Corollary 5.2 are formalized in the case `(r − 1) ∣ (k − 1)`, which is every `k` for
`r = 2`, and for all `k` with the width bound `r(k − 4) + 3` in place of `r(k − 3) + 2` (see
"Differences from the paper"); the rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ErdosKneser`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, generalized Erdős–Kneser conjecture | `theorem_1_1` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Lemma 2.1 (Frick, cited) | `lemma_2_1`, `TopComb.not_familyColorable_transversal_of_tcdWitness` | [`Section2.lean`](ErdosKneser/Section2.lean) |
| Lemma 2.2 | `lemma_2_2`, `partBound_prime` | [`Section2.lean`](ErdosKneser/Section2.lean) |
| Lemma 3.1 | `lemma_3_1`, `multiColoringOn_blockCol` | [`Reduction.lean`](ErdosKneser/Reduction.lean) |
| Lemma 3.2 | `lemma_3_2` | [`Reduction.lean`](ErdosKneser/Reduction.lean) |
| Conjecture 3.3 (Ziegler) | `Conjecture_3_3` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Lemma 3.4 | `lemma_3_4` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Conjecture 3.5 | `Conjecture_3_5` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Theorem 3.6 | `theorem_3_6`, `partBound_b` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Theorem 3.7 | `theorem_3_7`, `theorem_3_7_uniform` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Conjecture 4.1 (Abyazi Sani and Alishahi) | `Conjecture_4_1` | [`Section4.lean`](ErdosKneser/Section4.lean) |
| Theorem 4.2 | `theorem_4_2` | [`Section4.lean`](ErdosKneser/Section4.lean) |
| Theorem 5.1, case `(r − 1) ∣ (k − 1)` (all `k` if `r = 2`) | `theorem_5_1_of_dvd`, `tcdWitness_wide` | [`Section5.lean`](ErdosKneser/Section5.lean) |
| Corollary 5.2, case `(r − 1) ∣ (k − 1)` (all `k` if `r = 2`) | `corollary_5_2_of_dvd`, `corollary_5_2_uniform_of_dvd` | [`Section5.lean`](ErdosKneser/Section5.lean) |
| Theorem 5.1, all `k`, shorter windows | `theorem_5_1_weak`, `tcdWitness_wide_weak` | [`Section5.lean`](ErdosKneser/Section5.lean) |
| Corollary 5.2, all `k`, shorter windows | `corollary_5_2_weak`, `corollary_5_2_uniform_weak` | [`Section5.lean`](ErdosKneser/Section5.lean) |
| Remark 6.1, windows shorter by `2(s_max − 1)`; the printed width when all `s_i = 1` | `remark_6_1_of_dvd`, `remark_6_1_weak`, `remark_6_1_unit`, `isWide_of_image_eq` | [`Section6.lean`](ErdosKneser/Section6.lean) |
| Remark 6.2 | `remark_6_2`, `familyColorable_blowup` | [`Section6.lean`](ErdosKneser/Section6.lean) |

**Not formalized:** Theorem 5.1 and Corollary 5.2 with the printed width bound when `r − 1` does
not divide `k − 1` (see "Differences from the paper"); Remark 6.1 with the printed width when some
`s_i ≥ 2`, which needs a witness for `tcd^r` of the family of transversal sets of `[N]` projecting
into `H`, a family of wide sets smaller than the one of `tcdWitness_wide`; Remark 3.8, a
discussion.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| proper colorings of `KG^r_s(F)` and `KG^r_s(n, k)` | `MultiColoringOn`, `MultiColoring` | [`Defs.lean`](ErdosKneser/Defs.lean) |
| proper colorings of `KG^r(F; P)`, `χ` | `TopComb.FamilyColorable`, `TopComb.familyChromatic` | [`Kneser/Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| `k`-subsets of `[n]` | `TopComb.kSets` | [`Kneser/Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |
| transversal to `P`, `s`-stable | `TopComb.IsTransversal`, `TopComb.IsStable` | [`Kneser/Stable.lean`](../../lib/TopComb/Kneser/Stable.lean) |
| `tcd^r(F)` | `TopComb.TcdWitness` | [`Kneser/Defect.lean`](../../lib/TopComb/Kneser/Defect.lean) |
| partition of `[N]` into blocks of sizes `s_i` | `blockCol` | [`Defs.lean`](ErdosKneser/Defs.lean) |
| `b(r)` | `b` | [`Defs.lean`](ErdosKneser/Defs.lean) |
| lower bound for partitions with parts `≤ b` | `PartBound` | [`Defs.lean`](ErdosKneser/Defs.lean) |
| `t`-wide sets | `IsWide` | [`Defs.lean`](ErdosKneser/Defs.lean) |
| the hypergraph `H` of Remark 6.1 (all lifts `w`-wide) | `liftWide` | [`Section6.lean`](ErdosKneser/Section6.lean) |
| the system `F'` of Remark 6.2 | `blowup` | [`Section6.lean`](ErdosKneser/Section6.lean) |

**Hypergraphs and colorings.** The ground set `[n]` is `Fin n`. A hyperedge of `KG^r_s(F)` is an
`r`-tuple `(A_1, …, A_r)` of members of `F`, repetitions allowed, in which every element `i` lies
in at most `s_i` of the sets; `MultiColoringOn r s F c` says that the coloring
`c : Finset (Fin n) → Fin L` gives every hyperedge two colors. For a partition `P`, given as a map
`col` from `[n]` to labels whose fibers are the parts, `KG^r(F; P)` has as vertices the members of
`F` transversal to `P` (`TopComb.IsTransversal col`), and a proper coloring of it is
`TopComb.FamilyColorable r L`: every `r` pairwise disjoint vertices receive two colors.

**Chromatic bounds.** A lower bound `χ ≥ ⌈a/(r − 1)⌉` is stated as: there is no proper coloring
with `L` colors when `(r − 1) L < a`, in natural numbers. Where the paper states an equality, the
Lean statement is `familyChromatic r F = (a + r − 2) / (r − 1)`, the natural-number ceiling.
`PartBound r b` is the lower bound of Conjecture 3.5 for all `k ≥ 1`, `n ≥ r k` and partitions into
parts of size at most `b`, as in the hypotheses and conclusion of Lemma 3.2.

**Colorability defect.** `TopComb.TcdWitness r F w` says that `w ≤ N + 1 − (r − 1)(d + 1)` for a
complex `K` on `N + 1 ≥ n` vertices whose minimal nonfaces are the minimal members of `F` and a
continuous map `K → ℝ^d` that does not identify `r` points from `r` pairwise disjoint faces. So
every witness is at most `tcd^r(F)`, and `tcd^r(F)` is a witness.

**Blocks.** Lemma 3.1, Theorem 3.7, Corollary 5.2 and Remarks 6.1 and 6.2 use the partition of
`[N]` into consecutive blocks of sizes `s_1, …, s_n` (`blockCol`); any partition with `|P_i| = s_i`
is a relabeling of it.

## Differences from the paper

**Lemma 2.1.** The lemma is stated for every witness `w` of `TopComb.TcdWitness` in place of
`tcd^r(F)`, which is a maximum over complexes and maps; the bound for `tcd^r(F)` is the case
`w = tcd^r(F)`. This convention is confirmed by the author.

**Lemma 3.1.** `lemma_3_1` assumes only `s_i ∈ [r − 1]`; the printed hypotheses `r ≥ 2`, `k ≥ 1`
and `n ≥ k` are not needed for the comparison of colorings.

**Lemma 3.2.** `lemma_3_2` is stated without the hypotheses `r₁, r₂ ≥ 2` and `b₁, b₂ ≥ 1`, which
the proof does not use.

**Lemma 3.4.** The statement assumes `t ≥ 1`, as the paper implicitly does: for `t = 0` the bound
`⌈(n − r(k − 1))/(r − 1)⌉` is not defined. This convention is confirmed by the author.

**Theorem 3.7.** The "in particular" is `theorem_3_7_uniform`, which assumes `2 ≤ s ≤ b(r)`, as
the paper implicitly does: this is the range in which `s_i = s − 1` satisfies the hypothesis
`s_i ∈ [b(r) − 1]`. This convention is confirmed by the author.

**Conjecture 4.1 and Theorem 4.2.** `Conjecture_4_1` assumes `r ≥ 2` and `k ≥ 1`, as the paper
implicitly does for `KG^r_A(n, k)`, besides the printed `n ≥ 2rk`; `theorem_4_2` has the same
hypotheses and `|A| ≤ b(r)(k − 1)`. This convention is confirmed by the author.

**Theorem 5.1.** The paper states, for a prime `r`, `k ≥ 1`, `n ≥ rk`, a partition `𝒫` of `[n]`
into parts of size at most `r − 1` and `t ≤ r(k − 3) + 2`, that the hypergraph of the transversal
`t`-wide `k`-subsets of `[n]` has chromatic number `⌈(n − r(k − 1))/(r − 1)⌉`. The printed proof
chooses `d` with `r(k − 1) − 1 ≥ (r − 1)d > r(k − 2)` and the vertex set `[n + m]`,
`m = (r − 1)d − r(k − 2) − 1`. Two forms of the theorem are proved.
`theorem_5_1_of_dvd` is the printed statement for `(r − 1) ∣ (k − 1)` (every `k` for `r = 2`), the
case `m = 0`, in which the complex of the printed proof has no vertices outside `[n]`; it reads
`t ≤ r(k − 3) + 2` in the integers (so that `k ≤ 2` leaves no `t ≥ 1`). This convention for `t` is
confirmed by the author. `theorem_5_1_weak` holds for all `k`, with `1 ≤ t ≤ r(k − 4) + 3` (in the
integers) in place of `1 ≤ t ≤ r(k − 3) + 2`, that is, with windows shorter by `r − 1`; when
`r − 1` does not divide `k − 1`, this range of `t` is nonempty only for `k ≥ 4`. Its witness
`tcdWitness_wide_weak` is the printed one: the `r(k − 1) + 1` lowest vertices of a colorful
partition lie in `[n]`, and the elements of `σ_j` in the windows `0` and `d − 1` are at distance at
least `(r − 1)(d − 2) ≥ r(k − 4) + 3`. This version is confirmed by the author. The printed bound
`t ≤ r(k − 3) + 2` for the `k` with `(r − 1) ∤ (k − 1)` is not formalized here.

**Corollary 5.2.** Two forms of the corollary are proved, as for Theorem 5.1.
`corollary_5_2_of_dvd` assumes `(r − 1) ∣ (k − 1)` and holds for every `t ≥ 1` such that
`s_j + ⋯ + s_{j+t−1} ≤ r(k − 3) + 2` (in the integers) for every `j ∈ [n − t + 1]`, not only for
the maximal one. `corollary_5_2_uniform_of_dvd` assumes `k ≥ 3`, `2 ≤ s ≤ r` and
`t = ⌊(r(k − 3) + 2)/(s − 1)⌋ ≥ 1`, as the paper implicitly does for a `t ≥ 1`.
`corollary_5_2_weak` holds for all `k` and every `t ≥ 1` such that
`s_j + ⋯ + s_{j+t−1} ≤ r(k − 4) + 3` (in the integers) for every `j ∈ [n − t + 1]`, and
`corollary_5_2_uniform_weak` assumes `k ≥ 4`, `2 ≤ s ≤ r` and `t = ⌊(r(k − 4) + 3)/(s − 1)⌋ ≥ 1`.
This version is confirmed by the author.

**Remark 6.1.** The hypergraph `H` of the remark, the `k`-subsets of `[n]` all of whose lifts
(one point of `P_i` for each element `i`) are `w`-wide, is `liftWide s k w`. The remark is proved
with windows shorter by `2(b − 1)`, where `b ≥ s_i` for all `i` (for `b = s_max`):
`remark_6_1_of_dvd` for `(r − 1) ∣ (k − 1)` and `w + 2(b − 1) ≤ r(k − 3) + 2`, and
`remark_6_1_weak` for all `k` and `w + 2(b − 1) ≤ r(k − 4) + 3` (in the integers, with `w ≥ 1`).
Two lifts of the same set differ by at most `b − 1` at their least and at their largest elements
(`isWide_of_image_eq`), so the transversal `T`-wide sets of the witnesses of Theorem 5.1 project
into `H` for `w + 2(b − 1) ≤ T`. When all `s_i = 1` (in particular for `r = 2`) every set has one
lift, and `remark_6_1_unit` is the printed statement, with the width `r(k − 3) + 2`, for
`(r − 1) ∣ (k − 1)` and `k ≥ 3`. The printed width for parts of size at least `2` needs a witness
for `tcd^r` of the family of transversal sets of `[N]` projecting into `H`, which is smaller than
the family of `tcdWitness_wide`. This version is confirmed by the author.

**Remark 6.2.** The bound is stated for every witness of `tcd^r(F')`, as for Lemma 2.1; this
convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Schrijver's theorem for partitions into parts `≤ 2` | `partBound_two_two` | [`Section3.lean`](ErdosKneser/Section3.lean) |
| Remark 6.2 for systems projecting into `F` | `remark_6_2_of_image_mem` | [`Section6.lean`](ErdosKneser/Section6.lean) |
| Alon–Frankl–Lovász for every `r ≥ 2` | `TopComb.familyChromatic_kSets` | [`Kneser/AFL.lean`](../../lib/TopComb/Kneser/AFL.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Kneser/Transversal.lean`: Lemma 2.1, Theorem 4.7 of arXiv:1710.09434
  (`TopComb.not_familyColorable_transversal_of_tcdWitness`), from the optimal colored Tverberg
  theorem of Blagojević–Matschke–Ziegler (`TopComb/ColoredTverberg`) and the generalized Sarkaria
  theorem (`TopComb/Kneser/Sarkaria.lean`), with `TopComb/Kneser/Defect.lean`;
* `TopComb/Kneser/AFL.lean`: the greedy coloring of Alon–Frankl–Lovász
  (`TopComb.familyColorable_kSets`) and the witness `tcd^r ≥ n − r(k − 1)`
  (`TopComb.tcdWitness_kSets`), with `TopComb/Kneser/Stretched.lean`, the stretched moment curve;
* `TopComb/Kneser/Schrijver.lean`: Schrijver's theorem (`TopComb.not_familyColorable_two_stable`,
  `TopComb.not_familyColorable_two_cyclicallyStableSubsets`) for Lemma 3.4;
* `TopComb/Kneser/Stable.lean` and `TopComb/Kneser/Family.lean`: family hypergraphs, stable and
  transversal sets;
* vendored code: Schrijver's theorem from PaperLib in `lib/Vendor/`
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`lib/Audit/Kneser.lean`](../../lib/Audit/Kneser.lean), and the replay includes the six library
modules `Kneser/Stable`, `Kneser/Stretched`, `Kneser/Defect`, `Kneser/Transversal`, `Kneser/AFL`,
`Kneser/Schrijver` and the ten vendored PaperLib modules of Schrijver's theorem. The replay uses
[`KernelReplay.lean`](KernelReplay.lean), which calls the `replayFromImports` routine of the
installed `leanchecker` directly, one module per process; the kernel check is the same. All
packages share `../../.lake/packages`; do not run `lake update`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
ErdosKneser/Defs.lean        multiset Kneser hypergraphs, blocks, b(r), PartBound, t-wide sets
ErdosKneser/Section2.lean    Lemmas 2.1, 2.2
ErdosKneser/Reduction.lean   Lemmas 3.1, 3.2
ErdosKneser/Section3.lean    Conjectures 3.3, 3.5, Lemma 3.4, Theorems 3.6, 3.7, 1.1
ErdosKneser/Section4.lean    Conjecture 4.1, Theorem 4.2
ErdosKneser/Section5.lean    Theorem 5.1, Corollary 5.2
ErdosKneser/Section6.lean    Remarks 6.1 and 6.2
Audit.lean                   statements and axiom checks
KernelReplay.lean            kernel replay driver used by scripts/verify.sh
scripts/verify.sh            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
