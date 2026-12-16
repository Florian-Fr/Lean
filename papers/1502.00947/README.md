# Counterexamples to the topological Tverberg conjecture

> F. Frick, *Counterexamples to the topological Tverberg conjecture*, Oberwolfach Reports 12
> (2015), [arXiv:1502.00947](https://arxiv.org/abs/1502.00947).

The paper's results are formalized: Corollary 3, Theorem 4 and the closing remarks, together with
Theorem 1 (Mabillard–Wagner), which the paper cites, and the background statements it recalls: the
affine case and the case `d = 1` of the introduction, the theorem of Volovikov and Sarkaria,
Özaydin's Lemma 2.1 on fixed points, and Matoušek's Lemma 6.2.2 on equivariant maps into highly
connected spaces. Lemma 2 (Özaydin), which the paper also cites and the formal proofs do not use, is
listed under "Not formalized". The package also contains later strengthenings of the counterexample
by Avvakumov, Mabillard, Skopenkov and Wagner and by Avvakumov, Karasev and Skopenkov (see "Beyond
the paper").

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`TverbergCounterexamples`. [`formalization.yaml`](formalization.yaml) records the same information
in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 (Mabillard–Wagner, cited) | `theorem_1` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Corollary 3 | `corollary_3` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Corollary 3, also for `k = 2` | `corollary_3_of_two_le`, `not_topPrescribable` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Theorem 4 | `theorem_4`, `theorem_4_not_topTverberg` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Closing remark, dimension reduction | `remark_1` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Closing remark, failure for non-prime-powers | `remark_2`, `remark_2_not_topTverberg` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Closing remark, smallest counterexample `Δ₁₀₀ → ℝ¹⁹` | `remark_3`, `remark_3_least` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Title, the conjecture is false | `not_topTverbergConjecture` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Introduction, prime powers (Bárány–Shlosman–Szűcs, Özaydin, cited) | `topTverberg_of_isPrimePow` | [`Results.lean`](TverbergCounterexamples/Results.lean) |
| Introduction, affine case (Tverberg, cited) | `topTverberg_affine` | [`Background.lean`](TverbergCounterexamples/Background.lean) |
| Introduction, the case `d = 1` | `topTverberg_one` | [`Background.lean`](TverbergCounterexamples/Background.lean) |
| Proof of Corollary 3, Özaydin's Lemma 2.1 (cited) | `ozaydin_fixed_point`, `TopComb.exists_fixed_mem_SW_of_isPGroup` | [`Background.lean`](TverbergCounterexamples/Background.lean), [`Basic/PGroupFixed.lean`](../../lib/TopComb/Basic/PGroupFixed.lean) |
| After Corollary 3, Volovikov and Sarkaria (cited) | `volovikov_sarkaria`, `not_corollary_3_of_isPrimePow` | [`Background.lean`](TverbergCounterexamples/Background.lean) |
| After Corollary 3, Matoušek's Lemma 6.2.2 (cited), simplicial and CW complexes | `matousek_equivariant_map`, `matousek_equivariant_map_cw`, `TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow`, `TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow` | [`Background.lean`](TverbergCounterexamples/Background.lean), [`Index/GIndexExtension.lean`](../../lib/TopComb/Index/GIndexExtension.lean), [`CellAction/EquivariantExtension.lean`](../../lib/TopComb/CellAction/EquivariantExtension.lean) |

**Not formalized:** Lemma 2 (Özaydin's Sylow reduction; cited and not used by the formal proofs),
which needs the primary equivariant obstruction class in `H^d_G(X; π_{d−1}(Y))` and its transfer
to the Sylow subgroups; the informal remark on generic affine subspaces after Corollary 3.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| topological Tverberg conjecture for `r`, `d` | `TopTverberg` | [`Defs.lean`](TverbergCounterexamples/Defs.lean) |
| deleted product `K^{×r}_{Δ(2)}` | `deletedProduct` | [`Defs.lean`](TverbergCounterexamples/Defs.lean) |
| simplex `Δ_N`, `W_r^{⊕d}`, its unit sphere, `𝔖_r`-maps | `TopComb.Simplex`, `TopComb.W`, `TopComb.SW`, `TopComb.tupAct`, `TopComb.IsSrMap` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| simplicial complexes, intersecting face images | `TopComb.Cx`, `TopComb.ImagesMeet` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| almost `r`-embedding | `TopComb.IsAlmostEmb` | [`Tverberg/AlmostEmbedding.lean`](../../lib/TopComb/Tverberg/AlmostEmbedding.lean) |
| simplicial complex, its realization and dimension | `AbstractSimplicialComplex`, `AbstractSimplicialComplex.Realization`, `AbstractSimplicialComplex.dimension` | Mathlib `AlgebraicTopology/SimplicialComplex/Basic.lean`; TauCeti `AlgebraicTopology/SimplicialComplex/Realization/Basic.lean`, `…/Dimension.lean` |
| free simplicial `𝔖_r`-action | `AbstractSimplicialComplex.IsSimplicialAction`, `AbstractSimplicialComplex.realizationMulAction`, `IsFreeAction` | [`SimplicialQuotient.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/SimplicialQuotient.lean), [`EquivariantHomotopy.lean`](../../lib/Vendor/PaperLib/Topology/BorsukUlam/EquivariantHomotopy.lean) |
| CW complex, its open cells | `Topology.CWComplex`, `Topology.RelCWComplex.Finite`, `Topology.RelCWComplex.cell`, `Topology.RelCWComplex.openCell` | Mathlib `Topology/CWComplex/Classical/Basic.lean`, `…/Finite.lean` |
| `(n−1)`-connected space, equivariant map | `TopologicalSpace.IsConnBelow n`, `EquivariantMap` | [`GroupComplexity.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/GroupComplexity.lean), [`EquivariantHomotopy.lean`](../../lib/Vendor/PaperLib/Topology/BorsukUlam/EquivariantHomotopy.lean) |

**Library encodings.** The encodings are the library's (`TopComb`, `Prescribable/Defs.lean`),
except the first two, which are the package's, and the last four, which are Mathlib's, TauCeti's
and those of the vendored PaperLib.

**Topological Tverberg conjecture.** It is stated in the first paragraph of the paper. For all
`r ≥ 2`, `d ≥ 1`, `TopTverberg` is `TopComb.TopTverbergConjecture` (`topTverbergConjecture_iff`).

**Deleted product.** `deletedProduct K` is the deleted product as the paper defines it. For `K` of
dimension `≤ m` it equals the library's `Π_r^{m,…,m}(K)` (`PiK_eq_deletedProduct`).

**Complexes and maps.** The simplex `Δ_N` is `Simplex N ⊆ ℝ^{N+1}`. A simplicial complex is a
subcomplex `K : Cx N` of some `Δ_N`; so it is finite, as in the paper. A map `|K| → ℝ^d` is a
function `(Fin (N + 1) → ℝ) → Fin d → ℝ` that is continuous on `K.space`. A face is a nonempty
vertex set `σ`; `dim σ ≤ m` is `#σ ≤ m + 1`. `ImagesMeet f σ` says `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`.

**`𝔖_r`-maps.** `W_r^{⊕d}` is `{y ∈ (ℝ^d)^r | ∑ yᵢ = 0}`, on which `𝔖_r` permutes the `r`
factors, and `S(W_r^{⊕d})` is its unit sphere `SW r d`. An `𝔖_r`-map is `IsSrMap tupAct tupAct`.

**Almost embeddings.** A continuous map `F : Δ_N → ℝ^d` with `F(σ₁) ∩ ⋯ ∩ F(σ_r) = ∅` for any `r`
pairwise disjoint faces is an almost `r`-embedding, `TopComb.IsAlmostEmb r F`.

**Free `𝔖_r`-complexes.** Matoušek's Lemma 6.2.2 is stated in two forms. In
`matousek_equivariant_map`, an `n`-dimensional, finite, free `𝔖_r`-complex is a simplicial complex
`K` on a finite vertex type on which `𝔖_r` acts simplicially (`K.IsSimplicialAction`) and freely on
the realization `|K|` (`IsFreeAction` for `K.realizationMulAction`), with `K.dimension = n`, as in
Matoušek's Lemma 6.2.2. In `matousek_equivariant_map_cw`, it is a finite Hausdorff CW complex `E` on
which `𝔖_r` acts by homeomorphisms carrying open `m`-cells onto open `m`-cells, with only the
identity carrying an open cell onto itself, and which has `n`-cells and no cells of dimension above
`n`. In both, an `(n−1)`-connected `𝔖_r`-space is a space `Y` with an action by homeomorphisms
(`ContinuousConstSMul`) and `TopologicalSpace.IsConnBelow n Y`, which says that `Y` is nonempty and
`π_k(Y)` is trivial for `k < n`; for `n = 0` it says only that `Y` is nonempty.

## Differences from the paper

**Theorem 1.** `theorem_1` is stated for subcomplexes of a simplex `Δ_N` (`Cx N`), so the complex
is finite, as the paper implicitly does. The paper states the equivalence for a complex of
dimension `(r−1)k`; `theorem_1` states it for every complex of dimension at most `(r−1)k`, which
includes the printed case. This convention is confirmed by the author.

**Closing remarks.** The paper says that the smallest counterexample the construction yields is
a map `Δ₁₀₀ → ℝ¹⁹` for six faces. `remark_3` gives this map. "Smallest" is stated as
`remark_3_least`: every `r` and `d` to which the construction applies (`r ≥ 2` not a prime power,
`d ≥ 3r+1`) have `r ≥ 6`, `d ≥ 19` and `(r−1)(d+1) ≥ 100`. This reading is confirmed by the author.

**Volovikov and Sarkaria.** The paper recalls after Corollary 3 that a map as in Corollary 3 does
not exist if `r` is a prime power and `N ≥ (r−1)(d+2)`. In the setting of Corollary 3 the target
is `ℝ^{rk}`; `volovikov_sarkaria` reads `d` as `rk`: for a prime power `r` and
`N ≥ (r−1)(rk+2)`, every continuous map `Δ_N → ℝ^{rk}` maps some `r` pairwise disjoint faces of
dimension at most `(r−1)k` to sets with a common point. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| AMSW Theorem 1.3 (a): almost `r`-embeddings in `ℝ^{rk}` | `amsw_almost_embedding` | [`Counterexample.lean`](TverbergCounterexamples/Counterexample.lean) |
| AMSW applied to simplices; the case `r = 6`, `d = 13` | `exists_isAlmostEmb_of_not_isPrimePow`, `exists_isAlmostEmb_six_thirteen`, `not_topTverbergConjecture_of_codimTwoPL` | [`Counterexample.lean`](TverbergCounterexamples/Counterexample.lean) |
| MW14 Theorem 7: deleted-product criterion for `w = 0` | `mw14_deleted_product_criterion` | [`Counterexample.lean`](TverbergCounterexamples/Counterexample.lean) |
| AMSW Theorem 1.5: `ℤ`-almost embeddings give almost embeddings | `amsw_almost_embedding_of_integer` | [`IntegerAlmostEmbedding.lean`](TverbergCounterexamples/IntegerAlmostEmbedding.lean) |
| AKS Theorem 1.4: almost `r`-embeddings in `ℝ^{k + ⌈(k+3)/r⌉}` | `aks_almost_embedding` | [`AKS.lean`](TverbergCounterexamples/AKS.lean) |
| AKS Theorem 1.1: stronger counterexamples | `aks_stronger_counterexample`, `aks_six_fiftyfour` | [`AKS.lean`](TverbergCounterexamples/AKS.lean) |
| AKS Corollary 1.3 (a), (b) | `aks_cor_a`, `aks_cor_b` | [`AKS.lean`](TverbergCounterexamples/AKS.lean) |
| The common step of AKS §2 | `exists_noCoincidence_of_range` | [`AKS.lean`](TverbergCounterexamples/AKS.lean) |

AMSW is Avvakumov–Mabillard–Skopenkov–Wagner, [arXiv:1511.03501](https://arxiv.org/abs/1511.03501):
for `r` not a prime power and `k ≥ 2`, every `(r−1)k`-complex is almost `r`-embeddable in
`ℝ^{rk}`; applied to simplices, this gives almost `r`-embeddings `Δ_{(r−1)(d+1)} → ℝ^d` for
`d ≥ 2r + 1`. MW14 is Mabillard–Wagner; Theorem 7 is stated in codimension `≥ 3`. AKS is
Avvakumov–Karasev–Skopenkov, [arXiv:1908.08731](https://arxiv.org/abs/1908.08731): for `r` not a
prime power, every `k`-complex is almost `r`-embeddable in `ℝ^{k + ⌈(k+3)/r⌉}`, and there are
counterexamples `Δ_N → ℝ^d` with `N = (d+1)r − r⌈(d+2)/(r+1)⌉ − 2`, such as `Δ₂₈₀ → ℝ⁵⁴` for
`r = 6` (`aks_six_fiftyfour`). The AKS results use `MWPosInput r d` (Skopenkov 2017, Thm 4.1 for
`w > 0`) for `r ≥ 6`, which the library proves for all `r` and `d` (`TopComb.mwPosInput`,
[`lib/TopComb/MW/Main/LMLFinal.lean`](../../lib/TopComb/MW/Main/LMLFinal.lean)). The class
`CodimTwoPL d` packages 2612.02152's codimension-2 inputs at `d`; its instance `codimTwoPL` holds
for every `d`, so it is not an assumption. The theorems `amsw_almost_embedding`,
`exists_isAlmostEmb_of_not_isPrimePow`, `mw14_deleted_product_criterion`,
`amsw_almost_embedding_of_integer`, `aks_almost_embedding`, `aks_stronger_counterexample` and
`exists_noCoincidence_of_range` also have a variant `…_of_inputs` that takes these inputs as an
explicit argument.

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/2612.02152`](../2612.02152/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from the library, `TopComb/Tverberg/AlmostEmbedding.lean`: `IsAlmostEmb`, the constraint lemma
  `constraint_lemma'` and the join steps `exists_isAlmostEmb_succ`, `exists_isAlmostEmb_add`;
* from the library, `TopComb/Tverberg/Tverberg.lean`: `TopTverbergConjecture` and
  `topological_tverberg`;
* from the library, `TopComb/MW/`: `MWPosInput` and its proof `TopComb.mwPosInput`;
* from the library, for the background statements: `TopComb.affine_tverberg`
  (`Tverberg/Constraints/Affine.lean`), `TopComb.van_kampen_flores_general`
  (`Tverberg/VanKampenFlores.lean`), `TopComb.TopPrescribableAt.mono` (`Prescribable/Exact.lean`),
  `TopComb.exists_fixed_mem_SW_of_isPGroup` (`Basic/PGroupFixed.lean`),
  `TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow` (`Index/GIndexExtension.lean`) and
  `TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow`
  (`CellAction/EquivariantExtension.lean`);
* from 2612.02152, `AdmissiblePrescribable/Results/Existence.lean`:
  `AdmissiblePrescribable.exists_srMap_PiK_SW` (the `𝔖_r`-map of Corollary 3), and Theorem 4.3
  with its codimension-2 inputs.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. The packages it requires have their own checks
(`../../lib/scripts/verify.sh`, `../2612.02152/scripts/verify.sh`). With the library's proof of
`MWPosInput` in the import closure, the run of `Audit.lean` and the kernel replay of `AKS.lean` each
use about 41,000 memory maps at their peak, below the default limit of 65,530; see the [repository
README](../../README.md) if they fail. [`verification.log`](verification.log) is the output of a
run.

## Layout

```
TverbergCounterexamples/Defs.lean      the deleted product K^{×r}_{Δ(2)}, the conjecture TopTverberg
TverbergCounterexamples/Results.lean   the results of the paper
TverbergCounterexamples/Background.lean
                                       background: affine case, d = 1, Volovikov–Sarkaria,
                                       Lemma 2.1, Lemma 6.2.2
TverbergCounterexamples/Counterexample.lean, AKS.lean, IntegerAlmostEmbedding.lean
                                       beyond the paper: MW14 Thm 7, AMSW and AKS
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
verification.log                       output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
