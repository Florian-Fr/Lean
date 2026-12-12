# Random complexes with free involution

> F. Frick, A. Newman, *Random complexes with free involution*,
> [arXiv:2210.11316](https://arxiv.org/abs/2210.11316).

This package formalizes the deterministic part of the paper, for a fixed finite graph `G`:
Lemma 10, Theorem 11 together with the double cover `|Z̃(G)| → |Z(G)|`, the deduction of
Theorem 1 (1)–(3) from Theorem 9 (1)–(2), the deterministic halves of Theorem 3 and Corollary 5,
and Lemma 27. The statements "with high probability" about `Z(n, p)` and `Z̃(2n, p)` are listed
under "Not formalized". Lemma 27 is stated with an additional hypothesis, described under
"Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`RandomInvolution`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 (1), deterministic step | `pi_one_Z_of_simplyConnected` | [`Homotopy.lean`](RandomInvolution/Homotopy.lean) |
| Theorem 1 (2)–(3), deterministic step | `homotopyGroup_Z_equiv` | [`Homotopy.lean`](RandomInvolution/Homotopy.lean) |
| Theorem 3, deterministic half | `theorem_3_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Corollary 5, deterministic half | `corollary_5_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Lemma 10 | `lemma_10` | [`Quotient.lean`](RandomInvolution/Quotient.lean) |
| Theorem 11, `Z̃(G)/(ℤ/2) = Z(G)` | `theorem_11` | [`Quotient.lean`](RandomInvolution/Quotient.lean) |
| Theorem 11, the double cover | `theorem_11_cover` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| Lemma 27 | `lemma_27`, `lemma_27_example` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |

**Not formalized:** the statements "with high probability" of Theorems 1, 3 and 9 and Corollary 5,
Theorem 1 (4)–(5), Lemma 16, Theorem 17, Lemmas 18, 21, 24 and 25, Corollary 19, Theorems 26 and 28
and Claim 30 (they need a model of `G(n, p)` with probability estimates, spectral gaps of random
graphs and Garland's method); Theorem 23 (a spectral estimate that rests on the cited Theorem 22 of
Bilu–Linial and serves only the probabilistic part); Lemma 12 and Claim 14 (they need Björner's
connectivity form of the nerve theorem); the cited Theorems 2, 6, 7, 8, 13 and 22 (Theorem 8 is used
through TauCeti's `IsCoveringMap.homotopyGroupPiMulEquiv`); Definition 15 (a random graph model) and
Definition 20 (subcomplexes used for the rational homology), which serve only the probabilistic
part; Conjecture 4 and Question 29, which are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| no edge between two vertex sets | `Sep` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| flag complex `Ḡ` | `cliques` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| separated deleted join `X^{*2}_{Δ̄}` of a family of faces | `sepJoin` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| graph of `Z̃(G)` with its involution; `Z̃(G) = Ḡ^{*2}_{Δ̄}` | `sepRel`, `sepData`, `faces_sepData` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| `|Z̃(G)|` and its free involution `ι` | `Ztilde`, `iota` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| faces of `Z̃(G)/(ℤ/2)` | `quotFaces` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| number of edges of a triangle | `triangleEdges` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| `Z(G)` and `|Z(G)|` | `Zfaces`, `Zpoints` | [`Defs.lean`](RandomInvolution/Defs.lean) |
| quotient map `|Z̃(G)| → |Z(G)|` | `proj` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| separated deleted join of a complex | `sepJoinCx` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| `Σ_f` | `sigmaF` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |
| elementary collapse, collapse | `PreAbstractSimplicialComplex.IsFreePair`, `PreAbstractSimplicialComplex.CollapsesTo` | [`ElementaryCollapse.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/SimplicialComplex/ElementaryCollapse.lean), [`Collapse/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/AlgebraicTopology/SimplicialComplex/Collapse/Basic.lean) |

**Complexes and realizations.** `G` is a `SimpleGraph` on a finite type `V`. A face is a nonempty
finite set of vertices, as in Mathlib's and TauCeti's simplicial complexes; the empty face of the
paper's complexes is left out, and `sepJoin`, `cliques` and `sigmaF` contain `∅` where the paper's
constructions use it. The plus vertices `(v, +1)` are `Sum.inl v` and the minus vertices
`(v, −1)` are `Sum.inr v`, in `TopComb.Signed.Label V = V ⊕ V`. The realizations are the paper's
model in `ℝⁿ`: `Ztilde G` is the set of probability vectors on `V ⊕ V` whose support is a face of
`Z̃(G)` (the library's `TopComb.FlagComplex.points` of the graph `sepData G`), and `Zpoints G` the
set of probability vectors on `V` whose support is a face of `Z(G)`. The involution `iota G`
exchanges the coordinates of `v⁺` and `v⁻`, and `proj G` adds them.

**`Z(G)`.** `Zfaces G` consists of the nonempty sets `τ` such that any three distinct vertices of
`τ` span an odd number of edges of `G` (`triangleEdges`). Sets of one or two vertices are faces,
so the 1-skeleton is complete.

**Double cover.** "Double cover" is expressed by Mathlib's `IsQuotientCoveringMap (proj G) ℤˣ`, a
principal `ℤˣ`-cover, for the action of `ℤˣ` in which `-1` acts by `iota G`
(`TopComb.OrbitCover.signs`).

**Collapses.** Lemma 27 uses TauCeti's `PreAbstractSimplicialComplex` (downward closed families of
nonempty finite sets), its free pairs `IsFreePair` and its collapses `CollapsesTo` (finite
sequences of elementary collapses). Removing the free pair `(f, f ∪ {v})` from `X` is
`deletion X f`.

## Differences from the paper

**Theorem 1 (1)–(3).** The paper deduces Theorem 1 (1)–(3) from Theorem 9 (1)–(2) through the
double cover. The package formalizes this deduction for a fixed graph `G`:
`pi_one_Z_of_simplyConnected` assumes that `|Z̃(G)|` is simply connected and concludes
`π₁(|Z(G)|, y) ≅ ℤ/2` at every basepoint `y`; `homotopyGroup_Z_equiv` gives
`π_k(|Z̃(G)|, x) ≅ π_k(|Z(G)|, proj G x)` for every `k ≥ 2`, from which (2) and (3) follow from
the corresponding statements for `Z̃(G)`. This version is confirmed by the author.

**Theorem 3 and Corollary 5.** The printed statements hold with high probability for `Z̃(2n, p)`
and `G(n, p)`. `theorem_3_of_isNConnected` and `corollary_5_of_isNConnected` are the deterministic
step of §4: they give the conclusions of Theorem 3 and Corollary 5 for every finite graph `G`
such that `|Z̃(G)|` is `d`-connected (`TopologicalSpace.IsNConnected d`). This version is
confirmed by the author.

**Lemma 27.** The printed statement lifts every elementary collapse `(f, f ∪ {v})` of `X` to a
collapse of `X^{*2}_{Δ̄}` onto `(X ∖ {f, f ∪ {v}})^{*2}_{Δ̄}`. `lemma_27` assumes in addition
`Σ_f = Σ_{f ∪ {v}}` (`sigmaF`), and the separation in both separated deleted joins is taken in a
fixed graph `G`, for instance the graph of `X`; `X` is any complex on the vertex set of `G`. The
printed statement needs this hypothesis: for the path `0 – 1 – 2`, its clique complex `X` and the
free pair `({0}, {0, 1})`, the complex `X^{*2}_{Δ̄}` is a hexagon, which has no free pair, while
`(X ∖ {{0}, {0, 1}})^{*2}_{Δ̄}` consists of two disjoint edges; here `Σ_{{0}} = {∅, {2}}` and
`Σ_{{0, 1}} = {∅}` (`lemma_27_example`). This correction is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Corollary 5 with nonempty, disjoint cliques | `corollary_5_of_isNConnected` | [`BorsukUlam.lean`](RandomInvolution/BorsukUlam.lean) |
| Fibers of `|Z̃(G)| → |Z(G)|` are the orbits of `ι` | `proj_eq_iff` | [`Cover.lean`](RandomInvolution/Cover.lean) |
| Collapsing a family of pairs in order of rank | `collapsesTo_deleteAll` | [`Collapse.lean`](RandomInvolution/Collapse.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Index.FlagComplex` and `TopComb.Index.Signed` for the realization `FlagComplex.points`
  and the signed vertices;
* `TopComb.Index.OrbitCover` for `Geometry.principal_of_involution` and `OrbitCover.signs`;
* `TopComb.Index.Connectivity` and `TopComb.Index.Conn` for
  `ConnectedCover.exists_eq_of_connectedBelow` and `connectedBelow_succ_iff_isNConnected`;
* Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` and TauCeti's
  `IsCoveringMap.homotopyGroupPiMulEquiv` for the homotopy groups of the cover;
* TauCeti's `PreAbstractSimplicialComplex.IsFreePair`, `ElementaryCollapsesTo` and `CollapsesTo`
  for Lemma 27.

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
The library statements are checked in [`Index.lean`](../../lib/Audit/Index.lean) and
[`Invariants.lean`](../../lib/Audit/Invariants.lean).

## Layout

```
RandomInvolution.lean               root module; imports the files below
RandomInvolution/Defs.lean          Z̃(G), Z(G), their realizations and the quotient faces
RandomInvolution/Quotient.lean      Lemma 10 and Theorem 11
RandomInvolution/Cover.lean         the double cover |Z̃(G)| → |Z(G)|
RandomInvolution/Homotopy.lean      π₁ and π_k of Z(G) from Z̃(G)
RandomInvolution/BorsukUlam.lean    Theorem 3 and Corollary 5, deterministic halves
RandomInvolution/Collapse.lean      Lemma 27 and the path example
Audit.lean                          statements and axiom checks
scripts/verify.sh                   verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
