# Vertex numbers of simplicial complexes with free abelian fundamental group

> F. Frick, M. Superdock, *Vertex numbers of simplicial complexes with free abelian fundamental
> group*, [arXiv:2109.11952](https://arxiv.org/abs/2109.11952).

The formalization follows version 1 of the paper. It covers Theorem 1.1 and Section 2: the
complexes `W_n` and their fundamental group (Lemma 2.2), spurs and their collapse (Lemmas 2.5 and
2.6), and Lemma 2.7 and Theorem 2.8 for a given orthogonal pair of 1-factorizations. From
Section 3 it covers Lemmas 3.2 and 3.3, Epstein's inequality for `ℤⁿ`, Proposition 3.5,
Lemmas 3.8–3.10, Lemma 3.13, Corollary 3.14, Lemmas 3.15 and 3.16 and Theorems 3.19–3.21, the
bounds with explicit constants; the remaining results are listed under "Not formalized".
Fundamental groups are those of the geometric realization, computed through edge-path groups (see
"Definitions"), and Lemma 3.13, Corollary 3.14 and Lemma 3.15 carry an additional hypothesis on
the relations (see "Differences from the paper").

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FreeAbelianPi1`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1(a), with `6n + 1` vertices | `theorem_1_1_a` | [`UpperBound.lean`](FreeAbelianPi1/UpperBound.lean) |
| Theorem 1.1(b) | `theorem_1_1_b` | [`LowerBound.lean`](FreeAbelianPi1/LowerBound.lean) |
| Section 2, `W_n` has `n² + n + 1` vertices | `card_wVertex` | [`WComplex.lean`](FreeAbelianPi1/WComplex.lean) |
| Lemma 2.2 | `lemma_2_2`, `edgePathGroupWEquiv` | [`WFundamentalGroup.lean`](FreeAbelianPi1/WFundamentalGroup.lean) |
| Lemma 2.5, the collapse is simplicial | `lemma_2_5_injOn`, `lemma_2_5_faces` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| Lemma 2.5, `π₁(X) ≅ π₁(X / S)` | `lemma_2_5`, `IsSpur.collapseEdgePathEquiv` | [`Collapse.lean`](FreeAbelianPi1/Collapse.lean) |
| Lemma 2.6(a) | `lemma_2_6_a` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| Lemma 2.6(b) | `lemma_2_6_b` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| Lemma 2.7, for `W_{2n}` | `lemma_2_7_even` | [`Factorization.lean`](FreeAbelianPi1/Factorization.lean) |
| Lemma 2.7, for `W_{2n−1}` | `lemma_2_7_odd` | [`Factorization.lean`](FreeAbelianPi1/Factorization.lean) |
| Theorem 2.8, collapsing compatible spurs one by one | `exists_collapse_list` | [`UpperBound.lean`](FreeAbelianPi1/UpperBound.lean) |
| Theorem 2.8, `ℤ^{2n}` on `8n − 1` vertices | `theorem_2_8_even` | [`UpperBound.lean`](FreeAbelianPi1/UpperBound.lean) |
| Theorem 2.8, `ℤ^{2n−1}` on `8n − 3` vertices | `theorem_2_8_odd` | [`UpperBound.lean`](FreeAbelianPi1/UpperBound.lean) |
| Lemma 3.2 | `lemma_3_2` | [`NormalForm.lean`](FreeAbelianPi1/NormalForm.lean) |
| Lemma 3.3 | `lemma_3_3` | [`Presentation.lean`](FreeAbelianPi1/Presentation.lean) |
| Section 3, Epstein's inequality for `ℤⁿ` | `TopComb.choose_two_add_card_le_card_add` | [`FreeAbelianDeficiency.lean`](../../lib/TopComb/GroupTheory/FreeAbelianDeficiency.lean) |
| Section 3, `def ℤⁿ = n − C(n, 2)` | `TopComb.deficiency_multiplicative_fin_int`, `TopComb.commRelsEquiv` | [`FreeAbelianDeficiency.lean`](../../lib/TopComb/GroupTheory/FreeAbelianDeficiency.lean) |
| Section 3, `\|S\| ≥ n` and `\|R\| ≥ C(n, 2)` for presentations of `ℤⁿ` | `TopComb.le_card`, `ThreePres.choose_two_le_card` | [`FreeAbelianDeficiency.lean`](../../lib/TopComb/GroupTheory/FreeAbelianDeficiency.lean), [`Presentation.lean`](FreeAbelianPi1/Presentation.lean) |
| Proposition 3.5 | `proposition_3_5` | [`Presentation.lean`](FreeAbelianPi1/Presentation.lean) |
| Lemma 3.8 | `ThreePres.lemma_3_8` | [`Tietze.lean`](FreeAbelianPi1/Tietze.lean) |
| Lemma 3.9 | `ThreePres.lemma_3_9` | [`Tietze.lean`](FreeAbelianPi1/Tietze.lean) |
| Lemma 3.10 | `ThreePres.lemma_3_10` | [`Tietze.lean`](FreeAbelianPi1/Tietze.lean) |
| Lemma 3.13 | `ThreePres.lemma_3_13` | [`Critical.lean`](FreeAbelianPi1/Critical.lean) |
| Corollary 3.14 | `ThreePres.corollary_3_14` | [`Critical.lean`](FreeAbelianPi1/Critical.lean) |
| Lemma 3.15 | `ThreePres.lemma_3_15` | [`Sparse.lean`](FreeAbelianPi1/Sparse.lean) |
| Lemma 3.15, for `\|S\|` minimal and relations with nonempty normal form | `ThreePres.lemma_3_15_of_minimal` | [`Sparse.lean`](FreeAbelianPi1/Sparse.lean) |
| Lemma 3.16 | `ThreePres.lemma_3_16` | [`Sparse.lean`](FreeAbelianPi1/Sparse.lean) |
| Theorem 3.19 | `theorem_3_19` | [`Hypergraph.lean`](FreeAbelianPi1/Hypergraph.lean) |
| Theorem 3.19, with `\|E\| − \|E'\| ≤ λ\|V\|` for every `V` | `theorem_3_19_le` | [`Hypergraph.lean`](FreeAbelianPi1/Hypergraph.lean) |
| Theorem 3.20 | `ThreePres.theorem_3_20`, `ThreePres.theorem_3_20'` | [`LowerBound.lean`](FreeAbelianPi1/LowerBound.lean) |
| Theorem 3.21 | `theorem_3_21` | [`LowerBound.lean`](FreeAbelianPi1/LowerBound.lean) |

**Not formalized:** Question 1.2, which is open; Remark 3.7 (Tietze, cited), which no formal
proof uses: the proofs of Lemmas 3.8, 3.9, 3.15 and 3.16 construct the isomorphisms of presented
groups directly; Definition 3.17 and Theorem 3.18 (Dvir, Saraf and Wigderson,
cited) in the affine form quoted, since Theorem 3.19 uses their linear form; the existence of an
orthogonal pair of 1-factorizations of `K_{2n}` for `n ≠ 2, 3` (Mullin and Wallis, cited), a
construction from design theory, which Lemma 2.7 and Theorem 2.8 take as a hypothesis
(`OrthogonalPair`); and Epstein's inequality for groups other than `ℤⁿ`, which the paper uses only
for `ℤⁿ`.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 2.1, the complex `W_n` | `W`, `WVertex` | [`WComplex.lean`](FreeAbelianPi1/WComplex.lean) |
| Definition 2.3, spur | `IsSpur` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| Definition 2.4, compatible spurs | `Compatible` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| Lemma 2.5, the collapse `X / S` | `collapse`, `collapseMap` | [`Spur.lean`](FreeAbelianPi1/Spur.lean) |
| fundamental group `π₁(X)` | `FundamentalGroup (Realization X) (vertex X v₀)` | TauCeti, Mathlib |
| edge-path group | `AbstractSimplicialComplex.EdgePathGroup` | [`Basic.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/EdgePathGroup/Basic.lean) |
| 1-factorization, orthogonal pair | `IsMatchingColoring`, `IsOrthogonal`, `OrthogonalPair` | [`Factorization.lean`](FreeAbelianPi1/Factorization.lean) |
| Definition 3.1, 3-presentation, normal form | `ThreePres`, `Word3`, `Word3.IsNormal` | [`NormalForm.lean`](FreeAbelianPi1/NormalForm.lean) |
| Definition 3.4, deficiency | `TopComb.deficiency` | [`FreeAbelianDeficiency.lean`](../../lib/TopComb/GroupTheory/FreeAbelianDeficiency.lean) |
| Definition 3.6, dimension | `ThreePres.dimS`, `ThreePres.dimR` | [`Critical.lean`](FreeAbelianPi1/Critical.lean) |
| Lemmas 3.8 and 3.9, the rewritten relations | `Word3.dropGen`, `Word3.mergeGen` | [`Tietze.lean`](FreeAbelianPi1/Tietze.lean) |
| Lemmas 3.15 and 3.16, renaming and deleting generators | `Word3.map`, `dropGens` | [`Sparse.lean`](FreeAbelianPi1/Sparse.lean) |
| Definition 3.11, `R'[S']` | `ThreePres.relsOn` | [`Critical.lean`](FreeAbelianPi1/Critical.lean) |
| Definition 3.12, sparse and critical sets | `ThreePres.SparseOn`, `ThreePres.Sparse`, `ThreePres.Critical` | [`Critical.lean`](FreeAbelianPi1/Critical.lean) |
| Definition 3.17, `δ`-SG configuration (linear form) | `PaperLib.Configuration.IsDeltaLinearSGConfig` | [`SylvesterGallai.lean`](../../lib/Vendor/PaperLib/Combinatorics/Configuration/SylvesterGallai.lean) |
| Theorem 3.19, hypergraph of planar triples | `IsPlanarHypergraph` | [`Hypergraph.lean`](FreeAbelianPi1/Hypergraph.lean) |

**The complexes `W_n`.** Indices start at `0`: `v i k` is the paper's `v_{i+1,k+1}`, and `w p k`,
for a pair `p = (i, j)` with `i < j` (`TopComb.LtPair n`), is `w_{i+1,j+1,k+1}`. The 14 triangles
of the torus diagram in Definition 2.1 are listed once on seven local vertices (`blockTriangles`)
and placed on each pair by `blockVertex p`. The faces of `W n` are the nonempty subsets of these
triangles and of the edges `u v_{i,1}`, `v_{i,1} v_{i,2}`, `v_{i,2} u`; as in every Mathlib
abstract simplicial complex, every vertex is a face.

**The collapse.** `collapse S X` has vertex type `Option {v // v ∉ S}`: the vertex `none` is the
vertex `w` of Lemma 2.5, and the faces are the images of the faces of `X` under `collapseMap S`.
It is defined for every finite set `S`; Lemma 2.5 describes it for a spur. The vertex `none` is
kept even for an empty spur, so the complexes of `theorem_1_1_a`, and of `theorem_2_8_odd` for
`n = 1`, have isolated vertices besides the component of `u`; the vertex counts include them.

**Fundamental groups.** `π₁(X)` is the fundamental group of TauCeti's geometric realization
`Realization X` at a vertex `vertex X v₀`: at `u` for `W_n` and for spurs, and at an arbitrary
vertex in Lemma 3.3 and Proposition 3.5. The proofs compute the combinatorial edge-path group
`X.EdgePathGroup v₀`, identified with it by `edgePathGroupMulEquivFundamentalGroup` (Spanier's
theorem, vendored from PaperLib). The group `ℤⁿ` is `Multiplicative (Fin n → ℤ)`.

**1-factorizations.** A 1-factorization of `K_{2n}` is an edge colouring
`c : LtPair (2n) → Fin (2n − 1)` in which edges of equal colour are disjoint
(`IsMatchingColoring`); its colour classes are perfect matchings
(`IsMatchingColoring.card_filter_eq`). Two colourings are orthogonal (`IsOrthogonal`) if no two
distinct edges have equal colours under both.

**3-presentations.** A relation is a list of at most three syllables `(g, a)`, read as `g^a`
(`Word3`); generators may repeat and exponents may vanish, as in Definition 3.1. A 3-presentation
of `G` (`ThreePres G`) is a finite type `S` of generators, a finite set `R` of such words and an
isomorphism from the presented group to `G`. Writing `r` in normal form means finding a normal
word conjugate to `r` in the free group.

**Lemmas 3.8–3.10.** The 3-presentation `⟨S' | R'⟩ ≅ ℤⁿ` they produce is an isomorphism `ψ`
from the group presented by the rewritten relations (`R.image (Word3.dropGen g)`,
`R.image (Word3.mergeGen g h a b)`) to `ℤⁿ`. In Lemma 3.8, `S' = {x // x ≠ g}`; in Lemma 3.9,
`S' = Option {x // x ≠ g ∧ x ≠ h}`, whose element `none` is the fresh generator `i`. Minimality of
`|S|` in Lemma 3.10 is minimality of `Fintype.card S` among all 3-presentations of `ℤⁿ`.

**Lemmas 3.15 and 3.16.** In Lemma 3.15 the partition `R = R_s ⊔ R_e ⊔ R_o` is given by three
finsets with union `R` that are pairwise disjoint, and the generators `g, h, i` of the normal form
of `r ∈ R_e` are `Word3.supp r`. The new generators are `S' = S ⊕ (C × Fin 3)`, with `S`
embedded by `ι = Sum.inl`; a relation `r` of `R_o` is in `R'` as `r.map ι`. In Lemma 3.16 the
relations `R''` are the image of `R ∪ {w₁, …, w_d}` under the homomorphism
`dropGens S' : F(S) → F(S ∖ S')` that deletes the generators of `S'` (`g ↦ 1` for `g ∈ S'`), and
`S ∖ S'` is the subtype `{x // x ∉ S'}`; the added relations `wᵢ` are words of the free group,
so the result is a presentation, not a 3-presentation, as in the paper.

**Dimension and `R'[S']`.** For a 3-presentation of `ℤⁿ`, `dimS S'` is the dimension of the real
span of the vectors `φ(g)`, `g ∈ S'`. The generators of a normal form of `r` are those whose
exponent sum in `r` is nonzero (`gens_eq_supp_of_isConj`); this set, `Word3.supp r`, defines
`dim r` and `R'[S']`.

**Deficiency.** `TopComb.deficiency G` is the supremum in `ℤ` of `k − |R|` over finite
presentations `⟨Fin k | R⟩` of `G`.

**Planar hypergraphs.** The hypergraph `(V, E)` of Theorem 3.19 is a finite set `F` of vectors in
a vector space over a field of characteristic zero (for the paper, `ℝ^d`) with a family
`e : ι → Finset E` of triples, so that triples may repeat. `IsPlanarHypergraph K F e` says that
the points are nonzero and pairwise non-collinear, that each triple consists of three points of
`F` spanning a plane, and that every `L ⊆ F` spanning a plane contains at most `|L| − 1` triples.

## Differences from the paper

**Theorem 1.1(a).** The bound `O(n)` is stated with the explicit count of exactly `6n + 1`
vertices (`theorem_1_1_a`), which is stronger.

**Theorem 1.1(b).** The bound `Ω(n^{3/4})` is stated as `n³ ≤ 26k⁴` for a complex on `k`
vertices with `π₁ ≅ ℤⁿ` (`theorem_1_1_b`).

**Lemma 2.5.** The first statement, that the identifications produce a simplicial complex, is
formalized as follows: `collapseMap S` is injective on every face of `X` (`lemma_2_5_injOn`), and
two distinct faces with the same image are `{v}, {v'}` or `{u, v}, {u, v'}` with `v, v' ∈ S`
(`lemma_2_5_faces`).

**Lemma 2.7.** The statement assumes an orthogonal pair of 1-factorizations of `K_{2n}`
(`OrthogonalPair n`), whose existence for `n ≠ 2, 3` the paper cites from Mullin and Wallis. The
spurs are indexed by `Fin 2 × Fin (2n − 1)`; the partition of the vertices `w_{i,j,k}` is stated
as: each spur consists of such vertices, each such vertex lies in a spur, and distinct spurs are
compatible, hence disjoint. This version is confirmed by the author.

**Theorem 2.8.** As in Lemma 2.7, the statement assumes an orthogonal pair of 1-factorizations
of `K_{2n}` (`OrthogonalPair n`) in place of `n ≠ 2, 3`, and `n ≥ 1`. This version is confirmed by
the author.

**Lemma 3.2.** Uniqueness up to the listed conjugacies is stated as: the syllable lists of any two
normal forms conjugate to `r` are cyclic rotations of each other.

**Epstein's inequality (Section 3).** The paper quotes `def G ≤ rank H₁(G) − s(H₂(G))` and uses it
for `G = ℤⁿ`. The library proves this case directly: `C(n, 2) + |S| ≤ |R| + n` for every finite
presentation `⟨S | R⟩` of `ℤⁿ` (`TopComb.choose_two_add_card_le_card_add`), and
`def ℤⁿ = n − C(n, 2)` (`TopComb.deficiency_multiplicative_fin_int`). This version is confirmed
by the author.

**Proposition 3.5.** The bound `Ω(n^{2/3})` is stated through the inequalities of its proof: a
complex on `k` vertices with `π₁ ≅ ℤⁿ` has `C(n, 2) ≤ C(k, 3)`, hence `3n(n − 1) ≤ k³`
(`proposition_3_5`).

**Lemma 3.9.** The hypothesis `a, b ≠ 0` is not needed and not assumed. The statement also
records that `ψ` agrees with `φ` on the generators other than `g`, `h` and sends `i^b`, `i^{-a}`
to `φ(g)`, `φ(h)`; likewise `ψ` agrees with `φ` on `S ∖ {g}` in Lemma 3.8.

**Lemma 3.10.** A nonempty relation is read as a relation whose normal form is not the empty
word, that is, `r ≠ 1` in the free group (`hne`); a word such as `g⁰` has the empty normal form.
This reading is confirmed by the author.

**Lemma 3.13 and Corollary 3.14.** The paper assumes that `|S|` is minimal, so that Lemma 3.10
applies: every nonempty relation has dimension two. `ThreePres.lemma_3_13` and
`ThreePres.corollary_3_14` assume instead that every relation of `R` has dimension two (`hdim`).
This excludes relations whose normal form is the empty word: such a relation lies in `R[S']` for
every `S'`, so that `R[S'] ∩ R[S''] ≠ ∅` for all `S'`, `S''`. This convention is confirmed by the
author. The set `R'` need not be a subset of `R`, and property (2) of Corollary 3.14 is stated for
distinct members of `C`.

**Lemma 3.15.** As in Lemma 3.13, `ThreePres.lemma_3_15` assumes that every relation of `R` has
dimension two (`hdim`) in place of the minimality of `|S|`. `ThreePres.lemma_3_15_of_minimal`
assumes the minimality of `|S|` and that no relation of `R` has the empty word as normal form
(`r ≠ 1` in the free group), and derives `hdim` from Lemma 3.10. Definition 3.1 allows the empty
relation `⟨⟩`, and a relation whose normal form is the empty word lies in `R_s[S'']` for every
`S''`; with such a relation in `R_s` the count can differ. For example, with `⟨⟩` added to the
presentation of `ℤ³` after Definition 3.1 (where `|S| = 6` is minimal), `R_s` consisting of `⟨⟩`
and the relations `gᵢgⱼhᵢⱼ`, `R_e` of the relations `gⱼgᵢhᵢⱼ` and `R_o = ∅`, the count would give
`|R'| − |S'| = −2`, while Epstein's bound gives at least `C(3, 2) − 3 = 0`. This convention is
confirmed by the author. The statement also records that the new isomorphism agrees with `φ` on
`S`.

**Theorem 3.19.** The paper obtains `dim(span V') ≤ 12|V|/λ` from the affine bound `12/δ` of
Theorem 3.18. `theorem_3_19` has `13|V|/λ`: it uses the linear form of the bound of Dvir, Saraf and
Wigderson, vendored from PaperLib, by which a `δ`-SG configuration of nonzero, pairwise
non-collinear vectors spans at most `13/δ` dimensions
(`PaperLib.Configuration.dvir_saraf_wigderson_linear_sg_finrank_le`). This version is confirmed
by the author. `theorem_3_19` assumes `V ≠ ∅`, as the paper implicitly does. This convention is
confirmed by the author. The sparsity hypothesis is required for the subsets `V'` spanning a
plane; a subset of smaller dimension contains no triple.

**Theorem 3.20.** The bound `|S| = Ω(n^{3/2})` is stated through explicit inequalities:
`n (C(n, 2) − C(⌊n/2⌋, 2)) ≤ 26|S|²` (`ThreePres.theorem_3_20`), hence `3n³ ≤ 208|S|² + 4n²`
(`ThreePres.theorem_3_20'`). The constant `26` takes the place of `c = 24` in the proof and
matches the constant `13` of Theorem 3.19. This version is confirmed by the author.

**Theorem 3.21.** The bound `Ω(n^{3/4})` is stated as `3n³ ≤ 52k⁴ + 4n²` for a complex on `k`
vertices with `π₁ ≅ ℤⁿ` (`theorem_3_21`).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.GroupTheory.FreeAbelianDeficiency`: pairs `i < j` (`TopComb.LtPair`), the free
  nilpotent group of class two (`TopComb.Heis`), Epstein's inequality for `ℤⁿ`
  (`TopComb.choose_two_add_card_le_card_add`, `TopComb.le_card`) and the linear algebra behind it
  (`TopComb.exists_presLin`), the deficiency of `ℤⁿ`, and the criterion
  `TopComb.bijective_of_commute_of_closure_eq_top` for maps onto `ℤⁿ`;
* `TopComb.LinAlg.IntegerLattice`: the rank of the lattice spanned by a set of integer vectors
  equals the dimension of its real span (`TopComb.finrank_span_int_eq`), and a surjection
  `ℤⁿ → ℤ^{n − d}` whose kernel is the saturated lattice `U ∩ ℤⁿ` of a `d`-dimensional span `U`,
  with `d` generators of `U ∩ ℤⁿ` (`TopComb.exists_proj_ker_eq`);
* `TopComb.Simplicial.EdgePathCocycle`: the homomorphism of a cocycle
  (`TopComb.IsEdgeCocycle.edgePathGroupHom`), maps of edge-path groups induced by simplicial maps
  (`TopComb.IsSimplicialVertexMap.edgePathGroupHom`), and path systems with their generating loops
  (`TopComb.EdgePathSystem.elem`, `TopComb.EdgePathSystem.mem_of_forall_elem_mem`);
* `TopComb.Simplicial.EdgePathPresentation`: the presentation of the edge-path group by the edges
  outside a spanning tree and the triangle relations (`TopComb.edgePresentationEquiv`);
* vendored code: edge-path groups and Spanier's theorem, and the linear Sylvester–Gallai bound of
  Dvir, Saraf and Wigderson, from PaperLib in `lib/Vendor/`
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE));
* TauCeti's geometric realization and Mathlib's abstract simplicial complexes and presented
  groups.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audit
[`Presentations.lean`](../../lib/Audit/Presentations.lean) and replays the library modules listed
under "Dependencies", including the vendored modules.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
FreeAbelianPi1/Spur.lean               spurs, compatible spurs, the collapse X / S (Lemmas 2.5, 2.6)
FreeAbelianPi1/Collapse.lean           collapsing a spur preserves the fundamental group (Lemma 2.5)
FreeAbelianPi1/WComplex.lean           the complexes W_n (Definition 2.1)
FreeAbelianPi1/WFundamentalGroup.lean  the fundamental group of W_n (Lemma 2.2)
FreeAbelianPi1/Factorization.lean      1-factorizations and the spurs of Lemma 2.7
FreeAbelianPi1/UpperBound.lean         iterated collapse (Theorem 2.8, Theorem 1.1(a))
FreeAbelianPi1/NormalForm.lean         3-presentations and normal forms (Definition 3.1, Lemma 3.2)
FreeAbelianPi1/Presentation.lean       3-presentations from complexes (Lemma 3.3, Proposition 3.5)
FreeAbelianPi1/Critical.lean           dimension, sparse and critical sets (Lemma 3.13, Cor. 3.14)
FreeAbelianPi1/Tietze.lean             removing generators (Lemmas 3.8–3.10)
FreeAbelianPi1/Sparse.lean             replacing sparse relations, quotients (Lemmas 3.15, 3.16)
FreeAbelianPi1/Hypergraph.lean         planar hypergraphs (Theorem 3.19)
FreeAbelianPi1/LowerBound.lean         the lower bound (Theorems 3.20, 3.21, 1.1(b))
Audit.lean                             statements and axiom checks
scripts/verify.sh                      verification of this package
verification.log                       output of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
