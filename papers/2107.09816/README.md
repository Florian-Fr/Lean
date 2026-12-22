# Coupled embeddability

> F. Frick and M. Harrison, *Coupled embeddability*,
> [arXiv:2107.09816](https://arxiv.org/abs/2107.09816).

The package formalizes Theorems 1.7 and 1.9, the bilinear, biskew and configuration-space results of
Section 2, and the combinatorial obstructions of Section 4. Section 3 covers Theorem 3.1 on
multijet transversality, Remark 3.2, Example 3.4 and Proposition 3.9 in local coordinates and
on products of smooth manifolds. The package includes Corollary 2.11 and the exact dimensions
of Corollary 4.9 for finite complexes and for the manifolds `ℝP²` and `ℂP²` paired with a sphere.
Results outside this scope are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CoupledEmbeddability`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Remark 1.5 | `corollary_2_4_polynomial` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Theorem 1.7(a), generic smooth coupled embeddings | `theorem_1_7_a` | [`Theorem17a.lean`](CoupledEmbeddability/Theorem17a.lean) |
| Theorem 1.7(a), decomposition-based embeddings | `theorem_1_7_a_decomposition` | [`Theorem17a.lean`](CoupledEmbeddability/Theorem17a.lean) |
| Theorem 1.7(b) | `theorem_1_7_b` | [`Theorem17b.lean`](CoupledEmbeddability/Theorem17b.lean) |
| Theorem 1.9, universal minimum | `theorem_1_9`, `theorem_1_9_embedding`, `theorem_1_9_upper` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean) |
| Theorem 1.9, simplex skeleta | `theorem_1_9_skeleton`, `theorem_1_9_skeleton_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Theorem 1.9, skeleton and triple join | `theorem_1_9_mixed`, `theorem_1_9_mixed_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Theorem 1.9, two triple joins | `theorem_1_9_join`, `theorem_1_9_join_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Lemma 2.1 | `lemma_2_1` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Lemma 2.2 | `lemma_2_2`, `lemma_2_2_complex` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Lemma 2.3 | `lemma_2_3` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Corollary 2.4 | `corollary_2_4`, `corollary_2_4_polynomial` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Proposition 2.5 | `proposition_2_5` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Corollary 2.6 | `corollary_2_6` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Corollary 2.7 | `corollary_2_7` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Lemma 2.9 | `lemma_2_9` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Remark 2.10 | `remark_2_10` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Corollary 2.11 | `corollary_2_11` | [`Manifolds.lean`](CoupledEmbeddability/Manifolds.lean) |
| Proposition 2.13 | `proposition_2_13` | [`Basic.lean`](CoupledEmbeddability/Basic.lean) |
| Theorem 3.1, multijet transversality | `theorem_3_1` | [`Multijet.lean`](CoupledEmbeddability/Multijet.lean) |
| Remark 3.2, dimension of the failure locus | `remark_3_2` | [`FailureLocus.lean`](CoupledEmbeddability/FailureLocus.lean) |
| Example 3.4 | `example_3_4` | [`ProjectiveManifolds.lean`](CoupledEmbeddability/ProjectiveManifolds.lean) |
| Proposition 3.9, in local coordinates | `proposition_3_9`, `proposition_3_9_at` | [`Local.lean`](CoupledEmbeddability/Local.lean) |
| Proposition 3.9, on products of smooth manifolds | `proposition_3_9_manifold`, `proposition_3_9_manifold_at` | [`LocalManifolds.lean`](CoupledEmbeddability/LocalManifolds.lean) |
| Lemma 4.2 (Ramos, cited) | `lemma_4_2` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Lemma 4.3 | `lemma_4_3` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Corollary 4.4 | `corollary_4_4` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Proposition 4.5 | `proposition_4_5`, `proposition_4_5_almost` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Lemma 4.6 | `lemma_4_6`, `lemma_4_6_coloring` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Theorem 4.7 | `theorem_4_7`, `theorem_4_7_coloring` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Corollary 4.8 | `corollary_4_8`, `corollary_4_8_coloring` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Corollary 4.9(1), six-vertex complex | `corollary_4_9_1`, `corollary_4_9_1_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Corollary 4.9(1), manifold `ℝP²` | `corollary_4_9_1_manifold` | [`ProjectiveManifolds.lean`](CoupledEmbeddability/ProjectiveManifolds.lean) |
| Corollary 4.9(2), nine-vertex complex | `corollary_4_9_2_multiple`, `corollary_4_9_2`, `corollary_4_9_2_lower_multiple`, `corollary_4_9_2_lower_nonmultiple` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Corollary 4.9(2), manifold `ℂP²` | `corollary_4_9_2_manifold_multiple`, `corollary_4_9_2_manifold`, `corollary_4_9_2_manifold_upper`, `corollary_4_9_2_manifold_upper_multiple` | [`ProjectiveManifolds.lean`](CoupledEmbeddability/ProjectiveManifolds.lean) |
| Corollary 4.9(3) | `corollary_4_9_3`, `corollary_4_9_3_embedding`, `corollary_4_9_3_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Corollary 4.9(4) | `corollary_4_9_4`, `corollary_4_9_4_embedding`, `corollary_4_9_4_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |
| Corollary 4.9(5), six-vertex complex | `corollary_4_9_5`, `corollary_4_9_5_lower` | [`Sharp.lean`](CoupledEmbeddability/Sharp.lean), [`Bounds.lean`](CoupledEmbeddability/Bounds.lean) |

**Not formalized:** Problems 1.2, 1.3, 1.4 and 1.8, which are questions; Remark 1.6, which cites
an embedding `ℝP² × ℝP³ → ℝ⁷` of Akhmetiev–Repovš–Skopenkov; Remark 2.8, which cites a nonsingular
biskew map of Gitler–Lam. In Section 3, Problem 3.3 is a question, Theorem 3.5 is a cited theorem
of Haefliger on smooth embeddings and Conjecture 3.6 is a conjecture.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Parallelogram equation | `TopComb.Coupled.rectangularDifference` | [`Basic.lean`](../../lib/TopComb/Coupled/Basic.lean) |
| Coupled embedding | `TopComb.Coupled.IsCoupledEmbedding`, `TopComb.Coupled.CoupledEmbeddable` | [`Basic.lean`](../../lib/TopComb/Coupled/Basic.lean) |
| Coupled almost-embedding | `TopComb.Coupled.IsCoupledAlmostEmbedding`, `TopComb.Coupled.CoupledAlmostEmbeddable` | [`Basic.lean`](../../lib/TopComb/Coupled/Basic.lean) |
| Axis-aligned parallelogram, as printed in Definitions 1.1 and 4.1 | `TopComb.Coupled.IsAxisAlignedParallelogram`, `TopComb.Coupled.IsDecompositionCoupledEmbedding`, `TopComb.Coupled.IsDecompositionCoupledAlmostEmbedding` | [`Basic.lean`](../../lib/TopComb/Coupled/Basic.lean) |
| Biskew map | `TopComb.Coupled.IsBiskew` | [`Biskew.lean`](../../lib/TopComb/Coupled/Biskew.lean) |
| Coupled `ℤ/2`-embedding | `TopComb.Coupled.IsCoupledZ2Embedding`, `TopComb.Coupled.CoupledZ2Embeddable` | [`Biskew.lean`](../../lib/TopComb/Coupled/Biskew.lean) |
| Complex with a sphere | `TopComb.Coupled.IsCoupledAlmostEmbeddingSphere`, `TopComb.Coupled.CoupledAlmostEmbeddableSphere` | [`Coindex.lean`](../../lib/TopComb/Coupled/Coindex.lean) |
| Finite complex and realization | `TopComb.Cx`, `TopComb.Cx.space` | [`Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| Embedding and almost-embedding spaces | `TopComb.Embedding.Emb`, `TopComb.Embedding.AEmb` | [`Spaces.lean`](../../lib/TopComb/Embedding/Spaces.lean) |
| Coindex at least `m` | `TopComb.CoindexGE` | [`Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| Nonfaces | `TopComb.Cx.nonfaces` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Kneser graph `KG(Σ)` of nonfaces | `TopComb.kneserGraph` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Join of three-point sets `[3]^{*(k+1)}` | `TopComb.Embedding.threeJoin` | [`Complexes.lean`](../../lib/TopComb/Embedding/Complexes.lean) |
| `Σ_{ℝP²}`, `Σ_{ℂP²}` | `TopComb.Embedding.rp2Six`, `TopComb.Embedding.cp2Nine` | [`ProjectiveComplexes.lean`](../../lib/TopComb/Embedding/ProjectiveComplexes.lean) |
| Section 3.1, configuration space `C` | `rectangleDomain` | [`GenericConfigurations.lean`](CoupledEmbeddability/GenericConfigurations.lean) |
| Section 3.1, `J`, `ψ_f` and `T_W` | `rectangleJetSpace`, `rectangleSection`, `TransverseMaps` | [`Multijet.lean`](CoupledEmbeddability/Multijet.lean) |
| Section 3.1, residual set | `TopComb.Multijet.ResidualGδ` | [`Generic.lean`](../../lib/TopComb/Manifold/Multijet/Generic.lean) |
| Remark 3.2, failure locus | `failureLocus` | [`FailureLocus.lean`](CoupledEmbeddability/FailureLocus.lean) |
| Definition 3.7, local coupled embedding | `IsLocalCoupledEmbeddingAt`, `IsLocalCoupledEmbedding` | [`Local.lean`](CoupledEmbeddability/Local.lean), [`LocalManifolds.lean`](CoupledEmbeddability/LocalManifolds.lean) |
| Definition 3.8, coupled nonsingular map | `IsCoupledNonsingularAt`, `mixedDeriv` | [`Local.lean`](CoupledEmbeddability/Local.lean) |
| Definition 3.8 on a product of smooth manifolds | `IsMfdCoupledNonsingularAt`, `IsCoupledNonsingular`, `writtenInProdCharts` | [`LocalManifolds.lean`](CoupledEmbeddability/LocalManifolds.lean) |

**Finite complexes.** `Cx N` uses the ground set `Fin (N+1)`. A point of `K.space` is a
nonnegative barycentric vector of total weight one whose support is a face of `K`. Disjoint
supports encode points in disjoint faces. A dimension bound `p` is `∀ s ∈ K.faces, s.card ≤ p+1`.
The `k`-skeleton of the simplex `Δ_{2k+2}` is `(Cx.full (2*k+2)).skel k`. For a complex on `n`
vertices the paper's `p = n - χ(KG(Σ)) - 2` is written `N = p+c+1`, for `K : Cx N` and a coloring
with `c` colors, in `theorem_4_7` (with `M = q+c₂+1`) and `corollary_4_8`. This expresses the
paper's nonnegative difference without truncated natural-number subtraction.

**Coupled embeddability.** The algebraic predicates concern rectangular differences of ordinary
functions. Their existence predicates require continuous maps. `corollary_2_4` takes a nonsingular
bilinear map and embeddings of the two factors as witnesses for the dimension bound. Exact
dimensions are expressed by `CoupledAlmostEmbeddable K L d ↔ D ≤ d`, or the corresponding
embedding or sphere predicate. Thus the statement includes both existence in dimension `D` and
nonexistence in every smaller dimension. In Corollary 4.9(2), `8⌈k/8⌉` is written `8*(k/8+1)` for
`8 ∤ k`. For a complex paired with a sphere, the condition uses
disjoint supports in the complex and distinct sphere points.

**Equivariance and coindex.** Biskew maps change sign under either antipode. Mixed-character
targets are ordered as `V₋₋`, `V₋₊`, `V₊₋`; the paper uses a permutation of these blocks.
`CoindexGE τ m` means that an equivariant map from the antipodal `m`-sphere to the space with
involution `τ` exists. Proposition 2.13 is stated for any such two sphere-map witnesses.

**Manifolds and projective planes.** Corollary 2.11 uses charted spaces modelled on Euclidean
spaces. `TauCeti.RealProjectiveSpace 2` is the antipodal quotient of `S²`, and
`TauCeti.ComplexProjectiveSpace 2` is the quotient of the unit sphere in `ℂ³` by unit scalars.
The maps `rp2Embedding` and `cp2Embedding` embed these spaces into `ℝ⁴` and `ℝ⁸`, respectively,
and `cp2Embedding7` embeds `ℂP²` into `ℝ⁷`.
The map `hemiIcosahedronMap` is a continuous injection from `rp2Six.space` to the real projective
plane. The map `KuehnelBanchoff.kuehnelBanchoffMap` from `cp2Nine.space` to the complex projective
plane is continuous and sends points with disjoint supports to different points
(`kuehnelBanchoffMap_ne`); this is what a coupled almost-embedding of `cp2Nine` with a sphere
requires. The paper instead uses that `cp2Nine` triangulates `ℂP²`.

**Multijet transversality.** Write a rectangle as `((x₁,x₂),(y₁,y₂))`. Its base lies in `C`
when `x₁ ≠ x₂` and `y₁ ≠ y₂`. Over this base the section has four values, at `(x₁,y₁)`,
`(x₂,y₂)`, `(x₁,y₂)` and `(x₂,y₁)` in that order. At each intersection with `W`,
`TransverseMaps` requires the differential of the section and the differential of the
inclusion of `W` to have images spanning the ambient tangent space. Both `C` and
`J = C × (ℝᵈ)⁴` are open in the corresponding products, so one can compute the differentials
there using the same formulas. `ResidualGδ` means equality with a countable intersection
of open dense sets, as in §3.1.

The map `parallelogramMap` takes a tuple to `z₁ + z₂ − z₃ − z₄`. Its zero set defines
`Σ` in the fibers. The failure locus consists of the rectangles in `C` mapped into `Σ`.
For `d ≤ 2(p+q)`, `remark_3_2` gives a dense residual set of maps for which this locus
admits a smooth atlas of dimension `n` with `n + d = 2(p+q)` and smoothly embedded
inclusion. It can be empty. This reading of the remark is confirmed by the author.

**Local coupled embeddings.** Definitions 3.7 and 3.8 and Proposition 3.9 are first stated in local
coordinates, for maps `f : ℝ^m × ℝ^n → ℝ^d`. `IsLocalCoupledEmbeddingAt f x y`, defined for maps on
any product of spaces, asks for neighborhoods `U` of `x` and `V` of `y` such that `f` has no
axis-aligned parallelogram with corners in `U × V`; every neighborhood of `(x, y)` contains such a
product. `mixedDeriv f x y u v` is the second derivative of `f` at `(x, y)` on the pair `(u, 0)`,
`(0, v)`, and `IsCoupledNonsingularAt f x y` asks that it be nonzero whenever `u ≠ 0` and `v ≠ 0`.

**Products of smooth manifolds.** The smooth manifolds `M` and `N` of dimensions `m` and `n` are
charted spaces modelled on `ℝ^m` and `ℝ^n` with `IsManifold 𝓘(ℝ, ℝ^m) ∞ M` and `IsManifold 𝓘(ℝ, ℝ^n)
∞ N`; a smooth map `M × N → ℝ^d` is `ContMDiff` of order `∞` for the product model.
`IsLocalCoupledEmbeddingAt f x y` applies to such maps, and `isLocalCoupledEmbeddingAt_iff_nhds`
shows that it is the printed condition on a single neighborhood of `(x, y)` in `M × N`;
`IsLocalCoupledEmbedding f` asks for it at every point. `IsMfdCoupledNonsingularAt m n f x y` asks
for charts `e` at `x` and `e'` at `y` of the maximal smooth atlases such that the coordinate
expression `writtenInProdCharts f e e'`, the map `z ↦ f (e.symm z.1, e'.symm z.2)`, is coupled
nonsingular at `(e x, e' y)`. For a map that is `C²` at `(x, y)` this then holds in every such pair
of charts (`isMfdCoupledNonsingularAt_iff_forall`), in particular in the preferred charts
`extChartAt` (`isMfdCoupledNonsingularAt_iff_extChartAt`): a change of charts precomposes the
coordinate expression with a product of transition maps, which changes the mixed second derivative
by their invertible first derivatives. On `ℝ^m × ℝ^n` the notion is the local one
(`isMfdCoupledNonsingularAt_iff_euclidean`). The dimensions are explicit arguments of
`IsMfdCoupledNonsingularAt` and `IsCoupledNonsingular`, which quantifies over all points. The
statement `proposition_3_9_manifold` follows from `proposition_3_9_at` in a pair of charts, since
charts are injective.

## Differences from the paper

**Definition 1.1.** The printed definition asks for a decomposition `ℝ^d = A ⊕ B`, not
necessarily orthogonal, with the edges `f(x₁,yⱼ) - f(x₂,yⱼ)` in `B` and the edges
`f(xᵢ,y₁) - f(xᵢ,y₂)` in `A`. `TopComb.Coupled.IsCoupledEmbedding` instead excludes every solution
of the parallelogram equation `f(x₁,y₁) + f(x₂,y₂) = f(x₁,y₂) + f(x₂,y₁)` with `x₁ ≠ x₂` and
`y₁ ≠ y₂`, including flat parallelograms whose two edge directions are nonzero and parallel. The
equation is what the proofs of Lemmas 2.3 and 2.9 and of Section 4 use. The printed decomposition
implies the equation (`IsAxisAlignedParallelogram.rectangularDifference_eq_zero`), so the
equation-based notion is the stronger one. Existence results, such as Corollary 2.4, the upper
bound of Theorem 1.9 and Corollary 4.9, therefore also hold for the printed definition:
`CoupledEmbeddable.exists_decomposition`, `CoupledAlmostEmbeddable.exists_decomposition` and
`CoupledAlmostEmbeddableSphere.exists_decomposition` give witnesses for
`IsDecompositionCoupledEmbedding` and its almost-embedding forms. Obstructions, such as
Corollaries 2.6, 4.4 and 4.8, Theorem 4.7 and the lower bounds, give a solution of the
parallelogram equation, possibly flat. The conditions `x₁ ≠ x₂` and `y₁ ≠ y₂`, which the paper
leaves implicit, are those of the set `C` of Section 3 and of `F₂(X) × F₂(Y)` in Lemma 2.9. This
reading is confirmed by the author.

**Theorem 1.7(a).** `theorem_1_7_a` gives a dense `Gδ` set in the weak Whitney `C^∞` topology,
which agrees with the strong Whitney topology for the compact source `M × N`. The proof applies
Sard's theorem directly to scalar bump perturbations of the rectangular difference. It uses the
equation-based notion described above. The decomposition-based embeddings also form a residual
set by `theorem_1_7_a_decomposition`.

**Theorem 1.7(b).** The dimensions are positive, `1 ≤ p` and `1 ≤ q`; confirmed by the author
(2026-12-18). The manifolds are encoded as for Theorem 1.7(a). The proof composes continuous
injections `M → ℝ^{2p}` and `N → ℝ^{2q}` with a nonsingular bilinear map from complex polynomial
multiplication, as printed. The injections come from the library's strong Whitney embedding
theorem up to smoothness, `TopComb.StrongWhitney.exists_continuous_injective_two_mul`.

**Theorem 1.9.** `theorem_1_9` and `theorem_1_9_embedding` quantify over finite complexes of
dimensions at most `p` and `q`. This convention is confirmed by the author.

**Corollary 2.4.** `corollary_2_4_polynomial` writes the two positive embedding dimensions as
`p+1` and `q+1`, and its target dimension is `p+q+1`. This convention is confirmed by the author.

**Remark 2.10.** The paper calls the slice differences embeddings. `remark_2_10` states that they
are injective; for a compact source, such as a finite complex, a continuous injective map into
`ℝ^d` is an embedding.

**Corollary 2.11.** The statement `corollary_2_11` assumes nonempty manifolds of positive
dimensions, as the paper implicitly does, written as charted spaces modelled on `ℝ^{p+1}` and
`ℝ^{q+1}`; the spheres are `S^p` and `S^q`. This convention is confirmed by the author.

**Theorem 3.1.** The paper takes smooth manifolds and a submanifold of `J`.
`theorem_3_1` uses finite-dimensional Hausdorff second countable smooth manifolds without
boundary. The inclusion of `W ⊆ J` is a smooth embedding into the ambient product.
The Whitney `C^∞` topology is TauCeti's strong topology, with a locally finite family
of compact chart sets, one finite derivative order per neighborhood and separate
positive tolerances. Neither source factor nor `W` needs to be compact for residuality.
These conventions are confirmed by the author.

**Proposition 3.9.** The printed definition of a coupled nonsingular map gives two formulations:
`∂²f/∂x_i∂y_j ≠ 0` for all `i, j` in some local coordinates, and the second derivative nonzero on
all pairs `(u,0)`, `(0,v)`. The local statements `proposition_3_9` and `proposition_3_9_at` use
the second, which the proof uses, for maps that are twice continuously differentiable on an open
subset of `ℝ^m × ℝ^n` or at a point. This reading is confirmed by the author.
`proposition_3_9_manifold`, for smooth maps on a product of smooth manifolds, and
`proposition_3_9_manifold_at`, for maps that are `C²` at the point, use the second formulation in
some pair of charts of the smooth structures of `M` and `N`. This reading is confirmed by the
author.

**Corollary 4.4.** `corollary_4_4` assumes positive simplex dimensions, written as `m+1` and
`n+1`. The binary condition is on `m,n`, and the target is `ℝ^(m+n)`. This convention is
confirmed by the author.

**Proposition 4.5.** `proposition_4_5` assumes that `X` is compact Hausdorff, so that the
continuous injective antipodal-difference slices are topological embeddings. The almost-embedding
version is stated for finite complexes. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Strong Whitney density and weak Whitney transversality | `theorem_3_1_dense`, `theorem_3_1_weak` | [`Multijet.lean`](CoupledEmbeddability/Multijet.lean) |
| Generic coupled embeddings on noncompact manifolds | `theorem_1_7_a_strong` | [`FailureLocus.lean`](CoupledEmbeddability/FailureLocus.lean) |
| Constraint obstructions for any proper colorings | `lemma_4_6_coloring`, `theorem_4_7_coloring`, `corollary_4_8_coloring` | [`Main.lean`](CoupledEmbeddability/Main.lean) |
| Embeddings of finite complexes on the stretched moment curve | `TopComb.Embedding.momentCurveMap_isEmbedding` | [`MomentCurve.lean`](../../lib/TopComb/Embedding/MomentCurve.lean) |
| Disjoint-face parallelogram for every map | `TopComb.Coupled.exists_discrete_parallelogram_of_coloring` | [`TestMap.lean`](../../lib/TopComb/Coupled/TestMap.lean) |
| Bilinear coupled injectivity in all dimensions | `TopComb.Coupled.isCoupledEmbedding_bilinear_iff` | [`Constructions.lean`](../../lib/TopComb/Coupled/Constructions.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Coupled`: rectangular differences, the printed decomposition, bilinear constructions,
  configuration maps, embedding-space coindex and the two-complex test map;
* `TopComb.Embedding`: embedding spaces, nonsingular bilinear maps (polynomial and Hurwitz–Radon
  multiplications), nonface constraint maps, the explicit complexes, the stretched moment curve,
  sphere configurations in manifold charts, the projective-plane embeddings and the continuous
  maps `hemiIcosahedronMap` and `KuehnelBanchoff.kuehnelBanchoffMap` from the six- and nine-vertex
  complexes to `ℝP²` and `ℂP²`;
* `TopComb.Kneser`: `kneserGraph`, `Cx.nonfaces` and the colorability lemmas
  `familyColorable_two_iff` and `familyColorable_zero_iff`;
* `TopComb.Index.Products.Hopf`: `hopf` and `ramos_mixed`, with the binary-digit criterion
  `TopComb.DisjointBits` and `DisjointBits.two_mul`;
* `TopComb.Index.Crosspolytope`: the antipodal map of a sphere into a deleted join;
* `TopComb.Por.StretchedSeq`: `affineIndependent_stretchedPts`;
* `TopComb.Manifold.ProductCharts`: coordinate expressions in pairs of charts, transition maps
  and the mixed second derivative of `g ∘ (α × β)` (`fderiv_fderiv_prodMap_apply`);
* TauCeti's transition maps of charts (`contDiffAt_symm_trans_of_mem_maximalAtlas`,
  `exists_hasFDerivAt_symm_trans`);
* `TopComb.Multijet` supplies finite interpolation, transversality for ordered evaluations,
  the Baire property of both Whitney topologies and the dimension of regular zero sets.
* TauCeti supplies the manifold Sard theorem, regular level manifolds, the Whitney topologies
  and their agreement on compact sources.
* Mathlib's Tietze extension theorem; Mathlib's smooth manifolds (`IsManifold`, `ContMDiff`,
  maximal atlases).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also checks
[`Coupled.lean`](../../lib/Audit/Coupled.lean),
[`ProductCharts.lean`](../../lib/Audit/ProductCharts.lean) and
[`Multijet.lean`](../../lib/Audit/Multijet.lean), and replays the shared modules in
`TopComb/Coupled/`, `TopComb/Manifold/ProductCharts.lean` and `TopComb/Manifold/Multijet/`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
CoupledEmbeddability.lean                       package imports
CoupledEmbeddability/Basic.lean                 bilinear, biskew and configuration-space results
CoupledEmbeddability/Manifolds.lean             sphere maps from manifold charts
CoupledEmbeddability/Local.lean                 local coupled embeddings
CoupledEmbeddability/LocalManifolds.lean        local coupled embeddings of products of manifolds
CoupledEmbeddability/Theorem17a.lean            generic smooth coupled embeddings
CoupledEmbeddability/Theorem17b.lean            coupled embeddings by polynomial multiplication
CoupledEmbeddability/Multijet.lean              transversality of the four-value section
CoupledEmbeddability/FailureLocus.lean          dimension of the rectangle failure locus
CoupledEmbeddability/Generic*.lean              rectangle configurations, perturbations and Whitney topology
CoupledEmbeddability/Main.lean                  coloring constraints and embedding-space coindex
CoupledEmbeddability/Bounds.lean                dimension lower bounds
CoupledEmbeddability/Sharp.lean                 exact and universal dimensions
CoupledEmbeddability/ProjectiveManifolds.lean   coupled embeddings of projective planes
Audit.lean                                      statements and axiom checks
scripts/verify.sh                               verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
