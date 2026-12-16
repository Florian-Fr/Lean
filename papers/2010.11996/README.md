# Spaces of embeddings: Nonsingular bilinear maps, chirality, and their generalizations

> F. Frick and M. Harrison, *Spaces of embeddings: Nonsingular bilinear maps, chirality, and their
> generalizations*, [arXiv:2010.11996](https://arxiv.org/abs/2010.11996).

The package formalizes Theorems 1.5 and 4.1, all lemmas, Proposition 3.2, Corollaries 1.2, 1.3,
1.4, 5.3 and 5.5, Remark 6.1 and every row of Figure 1, with the unnumbered claims of Sections 1,
2 and 5 on free actions, chirality and configuration spaces of manifolds, including the chirality
of embeddings `ℝP² → ℝ⁴` and `ℂP² → ℝ⁷`. Corollary 1.1 is formalized for the manifolds `ℝP²` and
`ℂP²` and for the six- and nine-vertex complexes. Corollary 5.3 is stated with an additional
hypothesis, an embedding of `M` into `ℝ^{p+1}`; see "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SpacesOfEmbeddings`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Section 1, free action on `Emb_ℓ` | `emb_action_free_iff` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Section 1, odd `d` and chirality | `coindexGE_one_emb_odd`, `section_1_odd` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Section 1.1, chirality of `ℝP² → ℝ⁴` | `rp2_embeddings_chiral`, `rp2_embeddings_not_isotopic_mirror` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Section 1.1, chirality of `ℂP² → ℝ⁷` | `cp2_embeddings_chiral`, `cp2_embeddings_not_isotopic_mirror` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Corollary 1.1, manifold `ℝP²` | `corollary_1_1_rp2_manifold` | [`Projective.lean`](SpacesOfEmbeddings/Projective.lean) |
| Corollary 1.1, manifold `ℂP²` | `corollary_1_1_cp2_manifold` | [`Projective.lean`](SpacesOfEmbeddings/Projective.lean) |
| Corollary 1.1, manifold `ℂP²`, lower bounds | `corollary_1_1_cp2_manifold_lower_full`, `corollary_1_1_cp2_manifold_lower` | [`Projective.lean`](SpacesOfEmbeddings/Projective.lean) |
| Corollary 1.1, six-vertex complex | `corollary_1_1_rp2` | [`Projective.lean`](SpacesOfEmbeddings/Projective.lean) |
| Corollary 1.1, nine-vertex complex | `corollary_1_1_cp2` | [`Projective.lean`](SpacesOfEmbeddings/Projective.lean) |
| Corollary 1.2, six-vertex complex | `corollary_1_2_rp2`, `corollary_1_2_rp2_not_one`, `corollary_1_2_rp2_path` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Corollary 1.2, nine-vertex complex | `corollary_1_2_cp2`, `corollary_1_2_cp2_not_one`, `corollary_1_2_cp2_path` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Corollary 1.3, simplex skeleton | `corollary_1_3_skeleton`, `corollary_1_3_skeleton_not_one`, `corollary_1_3_skeleton_path` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Corollary 1.3, join of triples | `corollary_1_3_join`, `corollary_1_3_join_not_one`, `corollary_1_3_join_path` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Corollary 1.4 | `corollary_1_4` | [`Bounds.lean`](SpacesOfEmbeddings/Bounds.lean) |
| Theorem 1.5 | `theorem_1_5`, `theorem_1_5_emb` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Section 2, chirality and `coind Emb_1` | `embeddings_chiral_iff` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Lemma 2.1, compact-open paths | `lemma_2_1` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Lemma 2.1, jointly continuous isotopies | `lemma_2_1_isotopy_mp`, `lemma_2_1_isotopy_mpr` | [`Isotopy.lean`](SpacesOfEmbeddings/Isotopy.lean) |
| Section 2, complete graphs `K_n`, `n ≥ 5` | `completeGraph_not_joined_mirror` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Lemma 3.1(a), (e), (f) | `lemma_3_1_a`, `lemma_3_1_e`, `lemma_3_1_f` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Lemma 3.1(b), (c), (d), (g) | `lemma_3_1_b`, `lemma_3_1_c`, `lemma_3_1_d`, `lemma_3_1_g` | [`DivisionAlgebra.lean`](SpacesOfEmbeddings/DivisionAlgebra.lean) |
| Proposition 3.2 | `proposition_3_2` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Lemma 3.3 | `lemma_3_3` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Theorem 4.1 | `theorem_4_1` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Lemma 5.1 | `lemma_5_1`, `lemma_5_1_bound` | [`Basic.lean`](SpacesOfEmbeddings/Basic.lean) |
| Lemma 5.2 | `lemma_5_2_map`, `lemma_5_2` | [`Configuration.lean`](SpacesOfEmbeddings/Configuration.lean) |
| Section 5, `F₂(M)` of a manifold | `manifold_config2_coindex` | [`Configuration.lean`](SpacesOfEmbeddings/Configuration.lean) |
| Corollary 5.3 | `corollary_5_3`, `corollary_5_3_manifold` | [`Configuration.lean`](SpacesOfEmbeddings/Configuration.lean) |
| Corollary 5.3, spheres | `corollary_5_3_sphere` | [`Bounds.lean`](SpacesOfEmbeddings/Bounds.lean) |
| Lemma 5.4 | `lemma_5_4` | [`Smooth.lean`](SpacesOfEmbeddings/Smooth.lean) |
| Corollary 5.5 | `corollary_5_5` | [`Smooth.lean`](SpacesOfEmbeddings/Smooth.lean) |
| Remark 6.1 | `remark_6_1` | [`Remarks.lean`](SpacesOfEmbeddings/Remarks.lean) |
| Figure 1 | `figure_1_row`, `figure_1` | [`Figure.lean`](SpacesOfEmbeddings/Figure.lean) |

**Not formalized:** the cited facts of Remark 6.1 (the 15-vertex triangulations of Brehm and
Kühnel, Lutz's count, the cohomology of these manifolds, the Brehm–Kühnel conjecture and the
theorem of Arnoux and Marin), because they concern triangulated manifolds beyond the combinatorial
properties `remark_6_1` assumes; the other cited background (results of Simon, Flapan,
Flapan–Weaver and Skopenkov on chirality, isotopy extension in the smooth category, that every
knot is isotopic to the unknot, that every homeomorphism of `ℝP²` is isotopic to the identity,
Smale's sphere eversion, the Hurwitz–Radon formula `ρ(p+1) = 2^b + 8c` and Adams' vector field
theorem, the vector-bundle form of skew-linear maps, the example of Gitler and Lam, the
Kühnel–Banchoff homeomorphism `|Σ_{ℂP²}| ≅ ℂP²`, and the uniqueness of the minimal triangulations
by Kühnel and Lassmann), because the results above do not use it.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Embedding space | `TopComb.Embedding.Emb`, `TopComb.Embedding.embFlip` | [`Spaces.lean`](../../lib/TopComb/Embedding/Spaces.lean) |
| Almost-embedding space | `TopComb.Embedding.AEmb`, `TopComb.Embedding.aembFlip` | [`Spaces.lean`](../../lib/TopComb/Embedding/Spaces.lean) |
| Separation of vertex-disjoint faces | `TopComb.Embedding.mem_aemb_iff_disjoint_faces` | [`Faces.lean`](../../lib/TopComb/Embedding/Faces.lean) |
| Reflection of the first coordinates | `TopComb.Embedding.flipFirst` | [`Spaces.lean`](../../lib/TopComb/Embedding/Spaces.lean) |
| Coindex at least `q` | `TopComb.CoindexGE` | [`Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| Stiefel–Whitney height | `TopComb.Z2.HeightGE`, `TopComb.Z2.HeightLE` | [`Height.lean`](../../lib/TopComb/Index/Height.lean) |
| Nonsingular bilinear map | `TopComb.Embedding.Nonsingular` | [`Bilinear.lean`](../../lib/TopComb/Embedding/Bilinear.lean) |
| Nonfaces | `TopComb.Cx.nonfaces` | [`Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| Kneser graph `KG(Σ)` of nonfaces | `TopComb.kneserGraph` | [`Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| Deleted join of a simplex | `TopComb.J` | [`Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| Simplex boundary `∂Δ_{p+1}` | `boundarySimplex` | [`Bounds.lean`](SpacesOfEmbeddings/Bounds.lean) |
| Join of three-point sets `[3]^{*(k+1)}` | `TopComb.Embedding.threeJoin` | [`Complexes.lean`](../../lib/TopComb/Embedding/Complexes.lean) |
| `Σ_{ℝP²}`, `Σ_{ℂP²}` | `TopComb.Embedding.rp2Six`, `TopComb.Embedding.cp2Nine` | [`ProjectiveComplexes.lean`](../../lib/TopComb/Embedding/ProjectiveComplexes.lean) |
| Two-point configuration space `F₂(M)` | `TopComb.Embedding.Config2` | [`Configuration.lean`](../../lib/TopComb/Embedding/Configuration.lean) |
| Space of `C¹` immersions `Imm_d(M, ℝ^d)` | `TopComb.Embedding.IsImm`, `TopComb.Embedding.Imm`, `TopComb.Embedding.immFlip` | [`Immersion.lean`](../../lib/TopComb/Embedding/Immersion.lean) |
| `ℝP²`, `ℂP²` | `TauCeti.RealProjectiveSpace 2`, `TauCeti.ComplexProjectiveSpace 2` | [`Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/UniversalCover/RealProjective/Basic.lean), [`Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/ComplexProjectiveSpace/Basic.lean) |
| Entries of Figure 1 | `rowLevel`, `figure1Table` | [`Figure.lean`](SpacesOfEmbeddings/Figure.lean) |

**Embedding spaces.** `Emb X d` is the subspace of continuous maps satisfying
`Topology.IsEmbedding`, with the compact-open topology. For a compact domain, the embedding
condition is equivalent to injectivity. `AEmb K d` requires distinct images for points whose
barycentric supports are disjoint; `mem_aemb_iff_disjoint_faces` proves equivalence with the
paper's face formulation. Reflection acts by postcomposition.

**Coindex.** `CoindexGE τ q` means that an equivariant continuous map from the antipodal sphere
`S^q` exists. The bound `coind ≤ m - 1` is written `¬ CoindexGE τ m`, including `m = 0`. An exact
value `coind = c` is written `CoindexGE τ q ↔ q ≤ c` (or `q + 1 ≤ c + 1`) for every natural number
`q`; when no `q` satisfies the right side, this expresses coindex `-1`, the empty space.

**Complexes and weights.** `Cx N` has ambient vertex set `Fin (N + 1)` and records its nonempty
faces. Thus the paper's vertex count is `n = N + 1`, and the dimension equation in Theorem 1.5 is
`m + (N + 1) = d + c + 2`. A point of `J 2 N` has two nonnegative coordinate vectors with
disjoint supports and total weight one. At a zero of the constraint map, both row sums are `1/2`,
so multiplying either row by `2` gives a point of `K.space`.

**Facet models.** `rp2Six` and `cp2Nine` are the facet-generated six- and nine-vertex complexes
recorded as `RealProjectivePlane` and `ComplexProjectivePlane` in the
[SageMath simplicial-complex examples](https://doc.sagemath.org/html/en/reference/topology/sage/topology/simplicial_complex_examples.html).
The latter is the Kühnel–Banchoff facet table. Their face counts and complementary-face properties
are verified as finite combinatorial statements. For `rp2Six`, the continuous injection
`TopComb.Embedding.hemiIcosahedronMap : |Σ_{ℝP²}| → ℝP²` sends a point of a facet to the line
through the corresponding point of a face of a perturbed icosahedron; restricting embeddings of
`ℝP²` along it gives almost-embeddings of `rp2Six`.

**The map `|Σ_{ℂP²}| → ℂP²`.** For `cp2Nine`,
`TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap : |Σ_{ℂP²}| → ℂP²` is continuous and sends
points with disjoint supports to different points (`kuehnelBanchoffMap_ne`); restricting embeddings
of `ℂP²` along it gives almost-embeddings of `cp2Nine`. The upper bounds of
`corollary_1_1_cp2_manifold` and the chirality of `ℂP² → ℝ⁷` restrict embeddings along this map,
where the paper uses the Kühnel–Banchoff homeomorphism `|Σ_{ℂP²}| ≅ ℂP²`. This route is confirmed by
the author. The map follows the decomposition of Kühnel and Banchoff: a solid torus `Y₀₃` of the
complex goes to `[1 : u : w]`, with `u` on the unit circle and `‖w‖ ≤ 1`, and its images under the
vertex rotation `v ↦ v + 3` go to the images under the cyclic permutation of the homogeneous
coordinates; the three solid tori meet in a torus `C`, where the cocycle relation of `u`
(`u_cocycle`) makes the three pieces agree. The rest of the complex is three cones over the special
vertices `0, 3, 6`, and a cone point at height `c` goes to the point whose affine coordinates are
`1 − c` times those of the image of its base point. The angle `u` is `exp (2πi ⟨ℓ, x⟩ / 7)` for
integer vectors `ℓ`, and `w` extends `u · (u ∘ sh)` from `C` by the Tietze extension theorem, so the
map is not shown to be injective or a homeomorphism; the separation of points with disjoint supports
is checked by finitely many integer inequalities (`torus_certificate`), evaluated by the kernel.

**Skew-linear maps.** In `lemma_5_1` a nonsingular skew-linear map `ℝ^{p+1} × S^q → ℝ^d` is a
family `S : S^q → (ℝ^{p+1} →ₗ ℝ^d)` of injective linear maps, jointly continuous in both
arguments and odd in the sphere parameter.

**Proposition 3.2.** A free `ℤ/2`-space of Stiefel–Whitney height `h` is a type with an action of
`ℤˣ` satisfying `Z2.HeightGE X h` and `Z2.HeightLE X h`; the first includes that the orbit map is a
principal double cover. `proposition_3_2` applies `TopComb.hopf_heights` to these orbit covers.

**Manifolds and immersions.** A topological manifold of dimension `p + 1` is a Hausdorff space
`M` with `ChartedSpace (EuclideanSpace ℝ (Fin (p+1))) M`; a `C¹` manifold has in addition
`IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (p+1))) 1 M`. `F₂(M)` is `Config2 M`, the ordered pairs
of distinct points with the swap action. `Imm (p+1) M d` is the set of continuous maps
`M → ℝ^d` that are `C¹` with injective differential at every point. It carries the `C¹`
compact-open topology, induced by `f ↦ (f, df)` from `C(M, ℝ^d) × C(TM, ℝ^d)`; with the
`C⁰` topology the differential at a point would not depend continuously on `f`. This convention is
confirmed by the author.

**Figure 1.** Row `p` of the figure is `rowLevel p d - 1` for every `d`. The value
`rowLevel p d = 0` stands for the blank entries `d ≤ p`, read as coindex `−1`: the space of
almost-embeddings is empty. `figure1Table` is the printed table, with `−1` for the blank entries.

**Embedding `ℂP² → ℝ⁷`.** `TopComb.Embedding.cp2Embedding7` composes `cp2Embedding`,
`[z] ↦ z z*` in the coordinates `p = (|z₀|², |z₁|², z₀z̄₁, z₀z̄₂, z₁z̄₂)` of `ℝ⁸`, with the
stereographic projection `p ↦ (p₀ − p₁, p₂, …, p₇) / (4 − 3(p₀ + p₁))` from the one point of the
quadric `(p₀ − p₁)² + 4(p₂² + ⋯ + p₇²) = s(4 − 3s)`, `s = p₀ + p₁`, that the image misses. The paper
obtains an embedding `ℂP² → ℝ⁷` from Kühnel's nine-vertex complex; the lower bound `8k` at
`d = 8k + 7` in `corollary_1_1_cp2_manifold_lower_full` uses `cp2Embedding7` instead.

## Differences from the paper

**Section 1.1, chirality of `ℝP² → ℝ⁴`.** The paper states that no embedding of `ℝP²` into `ℝ⁴`
is isotopic to its mirror image. The paper's mirror image is the composite with an
orientation-reversing homeomorphism of `ℝ⁴`; the Lean statements use the reflection of the first
coordinate. `rp2_embeddings_chiral` rules out a path from an embedding `f` to
`embFlip (TauCeti.RealProjectiveSpace 2) 4 1 f` in the compact-open embedding space.
`rp2_embeddings_not_isotopic_mirror` rules out a jointly continuous map `I × ℝP² → ℝ⁴` whose
slices are embeddings, from `f` to `flipFirst 4 1 ∘ f`; currying such an isotopy gives a path, as
in Lemma 2.1. This reading is confirmed by the author.

**Corollary 1.1.** The paper states, for every `d ≥ 1`, that
`coind Emb_d(ℝP², ℝ^d) = 4⌊d/4⌋ − 1` and that `coind Emb_d(ℂP², ℝ^d)` is `8k` for `d = 8k + 7`
and `8⌊d/8⌋ − 1` otherwise, and notes that the formulas hold for the almost-embedding spaces of
the minimal triangulations. `corollary_1_1_rp2_manifold` and `corollary_1_1_cp2_manifold` state the
formulas for the manifolds `ℝP²` and `ℂP²`, and `corollary_1_1_rp2` and `corollary_1_1_cp2` state
them for `AEmb_d` of the complexes `rp2Six` and `cp2Nine`, for every `d`. Each is stated for every
`q` as an equivalence: the coindex is at least `q` exactly when `q` is at most the printed value.
This reading is confirmed by the author.

**Section 1.1, chirality of `ℂP² → ℝ⁷`.** The paper states that embeddings of `ℂP²` into `ℝ⁷`
are chiral. `cp2_embeddings_chiral` and `cp2_embeddings_not_isotopic_mirror` state the chirality
with the same reading as for `ℝP²` above: the reflection of the first coordinate, paths in the
compact-open embedding space, and jointly continuous isotopies. This reading is confirmed by the
author.

**Section 1, odd `d`.** The paper states that for odd `d`, `coind Emb_d(X, ℝ^d) = 0` is equivalent
to every embedding being chiral, since `−f` is also a mirror image of `f`. `section_1_odd` states
this with the reading of mirror images and isotopies used for `rp2_embeddings_chiral` above: the
coindex is at least `0` and not at least `1` exactly when embeddings `X → ℝ^d` exist and none is
joined to `embFlip X d 1 f` by a path in the compact-open embedding space. `coindexGE_one_emb_odd`
states the underlying equivalence of `coind Emb_d ≥ 1` and `coind Emb_1 ≥ 1`. The statement for
`coind = 0` includes the existence of an embedding, since the paper's convention gives the empty
space coindex `−1`. This reading is confirmed by the author.

**Theorems 1.5 and 4.1.** The paper defines `m = d − n + χ(KG(Σ)) + 2` as an integer.
`theorem_1_5`, `theorem_1_5_emb`, `theorem_1_5_coloring` and `theorem_4_1` take `m` as a natural
number with `m + n = d + χ(KG(Σ)) + 2`, so they assume `m ≥ 0`, as the paper implicitly does. This
convention is confirmed by the author.

**Lemma 2.1.** The paper states the equivalence of coindex at least one with an isotopy to the
mirror image for a space `X`. `lemma_2_1_isotopy_mp`, the "only if" direction, assumes
`LocallyCompactSpace X`, so that evaluation of a path in the compact-open embedding space is
jointly continuous. The "if" direction `lemma_2_1_isotopy_mpr` and the path statement `lemma_2_1`
have no such hypothesis. This convention is confirmed by the author.

**Section 2, chirality.** The paper calls an embedding chiral if it is not isotopic to a mirror
image, its composite with an orientation-reversing homeomorphism of `ℝ^d`. `embeddings_chiral_iff`
and `completeGraph_not_joined_mirror` use the mirror image `flipFirst d 1 ∘ f` and paths in the
compact-open embedding or almost-embedding space; Lemma 2.1 relates such paths to isotopies.
`completeGraph_not_joined_mirror` is stated for every almost-embedding of `K_n`, which includes
every embedding. This reading is confirmed by the author.

**Theorem 4.1 and Lemma 4.2.** The printed constraint map `Ψ` takes values in `ℝ^c`;
`theorem_4_1` and `lemma_4_2` use `ℝ^(c+1)`, with the same dimension equation for `m`. The extra
coordinate records the difference of the two join weights. The printed `ℝ^c` is read as
`ℝ^{c+1}`, as the proofs use; this reading is confirmed by the author.

**Lemma 5.2.** The paper states the lemma for a space `M`. `lemma_5_2_map` and `lemma_5_2`
assume `LocallyCompactSpace M`, so that an equivariant map from a sphere to the compact-open
embedding space is a jointly continuous family `M × S^{d−p} → ℝ^d`, which the proof uses, and
`p ≤ d`, as the paper implicitly does. The height hypothesis `ht F₂(M) ≥ p` is
`Z2.HeightGE (Config2 M) p`; `lemma_5_2_map` does not use it. This convention is confirmed by the
author.

**Section 5, manifolds.** The sentence before Corollary 5.3 states `p ≤ coind F₂(M) ≤ ht F₂(M)`
for a topological manifold of dimension `p + 1`. `manifold_config2_coindex` assumes `M`
nonempty, as the paper implicitly does; for `M` empty, `F₂(M)` is empty. This convention is
confirmed by the author.

**Corollary 5.3.** The paper states `coind Emb_d(M, ℝ^d) = d − p − 1` when `p` and `d − p` share
no one in their binary expansions and `ht F₂(M) ≥ p`. The lower bound `d − p − 1` comes from
Lemma 5.1, which uses an embedding of `M` into `ℝ^{p+1}`, as in the case `M = S^p`.
`corollary_5_3` assumes such an embedding. Without it the formula does not hold: for `M = ℝP²`,
`p = 1` and `d = 3`, the other hypotheses hold and `Emb_3(ℝP², ℝ³)` is empty.
`corollary_5_3_manifold` states the corollary for a nonempty topological manifold of dimension
`p + 1` embedded in `ℝ^{p+1}`, where the height hypothesis follows from `manifold_config2_coindex`.
By invariance of domain such a manifold is an open subset of `ℝ^{p+1}`, so this form covers open
subsets, not closed manifolds; spheres are covered by `corollary_5_3_sphere`. This correction is
confirmed by the author. `corollary_5_3` also assumes `LocallyCompactSpace M` and `p ≤ d`, as
Lemma 5.2 does. This convention is confirmed by the author.

**Lemma 5.4.** The paper does not specify the topology of `Imm_d(M, ℝ^d)`; `lemma_5_4` uses the
`C¹` compact-open topology described under "Definitions". It assumes `M` nonempty, as the paper
implicitly does: the proof fixes a point `x₀ ∈ M`. This convention is confirmed by the author.

**Corollary 5.5.** The printed statement reads "the minimum dimension `q`"; the formalization
uses the intended largest `q`. Since a skew-linear map on `S^q` restricts to every `S^{q'}`,
`q' ≤ q`, `corollary_5_5` states it as an equivalence for every `q`: a nonsingular skew-linear
map `ℝ^{p+1} × S^q → ℝ^d` exists if and only if `coind Imm_d(ℝ^{p+1}, ℝ^d) ≥ q`. This reading is
confirmed by the author.

**Remark 6.1.** The paper states `coind Emb_d(Σ, ℝ^d) = d − 13` for `d ≡ 12, 13, 14, 15
(mod 16)` and every triangulation `Σ` of an `8`-manifold other than `S⁸` on `15` vertices, using
that no two nonfaces of `Σ` are disjoint (Arnoux and Marin) and that `Σ` has dimension `8`.
`remark_6_1` states the formula for every complex on `15` vertices with these two properties, the
second weakened to faces of at most `13` vertices. This reading is confirmed by the author.

**Figure 1.** The figure lists `p ≤ 8`, `d ≤ 25` and states that the pattern in each row
continues. `figure_1_row` states every row for every `d`, and `figure_1` checks the printed
entries against it, with the blank entries `d ≤ p` read as coindex `−1`. This reading is confirmed
by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Obstruction from any proper nonface coloring | `theorem_1_5_coloring` | [`Main.lean`](SpacesOfEmbeddings/Main.lean) |
| Moment-curve almost-embeddings of the projective complexes | `rp2Six_momentCurve_mem`, `cp2Nine_momentCurve_mem` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Face counts of the explicit projective complexes | `TopComb.Embedding.rp2Six_face_counts`, `TopComb.Embedding.cp2Nine_face_counts` | [`ProjectiveComplexes.lean`](../../lib/TopComb/Embedding/ProjectiveComplexes.lean) |
| `(n − 4)`-coloring of the nonfaces of `K_n` | `completeGraph_nonfaces_colorable` | [`Chirality.lean`](SpacesOfEmbeddings/Chirality.lean) |
| Coindex of `AEmb_d(∂Δ_{p+1}, ℝ^d)` from matching bounds | `coindex_boundarySimplex_of` | [`Figure.lean`](SpacesOfEmbeddings/Figure.lean) |
| Continuous injection `|Σ_{ℝP²}| → ℝP²` | `TopComb.Embedding.hemiIcosahedronMap_injective` | [`HemiIcosahedron.lean`](../../lib/TopComb/Embedding/HemiIcosahedron.lean) |
| Embeddings `ℝP² → ℝ⁴` and `ℂP² → ℝ⁸` | `TopComb.Embedding.rp2Embedding_isEmbedding`, `TopComb.Embedding.cp2Embedding_isEmbedding` | [`ProjectivePlanes.lean`](../../lib/TopComb/Embedding/ProjectivePlanes.lean) |
| Continuous map `|Σ_{ℂP²}| → ℂP²` separating disjoint faces | `TopComb.Embedding.KuehnelBanchoff.kuehnelBanchoffMap_ne` | [`Map.lean`](../../lib/TopComb/Embedding/KuehnelBanchoff/Map.lean) |
| Embedding `ℂP² → ℝ⁷` by stereographic projection | `TopComb.Embedding.cp2Embedding7_isEmbedding` | [`ProjectivePlaneSeven.lean`](../../lib/TopComb/Embedding/ProjectivePlaneSeven.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Embedding`: the embedding spaces, nonsingular bilinear constructions and their direct
  sums, constraint maps, coindex bounds, moment-curve almost-embeddings, finite complexes,
  transfers between embedding spaces (`Transfer.lean`), the embeddings of `ℝP²` and `ℂP²`
  (`ProjectivePlanes.lean`, `ProjectivePlaneSeven.lean`), the injection `|Σ_{ℝP²}| → ℝP²`
  (`HemiIcosahedron.lean`), a continuous map `|Σ_{ℂP²}| → ℂP²` after Kühnel and Banchoff
  (`KuehnelBanchoff/`, with `coindexGE_aemb_of_disjoint` in `Transfer.lean`), embeddings of
  complexes of codimension two (`Schlegel.lean`), configuration spaces (`Configuration.lean`) and
  spaces of immersions (`Immersion.lean`);
* `TopComb.Kneser`: `kneserGraph`, `Cx.nonfaces` and the colorability lemmas
  `familyColorable_two_iff`, `familyColorable_one_of_card_le` and
  `colorable_iff_intersecting_cover`;
* `TopComb.Index.Products.Hopf` and `TopComb.Index.Products.HeightGE`: `hopf`, `hopf_heights`,
  `ramos_mixed` and `hopf_heightGE`, with the binary-digit criterion `TopComb.DisjointBits`;
* `TopComb.Cohomology.ModTwo.CrossDetection`: the Kronecker pairing of cross products used by
  `hopf_heightGE`;
* `TopComb.Index.Height`: `Z2.HeightGE` and `Z2.HeightLE`;
* `TopComb.Index.Crosspolytope`, `TopComb.Index.Joined` and `TopComb.Index.Connectivity`: sphere
  configurations, the equivalence between coindex at least one and a path to an involution image,
  and `ConnectedCover.coindex_zero`;
* `TopComb.Por.StretchedSeq`: `affineIndependent_stretchedPts`;
* TauCeti: `RealProjectiveSpace` and `ComplexProjectiveSpace`; Mathlib: `ChartedSpace`,
  `IsManifold` and `mfderiv`;
* the vendored `PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon` for sum-of-squares formulas,
  with provenance and license in [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also checks
[`Embedding.lean`](../../lib/Audit/Embedding.lean) and
[`Products.lean`](../../lib/Audit/Products.lean) and replays the shared modules in
`TopComb/Embedding/`, `TopComb/Index/Crosspolytope.lean`, `TopComb/Index/Joined.lean`,
`TopComb/Index/Products/HeightGE.lean` and `TopComb/Cohomology/ModTwo/CrossDetection.lean`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
SpacesOfEmbeddings.lean                   package imports
SpacesOfEmbeddings/Basic.lean             paths, free actions, bilinear maps and lower bounds
SpacesOfEmbeddings/DivisionAlgebra.lean   Hurwitz–Radon bilinear constructions
SpacesOfEmbeddings/Bounds.lean            sphere and simplex-boundary coindex
SpacesOfEmbeddings/Isotopy.lean           jointly continuous isotopies
SpacesOfEmbeddings/Main.lean              coloring and constraint-map obstructions
SpacesOfEmbeddings/Chirality.lean         Corollaries 1.2, 1.3, `ℝP² → ℝ⁴`, `ℂP² → ℝ⁷`,
                                          complete graphs
SpacesOfEmbeddings/Projective.lean        Corollary 1.1
SpacesOfEmbeddings/Configuration.lean     Lemma 5.2 and Corollary 5.3
SpacesOfEmbeddings/Smooth.lean            Lemma 5.4 and Corollary 5.5
SpacesOfEmbeddings/Remarks.lean           Remark 6.1
SpacesOfEmbeddings/Figure.lean            Figure 1
Audit.lean                                statements and axiom checks
scripts/verify.sh                         verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
