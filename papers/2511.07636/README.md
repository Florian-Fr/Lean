# Quantifying discontinuity

> H. Adams, F. Frick, M. Harrison, N. Sadovek, M. Superdock, *Quantifying discontinuity*,
> J. Appl. Comput. Topol. 10 (2026), 31, [arXiv:2511.07636](https://arxiv.org/abs/2511.07636).

The formalization follows version 3 of the paper and covers Theorems 1.1–1.5, the supporting
embedding and continuity results of Section 3, the equivariant obstructions, existence results
and thickness bounds of Section 4, Theorem 3.1 and Corollary 3.4 for simplicial complexes (with
PL embeddings), and the critical-scale results of Section 2 listed below.
For prime powers, Lemma 4.8 identifies the infimum with the regular-simplex angle. For other
`r ≥ 2`, it proves that the infimum is zero and attained. Both conclusions hold for every
`d ≥ 1`, as do both directions of Proposition 4.7. Theorem 3.3 is proved for metrizable spaces.

Every result is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. No result uses a literature hypothesis; Weber's theorem,
which Theorem 3.1 and Corollary 3.4 cite, is proved in the library (`TopComb.HW.weberStmt`).
Names without a namespace are in
`QuantifyingDiscontinuity`. [`formalization.yaml`](formalization.yaml) records the same information
in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, injective functions on `ℝP^{2ᵏ}` | `theorem_1_1` | [`ProjectiveSpace.lean`](QuantifyingDiscontinuity/ProjectiveSpace.lean) |
| Theorem 1.2, injective functions on spheres | `theorem_1_2` | [`Coindex.lean`](QuantifyingDiscontinuity/Coindex.lean) |
| Theorem 1.3, quantified van Kampen–Flores | `theorem_1_3` | [`DeletedPair.lean`](QuantifyingDiscontinuity/DeletedPair.lean) |
| Theorem 1.4, quantified topological Tverberg | `theorem_1_4` | [`Tverberg.lean`](QuantifyingDiscontinuity/Tverberg.lean) |
| Theorem 1.5, discontinuity and thickness | `theorem_1_5` | [`Thickness.lean`](QuantifyingDiscontinuity/Thickness.lean) |
| Section 2, odd-function bound | `odd_modulus_bound` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, Dubins–Schwarz bound | `dubins_schwarz_bound` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, sharpness of the odd-function bound | `odd_modulus_bound_sharp`, `odd_modulus_iInf` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, Dubins–Schwarz bound attained | `dubins_schwarz_attained` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, zero critical scale | `critical_scale_self` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, regular-simplex scales | `critical_scales_simplex` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, circle scales | `critical_scales_circle` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Section 2, monotonicity of critical scales | `critical_scale_mono` | [`Background.lean`](QuantifyingDiscontinuity/Background.lean) |
| Theorem 3.1 for simplicial complexes (PL embeddings): embedding iff an odd map `Conf₂ → S^{d−1}` | `theorem_3_1` | [`HaefligerWeber.lean`](QuantifyingDiscontinuity/HaefligerWeber.lean) |
| Theorem 3.3, equivariant nonexistence bound | `theorem_3_3` | [`Embedding.lean`](QuantifyingDiscontinuity/Embedding.lean) |
| Corollary 3.4 for simplicial complexes (PL embeddings) | `corollary_3_4` | [`HaefligerWeber.lean`](QuantifyingDiscontinuity/HaefligerWeber.lean) |
| Theorem 3.5, configuration-space coindex bound | `theorem_3_5` | [`Coindex.lean`](QuantifyingDiscontinuity/Coindex.lean) |
| Corollary 3.6, Euclidean spaces and spheres | `corollary_3_6_euclidean`, `corollary_3_6_sphere` | [`Coindex.lean`](QuantifyingDiscontinuity/Coindex.lean) |
| Before Theorem 3.7, continuous injections | `alpha_eq_zero_of_continuous` | [`Defs.lean`](QuantifyingDiscontinuity/Defs.lean) |
| Theorem 3.7, continuity away from affine lines | `theorem_3_7` | [`Detection.lean`](QuantifyingDiscontinuity/Detection.lean) |
| Corollary 3.8, antipodally separating circle maps | `corollary_3_8` | [`Detection.lean`](QuantifyingDiscontinuity/Detection.lean) |
| Lemma 3.9, strictly monotone real functions | `lemma_3_9` | [`Detection.lean`](QuantifyingDiscontinuity/Detection.lean) |
| Theorem 3.10, van Kampen–Flores (van Kampen, Flores; cited) | `theorem_3_10` | [`DeletedPair.lean`](QuantifyingDiscontinuity/DeletedPair.lean) |
| Theorem 3.11, deleted-pair discontinuity bound | `theorem_3_11` | [`DeletedPair.lean`](QuantifyingDiscontinuity/DeletedPair.lean) |
| After Theorem 3.11, odd thickening map at `r_{2d−1}` | `exists_map_thickening_simplexAngle` | [`DeletedPair.lean`](QuantifyingDiscontinuity/DeletedPair.lean) |
| Theorem 4.2, topological Tverberg (Bárány–Shlosman–Szűcs, Özaydin; cited) | `theorem_4_2` | [`Tverberg.lean`](QuantifyingDiscontinuity/Tverberg.lean) |
| Theorem 4.3, quantified topological Tverberg | `theorem_4_3` | [`Tverberg.lean`](QuantifyingDiscontinuity/Tverberg.lean) |
| Remark 4.6, continuous almost injective functions | `remark_4_6` | [`TverbergDefs.lean`](QuantifyingDiscontinuity/TverbergDefs.lean) |
| Proposition 4.7, prime-power nonexistence | `proposition_4_7` | [`Tverberg.lean`](QuantifyingDiscontinuity/Tverberg.lean) |
| Proposition 4.7, existence for `r` not a prime power | `proposition_4_7_exists` | [`TverbergExistence.lean`](QuantifyingDiscontinuity/TverbergExistence.lean) |
| Proposition 4.7, both directions | `proposition_4_7_iff` | [`TverbergExistence.lean`](QuantifyingDiscontinuity/TverbergExistence.lean) |
| Lemma 4.8, lower bound | `lemma_4_8_le` | [`Tverberg.lean`](QuantifyingDiscontinuity/Tverberg.lean) |
| Lemma 4.8, exact value for two factors | `lemma_4_8_two` | [`CriticalScale.lean`](QuantifyingDiscontinuity/CriticalScale.lean) |
| Lemma 4.8, exact value for `d = 1` | `lemma_4_8_one` | [`CriticalScale.lean`](QuantifyingDiscontinuity/CriticalScale.lean) |
| Lemma 4.8, exact value for all prime powers and `d ≥ 1` | `lemma_4_8` | [`CriticalScaleGeneral.lean`](QuantifyingDiscontinuity/CriticalScaleGeneral.lean) |
| Lemma 4.8, existence of a map at the regular-simplex angle | `tverbergAngle_mem_equivariantScales` | [`CriticalScaleGeneral.lean`](QuantifyingDiscontinuity/CriticalScaleGeneral.lean) |
| Lemma 4.8, zero infimum attained at `0` for `r` not a prime power | `lemma_4_8_not_isPrimePow`, `lemma_4_8_not_isPrimePow_sInf` | [`TverbergExistence.lean`](QuantifyingDiscontinuity/TverbergExistence.lean) |
| Lemma 4.10, radial normalization estimate | `lemma_4_10` | [`Normalization.lean`](QuantifyingDiscontinuity/Normalization.lean) |
| Lemma 4.11, modulus under radial normalization | `lemma_4_11` | [`Normalization.lean`](QuantifyingDiscontinuity/Normalization.lean) |
| Lemma 4.12, Euclidean product modulus | `lemma_4_12` | [`ThicknessLemmas.lean`](QuantifyingDiscontinuity/ThicknessLemmas.lean) |
| Lemma 4.13, centered norm and thickness | `lemma_4_13` | [`ThicknessLemmas.lean`](QuantifyingDiscontinuity/ThicknessLemmas.lean) |
| Proposition 4.14, angular modulus and thickness | `proposition_4_14` | [`Thickness.lean`](QuantifyingDiscontinuity/Thickness.lean) |
| Theorem 4.15, thickness lower bound | `theorem_4_15` | [`Thickness.lean`](QuantifyingDiscontinuity/Thickness.lean) |

**Not formalized.** Theorem 3.1 and Corollary 3.4 for smooth manifolds need Haefliger's theorem;
for simplicial complexes they are proved with PL embeddings, from Weber's theorem in the PL
category, which the library proves (`TopComb.HW.weberStmt`). Other cited
background in Section 2, including Gillespie's weak equivalence, the general homotopy types of
spherical thickenings, the equality between the two critical scale definitions, and the covering
bound, needs the corresponding comparison and classification results.

**The proof of Weber's theorem.** Step A (`TopComb.HW.nondegAEStmt_of_le`) gives a nondegenerate PL
almost embedding of `K` from an equivariant map of its simplicial deleted product to `S^{d−1}`. Step
B (`TopComb.HW.fktStmt`) changes it into a PL embedding by adding the original faces in increasing
dimension, without Weber's §6. For each bad pair of original faces `σ`, `τ`, whose images meet
outside the image of `ρ = σ ∩ τ`, one PL ball, cut out by a signed PL function, contains the double
locus. On the ball's boundary lies a collapsible contact set of dimension at most
`dim σ + dim τ − d` in the image of `ρ`, containing the points where the double locus reaches that
image. Inside the ball the sheet of `σ` is re-embedded relative to its boundary so that it meets the
sheet of `τ` exactly in the contact set, and relative unknotting of proper PL balls realizes this by
a PL homeomorphism of the ball fixing its boundary. Each move keeps the embedded faces and raises
the first bad face.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| configuration space `Conf₂(X)` | `TopComb.Conf₂`, `TopComb.Conf₂.swap` | [`Index/Products/Hopf.lean`](../../lib/TopComb/Index/Products/Hopf.lean) |
| real projective space `ℝPⁿ` | `TopComb.Examples.RP` | [`Index/Antipodal.lean`](../../lib/TopComb/Index/Antipodal.lean) |
| unit sphere with geodesic distance | `TopComb.Discontinuity.AngSphere` | [`Discontinuity/AngularSphere.lean`](../../lib/TopComb/Discontinuity/AngularSphere.lean) |
| modulus of discontinuity `δ` | `TopComb.Rips.modDisc` | [`Rips/Critical/Modulus.lean`](../../lib/TopComb/Rips/Critical/Modulus.lean) |
| critical scale `cₙ,ₖ` | `TopComb.Rips.cnk` | [`Rips/Critical/CriticalScale.lean`](../../lib/TopComb/Rips/Critical/CriticalScale.lean) |
| Section 3.1, simplicial complexes and their realizations | `TopComb.Cx`, `TopComb.Cx.space` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| Theorem 3.1, odd maps `Conf₂(X) → S^{d−1}` | `TopComb.HW.OddSphereMap` | [`HW/Statement.lean`](../../lib/TopComb/HW/Statement.lean) |
| Theorem 3.1, PL embeddings of a complex in `ℝᵈ` | `TopComb.HW.PLEmbeds` | [`HW/Statement.lean`](../../lib/TopComb/HW/Statement.lean) |
| Definition 3.2, normalized difference and `α` | `normalizedDiff`, `alpha` | [`Defs.lean`](QuantifyingDiscontinuity/Defs.lean) |
| Section 3.3, deleted-pair map and `α⁽²⁾` | `deletedPairPhi`, `alpha2` | [`DeletedPair.lean`](QuantifyingDiscontinuity/DeletedPair.lean) |
| Definition 4.1, almost `r`-injectivity | `AlmostRInjective` | [`TverbergDefs.lean`](QuantifyingDiscontinuity/TverbergDefs.lean) |
| Definition 4.4, deleted product of a simplex | `TopComb.X` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| Section 4.1, sum-zero representation | `SumZero` | [`Configuration.lean`](QuantifyingDiscontinuity/Configuration.lean) |
| Section 4.1, permutations and orthogonal projection | `SumZero.representation`, `deletedPerm`, `rowCenter` | [`Representation.lean`](QuantifyingDiscontinuity/Representation.lean) |
| Definition 4.5, centered map and `α⁽ʳ⁾` | `confMap`, `normalizedConfMap`, `alphaR` | [`TverbergDefs.lean`](QuantifyingDiscontinuity/TverbergDefs.lean) |
| Lemma 4.8, permutations on metric thickenings | `thickeningPerm` | [`ThickeningAction.lean`](QuantifyingDiscontinuity/ThickeningAction.lean) |
| Definition 4.9, `r`-thickness | `tupleThickness`, `kappaR` | [`TverbergDefs.lean`](QuantifyingDiscontinuity/TverbergDefs.lean) |

**Spheres and moduli.** `AngSphere E` is the unit sphere in a real inner product space, with
distance equal to the angle between its vectors and with the topology of the norm sphere.
`EuclideanSpace ℝ (Fin d)` represents `ℝᵈ`. The moduli `alpha`, `alpha2` and `alphaR` take
values in `ℝ≥0∞`; a lower bound by a real number `a` is written `ENNReal.ofReal a ≤ alpha f hf`,
and similarly for the other moduli. Their angular codomains bound them by `π`, so the real
values used in the sine estimates are finite. `TopComb.Rips.cnk n k` uses the geodesic sphere
`Sⁿ` and the existence of an odd map from `Sᵏ` into its Vietoris–Rips complex.

**Configuration spaces and deleted products.** `Conf₂ X` is the subtype of pairs of distinct
points, with the subspace topology and the coordinate swap. `TopComb.Simplex N` is the
`N`-simplex in barycentric coordinates. `TopComb.X r N k` consists of `r` points on its
`k`-skeleton with pairwise disjoint supports; `X r N N` is the deleted product of the simplex.
The Section 4 functions have the simplex subtype as their domain. The Section 3.3 functions
are written on the ambient barycentric coordinate space and restricted to the skeleton or
deleted product in their hypotheses and moduli.

**Real projective space.** `TopComb.Examples.RP n` is TauCeti's `RealProjectiveSpace n`, the
quotient of the unit sphere of `ℝⁿ⁺¹` by the antipodal map, with the quotient topology; it is
metrizable (`TopComb.ProjectiveConf.instMetrizableSpaceRP`).

**Orthogonal representations.** `SumZero r d` is the sum-zero subspace of
`EuclideanSpace ℝ (Fin r × Fin d)`, with its induced Euclidean norm and dimension `d * (r - 1)`
for `r ≥ 1`. A permutation `π` sends row `i` to row `π⁻¹(i)`. `rowCenter` subtracts the row mean
and is the orthogonal projection onto `SumZero r d`. The coordinate identification with
`TopComb.W r d` is used for continuity, nonvanishing and equivariance; all angular and
thickness estimates use the Euclidean inner product on `SumZero r d`.

**Almost injectivity and thickness.** `AlmostRInjective r f` says that no deleted configuration has
all `r` images equal. The paper defines almost `r`-injectivity for a complex `K`; Section 4 uses
only `K = Δ_N`, and `AlmostRInjective` is stated for `Δ_N`. The `r = 2` notion of Section 3.3 on
`sk_d Δ_{2d+2}` is not a separate definition: it is the explicit hypothesis `hf` of `theorem_3_11`.
`kappaR r f` is the real infimum of `(1 / r) * sqrt (∑ i, ∑ j, ‖f(xᵢ) - f(xⱼ)‖²)` over deleted
configurations. The real infimum is zero when the deleted product is empty; the main Tverberg
statements use nonempty deleted products. The definition is available for every natural `r`, `N` and
`d`, while the paper's main bounds use `r ≥ 2` and `d ≥ 1`.

## Differences from the paper

**Theorem 3.1 and Corollary 3.4, simplicial complexes.** The paper speaks of linear embeddings of
a simplicial complex of dimension `n`. `theorem_3_1`, `corollary_3_4`, `theorem_3_1_easy`,
`theorem_3_1_of_weber` and `corollary_3_4_of_weber` use PL embeddings (`TopComb.HW.PLEmbeds`: a map that is affine on the
simplices of a subdivision and injective on `|K|`), the embeddings of Weber's theorem; for a fixed
triangulation, linear embeddability is a stronger condition. A complex is `K : TopComb.Cx N` on
the vertices of `Δ_N`, and dimension `n` is written as "every face has at most `n + 1`
vertices". The range `d > 3(n + 1)/2` is written `3 * (n + 1) < 2 * d`. The smooth case is not
formalized. These readings, and leaving out the smooth case, are confirmed by the author.

**Theorem 3.3.** The paper assumes a compact topological space. `theorem_3_3` assumes a
metrizable space and does not assume compactness. It covers noncompact metrizable spaces;
compact spaces that are not metrizable are outside this statement. This version is confirmed
by the author.

**Theorems 1.2 and 3.5, Corollary 3.6.** The paper takes `k` equal to the configuration-space
coindex and assumes `k ≥ d - 1`. `theorem_3_5` takes `CoindexGE (Conf₂.swap) k`, the existence of an
odd continuous map from `Sᵏ` to the configuration space, so a coindex lower bound suffices. It and
`corollary_3_6_euclidean`, `corollary_3_6_sphere` and `theorem_1_2` assume `d ≥ 1` and allow every
natural `k`; for `k ≤ d - 1` the critical scale is zero. This convention is confirmed by the author.

**Theorems 3.10 and 3.11.** Section 3.3 describes almost injectivity by requiring points with
the same image to lie in a common face. `theorem_3_10` and `theorem_3_11` use the disjoint-face
reading from the introduction and Definition 4.1: points lying in disjoint faces must have
distinct images. Two vertices of one edge lie both in a common face and in disjoint singleton
faces, so the common-face wording does not ensure that the normalized difference on the deleted
product is defined. The formalization states no common-face version. The disjoint-face reading
is the one under which `deletedPairPhi` and `alpha2` are defined, and under it Theorem 3.10 is
the van Kampen–Flores theorem. This reading is confirmed by the author.

**Definition 4.5 and Remark 4.6.** The printed text says "almost `r`-embedding".
`alphaR` and `remark_4_6` use arbitrary almost `r`-injective functions, as in the surrounding
text and Theorem 4.3; continuity is an additional hypothesis in `remark_4_6`. This reading is
confirmed by the author.

**Definition 4.9.** The printed target reads `ℝʳ`; `kappaR` uses the intended target `ℝᵈ`,
as in the subsequent thickness estimates. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Angular spheres preserve the norm sphere's uniformity | `TopComb.Discontinuity.AngSphere.uniformity_eq` | [`Discontinuity/AngularSphere.lean`](../../lib/TopComb/Discontinuity/AngularSphere.lean) |
| Spherical Jung bound in finite-dimensional inner product spaces | `TopComb.Discontinuity.zero_notMem_convexHull_of_inner_finrank` | [`Discontinuity/SphericalJung.lean`](../../lib/TopComb/Discontinuity/SphericalJung.lean) |
| Equivariant local convex approximation on metric spaces | `TopComb.Discontinuity.exists_continuous_equivariant_mem_convexHull_goodBall` | [`Discontinuity/Approximation.lean`](../../lib/TopComb/Discontinuity/Approximation.lean) |
| Equivariant sphere maps below the simplex angle | `TopComb.Discontinuity.exists_continuous_equivariant_sphereMap`, `TopComb.Discontinuity.exists_continuous_odd_sphereMap` | [`Discontinuity/SphereMap.lean`](../../lib/TopComb/Discontinuity/SphereMap.lean) |
| Continuous vector integration on metric thickenings | `TopComb.MetricThickening.continuous_linearExtVec` | [`MetricThickening/Barycenter.lean`](../../lib/TopComb/MetricThickening/Barycenter.lean) |
| Equivariant normalized barycenter below the simplex angle | `TopComb.MetricThickening.normalizedBarycenter`, `TopComb.MetricThickening.normalizedBarycenter_map` | [`MetricThickening/Barycenter.lean`](../../lib/TopComb/MetricThickening/Barycenter.lean) |
| Staircase coordinates of deleted products in a free complex | `TopComb.Staircase.Theta_mem_realization`, `TopComb.Staircase.IsFace.eq_one_of_map_eq` | [`Spaces/Staircase.lean`](../../lib/TopComb/Spaces/Staircase.lean) |
| Stiefel–Whitney height of `Conf₂(ℝP^{2ᵏ})` | `TopComb.ProjectiveConf.heightGE_conf₂_rp` | [`ProjectiveConf/Height.lean`](../../lib/TopComb/ProjectiveConf/Height.lean) |
| No odd map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}` | `TopComb.ProjectiveConf.not_exists_odd_conf₂_rp` | [`ProjectiveConf/Height.lean`](../../lib/TopComb/ProjectiveConf/Height.lean) |
| `(x₁ + x₂)^{2n−2} ≠ 0` on orthogonal line pairs, `n = 2ᵏ` | `TopComb.ProjectiveConf.power_ne_zero_fl` | [`ProjectiveConf/Flag.lean`](../../lib/TopComb/ProjectiveConf/Flag.lean) |
| Theorem 3.1 for complexes, PL embeddings give odd maps `Conf₂ → S^{d−1}` (every `n`, `d`) | `theorem_3_1_easy` | [`HaefligerWeber.lean`](QuantifyingDiscontinuity/HaefligerWeber.lean) |
| Theorem 3.1 and Corollary 3.4 for complexes from Weber's theorem `TopComb.HW.WeberStmt` alone | `theorem_3_1_of_weber`, `corollary_3_4_of_weber` | [`HaefligerWeber.lean`](QuantifyingDiscontinuity/HaefligerWeber.lean) |
| Weber's theorem from its two steps (nondegenerate almost embedding, then embedding) and for `2n + 1 ≤ d` | `TopComb.HW.weber_of`, `TopComb.HW.plEmbeds_of_two_mul_add_one_le` | [`HW/Statement.lean`](../../lib/TopComb/HW/Statement.lean) |
| Weber's theorem in the PL category (`3n + 3 ≤ 2d`): Step A and Step B, the latter by a single-ball argument | `TopComb.HW.weberStmt`, `TopComb.HW.fktStmt`, `TopComb.HW.nondegAEStmt_of_le` | [`HW/SBFinal.lean`](../../lib/TopComb/HW/SBFinal.lean) |
| Odd maps on the configuration space of a complex restrict to `𝔖₂`-maps on the simplicial deleted product | `TopComb.HW.exists_srMap_PiK_of_oddSphereMap` | [`HW/Statement.lean`](../../lib/TopComb/HW/Statement.lean) |
| Thom isomorphism for real line bundles | `TopComb.ThomLine.bijective_thomMap` | [`Cohomology/ThomLine.lean`](../../lib/TopComb/Cohomology/ThomLine.lean) |
| Özaydin's existence theorem in the top dimension (Theorem 3.3 of arXiv:1605.05141) | `TopComb.TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` | [`TopObstruction/Ozaydin.lean`](../../lib/TopComb/TopObstruction/Ozaydin.lean) |
| Özaydin's existence theorem for `𝔖_r` and for deleted products, every `d ≥ 1` | `TopComb.AKS.exists_srMap_Wne_of_card_le`, `TopComb.AKS.exists_srMap_X_Wne_of_not_isPrimePow_of_one_le`, `TopComb.AKS.exists_srMap_X_SW_of_not_isPrimePow_of_one_le` | [`AKS/Ozaydin.lean`](../../lib/TopComb/AKS/Ozaydin.lean) |
| Faces of the deleted staircase complex have at most `N + 2 - r` vertices | `TopComb.Staircase.IsFace.card_add_le` | [`Spaces/Staircase.lean`](../../lib/TopComb/Spaces/Staircase.lean) |

## Dependencies

This package has path dependencies on [`lib/`](../../lib/README.md) and
[`MetricReconstruction`](../1706.04876/README.md), with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned by `lib/`. It uses
the following results and supporting definitions.

* `TopComb/Rips/Critical`: `modDisc`, `cnk`, the odd-function modulus bound, the simplex and
  circle critical scales, the exact-scale map `coindex_simplexAngle`, and the sharpness of the
  odd-function and Dubins–Schwarz bounds (`exists_odd_modDisc_le`, `odd_modDisc_iInf_eq_cnk`,
  `dubinsSchwarz_attained_all`, from Theorems 7.1 and 7.6 of arXiv:2301.00246);
* `TopComb/Discontinuity`: angular spheres, the spherical Jung bound, invariant local convex
  approximation, equivariant sphere maps and the normalization estimate;
* `TopComb/Index/Sphere.lean`: `CoindexGE`, sphere coindex and the Borsuk–Ulam theorem;
* `TopComb/Index/Products/Hopf.lean`: the configuration space `Conf₂` and its swap;
* `TopComb/ProjectiveConf`, `TopComb/Cohomology/ThomLine.lean` and
  `TopComb/Cohomology/Flags/RealCut.lean`: for Theorem 1.1, the cut lemma on the orthogonal pairs
  of lines, the circle bundle over them, the mod-2 Thom isomorphism for real line bundles (from
  TauCeti's Thom pairs and Mayer–Vietoris step), the eigenline map to `Conf₂(ℝPⁿ)` and the height
  bound, with the Stiefel–Whitney height of `TopComb/Index/Height.lean` and mod-2 cohomology of
  `TopComb/Cohomology/ModTwo`;
* `TopComb/Tverberg/DeletedProduct.lean`: the prime-power and van Kampen–Flores deleted-product
  obstructions, using the deleted-join lift, Özaydin's theorem, Volovikov's theorem and symmetric
  chessboard connectivity;
* `TopComb/TopObstruction`, `TopComb/AKS` and `TopComb/Spaces/Staircase.lean`: the
  top-dimensional obstruction theory and Özaydin's existence theorem (Theorem 3.3 of
  arXiv:1605.05141), and
  its form for deleted products, through staircase coordinates, for the existence half of
  Proposition 4.7;
* `TopComb/MetricThickening`: finite probability laws, their Wasserstein metric, isometric
  pushforward, the realization transfer `coindexGE_thickening` and normalized barycenters;
* `MetricReconstruction/CriticalConnectivity.lean` and `TopComb/Index/GIndexExtension.lean`
  give the map at the critical scale in Lemma 4.8. Theorem 5.4 of arXiv:1706.04876 gives the
  connectivity of the closed geodesic sphere thickening through its join model. Matoušek’s
  Lemma 6.2.2 extends equivariant maps over the free staircase realization of the deleted
  product;
* `TopComb/Embedding/Complexes.lean`: embeddings of finite skeleta into Euclidean space;
* `TopComb/HW/Statement.lean`: odd maps, PL embeddings and the statement of Weber's theorem, with
  the stretched moment curve of `TopComb/Embedding/MomentCurve.lean` and the PL maps of
  `TopComb/PLTop/PolyBasic.lean`;
* `TopComb/Convex/WeightedVariance.lean`: the pairwise squared-distance identity;
* Mathlib's convex local selection, inner product geometry and finite-dimensional linear algebra;
* the vendored PaperLib topology used by the equivariant obstructions, under its
  [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`../../lib/Audit/Discontinuity.lean`](../../lib/Audit/Discontinuity.lean),
[`../../lib/Audit/AKSDeletedProduct.lean`](../../lib/Audit/AKSDeletedProduct.lean),
[`../../lib/Audit/ProjectiveConf.lean`](../../lib/Audit/ProjectiveConf.lean),
[`../../lib/Audit/TopObstruction.lean`](../../lib/Audit/TopObstruction.lean) and
[`../../lib/Audit/HWM0.lean`](../../lib/Audit/HWM0.lean), and replays shared
modules in `TopComb/Discontinuity`, `TopComb/Tverberg/DeletedProduct.lean`,
`TopComb/MetricThickening/Barycenter.lean`, `TopComb/Spaces/{Staircase,StaircaseAction}.lean`,
`TopComb/Basic/PGroupFixed.lean`, `TopComb/TopObstruction`,
`TopComb/AKS/{DeletedProduct,Ozaydin}.lean`,
`TopComb/Rips/Critical/{OddSelector,ModulusSharp}.lean`,
`TopComb/Cohomology/Flags/RealCut.lean`, `TopComb/Cohomology/ThomLine.lean`,
`TopComb/ProjectiveConf/{Flag,CircleBundle,Height}.lean` and `TopComb/HW/Statement.lean`. It also
replays `MetricReconstruction/{Theorem54General,CriticalConnectivity}.lean`. The replay uses
[`KernelReplay.lean`](KernelReplay.lean), which calls the installed `leanchecker` routine
`replayFromImports` directly, one module per process; it is not imported by any mathematical
module. [`verification.log`](verification.log) is the output of a run.

## Layout

```
QuantifyingDiscontinuity/Configuration.lean     configuration spaces and Euclidean representations
QuantifyingDiscontinuity/Defs.lean              normalized differences and the modulus α
QuantifyingDiscontinuity/Background.lean        critical-scale results of Section 2
QuantifyingDiscontinuity/Embedding.lean         Theorem 3.3
QuantifyingDiscontinuity/HaefligerWeber.lean    Theorem 3.1 and Corollary 3.4 for complexes
QuantifyingDiscontinuity/ProjectiveSpace.lean   Theorem 1.1
QuantifyingDiscontinuity/Coindex.lean           Theorems 1.2 and 3.5, Corollary 3.6
QuantifyingDiscontinuity/Detection.lean         Theorem 3.7, Corollary 3.8 and Lemma 3.9
QuantifyingDiscontinuity/DeletedPair.lean       Theorems 1.3, 3.10 and 3.11, thickening map
QuantifyingDiscontinuity/Representation.lean    permutations and orthogonal projection
QuantifyingDiscontinuity/ThickeningAction.lean  permutations on metric thickenings
QuantifyingDiscontinuity/TverbergDefs.lean      almost r-injectivity, α⁽ʳ⁾ and thickness
QuantifyingDiscontinuity/Tverberg.lean          Tverberg bounds and equivariant nonexistence
QuantifyingDiscontinuity/TverbergExistence.lean equivariant maps for r not a prime power
QuantifyingDiscontinuity/RepresentationTwo.lean exact-scale equivariant maps for two factors
QuantifyingDiscontinuity/RegularSimplex.lean    the invariant regular simplex for d = 1
QuantifyingDiscontinuity/CriticalScale.lean     Lemma 4.8 for two factors and for d = 1
QuantifyingDiscontinuity/CriticalSphereTransport.lean  critical connectivity of the sum-zero sphere thickening
QuantifyingDiscontinuity/ThickeningExtension.lean      equivariant extension from the deleted product
QuantifyingDiscontinuity/CriticalScaleGeneral.lean     Lemma 4.8 for all prime powers
QuantifyingDiscontinuity/Normalization.lean     Lemmas 4.10 and 4.11
QuantifyingDiscontinuity/ThicknessLemmas.lean   Lemmas 4.12 and 4.13
QuantifyingDiscontinuity/Thickness.lean         Proposition 4.14, Theorems 1.5 and 4.15
QuantifyingDiscontinuity.lean                   imports of the paper's mathematical modules
Audit.lean                                     statements and axiom checks
KernelReplay.lean                              kernel replay of one module, run by scripts/verify.sh
scripts/verify.sh                              verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
