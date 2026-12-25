# Geometric Methods in Degree Theory for Equivariant Maps

> A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
> Lecture Notes in Mathematics 1632, Springer, Berlin and Heidelberg, 1996.
> ISBN 3-540-61529-6.

This Lean package covers the five chapters, in part. It treats fundamental domains, extension over
finitely many orbit types, comparison of degrees for actions by homeomorphisms and for smooth
actions, winding numbers of equivariant compact vector fields, and maps between spheres of
representations of finite p-groups.

* **[Theorem 1.1](KushkuleyBalanov/Chapter1/MetrizableDomains.lean).** Suppose a compact
  Lie group acts freely on a metrizable space with orbit space of dimension
  `n`. The orbit projection has a section over a dense open set. The section image
  and its closure have dimension `n`. The points added by taking the closure and
  the omitted part of the orbit space each have dimension less than `n`. For a
  [finite group](KushkuleyBalanov/Chapter1/DomainDimension.lean) the section image is
  open and the union of all translates of its frontier has dimension less than `n`.
* **[Theorem 1.3](KushkuleyBalanov/Chapter1/LocallyConnected.lean).** Consider a compact Lie group
  acting on a metrizable space. An equivariant map on a closed invariant subset extends if
  there are finitely many orbit types outside it and, for each such type `H`, the corresponding
  quotient stratum has dimension at most `n` and the target is a metrizable space whose fixed
  set of `H` is connected and locally connected through dimension `n − 1`. The bound can vary
  with `H`. Without the condition of global connectedness the map extends to an invariant
  neighbourhood.
* **[Theorems 2.1 and 2.1′](KushkuleyBalanov/Chapter2/PrintedForm.lean).** Let a finite group
  act by homeomorphisms on a closed connected oriented topological manifold `M` of positive
  dimension and on a sphere `S` of the same dimension. Suppose two equivariant maps
  `M → S` are equivariantly homotopic on a closed invariant subset `N`. For each stabilizer
  `H` outside `N`, let `Sᴴ` be locally and globally `k`-connected for `k = 0, …, dim Mᴴ − 1`.
  The degree difference is an integral linear combination of the sizes of the orbits outside `N`.
  In particular the degrees agree modulo the gcd of those sizes.
* **[Corollary 2.4](KushkuleyBalanov/Chapter2/Topological.lean).** Let the group act by
  homeomorphisms on a closed connected oriented topological manifold of positive dimension
  and on an oriented sphere of the same dimension. Suppose two continuous equivariant maps
  to the sphere are equivariantly homotopic on an invariant set containing all points with
  nontrivial stabilizer. Then their degrees are congruent modulo the order of a finite group
  and equal for an infinite compact Lie group.
* **[Theorem 3.1](KushkuleyBalanov/Chapter3/DegreeFormula.lean).** Let a finite group `G` act on a
  closed manifold `M`, locally linearly, and orthogonally on the unit sphere `S`, with
  `dim Mᴷ ≤ dim Sᴷ` for the stabilizers `K`. For two equivariant maps `Φ, Ψ : M → S` there are integers
  `b(K)`, one for each orbit type with `dim Mᴷ = dim Sᴷ`, such that for every subgroup `H` for which
  `Mᴴ` and `Sᴴ` are connected oriented manifolds of the same positive dimension the difference
  `deg Φᴴ − deg Ψᴴ` is the sum of `b(K) α(K, g⁻¹Hg)` over the orbit types `(K)` and the points `gK` of
  `G/K` fixed by `H`. The coefficients `α` are local degrees of maps between normal spheres and do
  not depend on `Φ` and `Ψ`.
* **[Theorem 3.2](KushkuleyBalanov/Chapter3/CompactDegreeFamily.lean).** Let a compact Lie group `G`
  with maximal torus `T` act in the same way, and let `Φ, Ψ : M → S` be equivariant. If `Mᵀ` is empty
  or `dim Mᵀ < dim Sᵀ`, the degrees are equal. If the dimensions of `Mᵀ` and `Sᵀ` agree, the
  difference `deg Φ − deg Ψ` is `a ∑ α(K, T) b(K) χ(G/K)`, a sum over the orbit types `(K)` of maximal
  rank with `dim Mᴷ = dim Sᴷ`, where `a` does not depend on `Φ` and `Ψ`. The same integers `b(K)`
  give the differences of the degrees on `Mᴴ` for all `H` of maximal rank. Theorem 3.2′ is the form for
  maps that are equivariantly homotopic over a closed invariant set.
* **[Corollaries 3.6–3.10](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean).** For finite groups
  the formula of Theorem 3.1 holds for equivariant maps to a closed manifold `N` with a fixed point.
  If the action on `M` is semi-free, `deg Φ ≡ α deg Φᴳ` modulo `|G|`. The coefficients satisfy
  `α(L, H) ≡ α(L, K) α(K, H)` modulo `|W(K, H)|` along a chain `H ≤ K ≤ L`. For abelian groups they
  can be chosen with equality, if the isotropy groups are comparable. These relations also hold for
  compact Lie groups ([CompactCorollaries](KushkuleyBalanov/Chapter3/CompactCorollaries.lean)).
* **[A case of Theorem 3.1](KushkuleyBalanov/Chapter3/Chain.lean).** Let a finite group act on
  an iterated join of three positive-dimensional spheres. The first sphere is fixed,
  the second carries a free action of a nontrivial quotient with nontrivial kernel,
  and the third carries a free action of the whole group. For maps into a join with
  the corresponding normal actions free, two normal degrees determine the comparison
  formulas on all three fixed spheres. The same integers occur in the different rows.
  This is the case of orthogonal joins with free normal factors.
* **[Lemmas 3.2 and 3.5](KushkuleyBalanov/Chapter3/SubmanifoldDegree.lean).** A closed smooth
  oriented submanifold `N` of an oriented manifold `M` has exactly one integral Thom class with value
  one on the normal fibres, and its cap product with the fundamental class of `M` along a compact
  subset of `N` is the image of the fundamental class of `N`. A proper map into a vector space that
  is adapted to a family of submanifolds and subspaces has local degree zero if `N` has larger
  dimension than its subspace; if the degree is not zero, a disc orthogonal to `N` at a zero has its
  boundary mapped outside the subspace.
* **[Lemma 3.2 for vector bundles](KushkuleyBalanov/Chapter3/ThomBundle.lean).** For an oriented
  real vector bundle with compatible normal-first orientations, capping the
  fundamental class along the zero section over a compact set with the integral
  Thom class gives the image of the base fundamental class under the section.
  The same identity holds in tubes with a fibrewise contraction and in product
  tubes. The relative open set is the part of the tube over the complement of the
  compact set, or an open set containing the product tube over this complement.
* **[Lemmas 3.6 and A](KushkuleyBalanov/Chapter3/InvariantFoliation.lean).** Let a finite group act
  effectively and smoothly on a compact connected manifold, and let `M′` be the union of the
  nonprincipal orbits. There is a smooth invariant function with zero set `M′` and without critical
  points at small positive values. Every neighbourhood of `M′` contains a closed invariant
  neighbourhood with smooth boundary and an invariant foliation of its part outside `M′` by smooth
  curves that end in `M′`. The projection along the curves is continuous and equivariant.
* **[Lemmas 3.6 and A for compact Lie groups](KushkuleyBalanov/Chapter3/InvariantFoliationCompact.lean).**
  The same conclusions hold for smooth actions of compact Lie groups on closed manifolds with
  connected orbit space, where `M′` is the union of the nonprincipal orbits (Remark 3.4).
* **[Remark 3.3 for compact Lie groups](KushkuleyBalanov/Chapter3/InvariantFoliationFixed.lean).**
  The conclusions also hold for the action of `N(H)` on `Mᴴ`, for every subgroup `H`, with the set of
  the points of `Mᴴ` whose isotropy group is larger than `H` in the place of `M′`.
* **[Lemma B](KushkuleyBalanov/Chapter3/GeneralPosition.lean).** For a free smooth
  finite group action on a compact manifold without boundary of dimension `d − k`,
  there is a smooth equivariant map into the open unit ball in a representation
  of dimension `d + 1` in general position with respect to any given finite family
  of subspaces. The inverse image of all translates of a subspace `L` has covering
  dimension at most `dim L − k − 1`. It is finite for `dim L = k + 1` and empty
  for `dim L ≤ k`. Two relative versions allow prescribed values.
* **[Lemma 3.8](KushkuleyBalanov/Chapter3/CylinderZeros.lean).** Let a finite group act locally
  linearly, for example smoothly, on a compact space `M`, with `dim Mᴷ ≤ dim Sᴷ` for the stabilizers
  `K`, where `S` is the unit sphere of an orthogonal representation. Two equivariant maps from `M` to
  `S` extend to an equivariant map from `M × [0, 1]` to the unit ball with the conditions (i)–(v) of
  the lemma. It has finitely many zeros, and near each of them it is a product with a normal map whose
  degrees are the coefficients `α(K, H)` up to one sign. Condition (vi) is a separate theorem.
* **[Lemma 3.8, semifree representation spheres (in part)](KushkuleyBalanov/Chapter3/SemifreeExtension.lean).**
  Let a finite group act orthogonally on E and V and freely off the fixed
  points of the unit sphere of E. Suppose `0 < dim Eᴳ ≤ dim Vᴳ` and
  `dim E ≤ dim V`. Any two equivariant maps from the sphere of E to the
  sphere of V extend to a ball-valued cylinder map with finitely many zeros.
  At every fixed zero the extension uses the same map of normal spheres.
  With equality in both comparisons and compatible orientations, the normal
  cone index multiplies the sum of the fixed-cylinder indices to give the
  ambient contribution of those zeros. In rank one this factor is the sign
  of an isometry of lines.
* **[Lemma 3.8, three stabilizers on representation spheres (in part)](KushkuleyBalanov/Chapter3/ChainZeros.lean).**
  Suppose each stabilizer on the source sphere is trivial, a specified subgroup
  H or the whole group G. For each of these subgroups K assume
  `dim Eᴷ ≤ dim Vᴷ`. Any two equivariant sphere-valued ends admit an extension
  to the closed ball in V with finitely many zeros. At each zero, equality
  holds for its stabilizer. This includes empty fixed spheres. For a normal H
  and positive source fixed ranks, [the construction](KushkuleyBalanov/Chapter3/ChainCylinder.lean)
  gives compatible normal models. With matching ranks and compatible
  orientations, two successive normal indices give the common factor in the
  contribution of the G-fixed zeros.
* **[Lemma 3.9](KushkuleyBalanov/Chapter3/MaximalRank.lean).** Let `K` be a closed subgroup of
  a compact Lie group `G` that contains a maximal torus `T` of `G`. The Euler characteristic
  of `G/K` is the number of cosets of `N(T) ∩ K` in the normalizer `N(T)`.
* **[Theorem 5.2](KushkuleyBalanov/Chapter5/Genus.lean).** Let a nontrivial compact Lie group `G` of
  dimension `m` act smoothly on `Sⁿ`, and let `A` be a closed invariant set such that `G` acts freely
  on `Sⁿ ∖ A`. If `A` is the image of a compact `k`-dimensional manifold under a smooth map, then the
  genus of `Sⁿ ∖ A` is at least `(n − k)/(1 + m)`. The same bound holds for the
  Lusternik–Schnirelmann category of the orbit space (Corollary 5.1).
* **[Theorem 5.3](KushkuleyBalanov/Chapter5/SphericalHarmonics.lean).** Let `n = 2m + 1`, let `S` be
  the unit sphere of the space `H(n, l)` of spherical harmonics with the action of `SO(n)`, and let
  `A` be the set of the points with nontrivial isotropy group. The genus of `S ∖ A` is at least
  `(dim H(n, l) − d(n, l) − 2m²)/(m(2m + 1) + 1)`, where `d(n, l)` is the largest dimension of the
  fixed space of a rotation that is not the identity.
* **[Theorem 5.4, the equivariant Hopf theorem](KushkuleyBalanov/Chapter5/EquivariantHopf.lean).** Let
  `X` be a `G`-complex with finitely many orbit types for a compact Lie group `G`, and let `Y` be a
  `G`-space with highly connected fixed sets. Then there are `G`-maps `X → Y`. Let `Φ` be the set of
  the isotropy groups `H` with finite `N(H)/H` for which `Yᴴ` has the infinite cyclic homotopy group
  `π_{n(H)}`, `n(H) = dim Xᴴ`. Under a condition on the cohomology of the pairs `(Xᴴ, X^{>H})`, two
  `G`-maps are `G`-homotopic if and only if they agree on the generators of `H^{n(H)}(Yᴴ; ℤ)` for all
  `H` in `Φ`. The condition holds for smooth actions of nilpotent groups with compatible orientations.
* **[Theorem 5.5](KushkuleyBalanov/Chapter5/ManifoldClassification.lean).** Let a finite group `G`
  act on a closed manifold `M` and orthogonally on the sphere `S`, let `A ⊆ M` be closed and
  invariant, and let `dim Mᴴ ≤ dim Sᴴ` for the stabilizers `H` outside `A`. Every equivariant map
  `A → S` extends to `M`. The degrees on the fixed sets of two extensions differ as in Theorem 3.1,
  and all integers `b(K)` occur. Under a condition on cohomology, which holds for nilpotent groups
  with compatible orientations, two extensions are equivariantly homotopic if and only if all `b(K)`
  are zero. For compact Lie groups the results hold for `dim Mᴴ ≤ dim Sᴴ + dim W(H)`, with the
  degrees on the fixed sets of the subgroups of maximal rank
  ([CompactClassification](KushkuleyBalanov/Chapter5/CompactClassification.lean)).
* **[Theorem 5.6](KushkuleyBalanov/Chapter5/ExistenceOfMaps.lean).** Let a finite group `G` act on
  a closed connected oriented manifold `M` of dimension `n ≥ 1`. Let there be an equivariant map
  from `M` to a sphere of dimension `n` with an action of `G` whose degree is prime to the
  greatest common divisor `α(G) > 1` of the sizes of the orbits of `M`. If `M` has an equivariant map to a
  metrizable space `N`, then `Hₙ(N; ℤ) ≠ 0` and `n ≤ dim N`. The fixed sets of the sphere are
  highly connected compared with the dimensions of the orbit types of `M` and `N`.
* **[Theorems 5.7R and 5.7C, the theorem of Atiyah and Tall](KushkuleyBalanov/Chapter5/AtiyahTall.lean).**
  Let `V` and `W` be orthogonal or unitary representations of a finite `p`-group `G`. There is
  an equivariant map `S(V) → S(W)` of degree prime to `p` if and only if the irreducible
  components of `V` and `W` are conjugate in pairs under the Galois group. An equivalent
  condition is `dim Vᴴ = dim Wᴴ` for all subgroups `H`.
* **[Theorem 5.8](KushkuleyBalanov/Chapter5/PrimeDegree.lean).** Let a finite `p`-group `G` act on a
  closed oriented manifold `M` with connected oriented fixed sets, and let `S(V)` be the unit sphere
  of a representation with `dim S(V) = dim M` and `dim Mᴷ ≤ dim S(Vᴷ)` for all isotropy groups `K`.
  There is an equivariant map `M → S(V)` of degree prime to `p` if and only if, for each minimal
  orbit type `(H)`, `Mᴴ` and `S(Vᴴ)` have the same dimension, there is such a map `Mᴴ → S(Vᴴ)`, and
  the representations of `H` normal to `Mᴴ` and `Vᴴ` have components that are conjugate in pairs.

## Results

The Lean namespace is `KushkuleyBalanov`. The guides to Chapters
[1](KushkuleyBalanov/Chapter1/README.md), [2](KushkuleyBalanov/Chapter2/README.md) and
[3](KushkuleyBalanov/Chapter3/README.md) give page references and restrictions. General results are in the shared library under
[degree theory](../../lib/TopComb/Index/EquivHopf),
[dimension theory](../../lib/TopComb/Dimension) and
[transformation groups](../../lib/TopComb/TransformationGroups). A row can list special cases
and variants of the printed result; the differences are described below.

### Chapter 1

Fundamental domains and extension of equivariant maps. Actions, bundles, covering dimension, degree and joins, fundamental domains and their iteration, extension of maps and homotopies, fixed sets and equivariant neighbourhood retracts.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1_finite`, `theorem_1_1`, `theorem_1_1_of_finite_dim`, `theorem_1_1_of_local_sections`, `theorem_1_1_of_slices`, `theorem_1_1_quasi` | [`DomainDimension.lean`](KushkuleyBalanov/Chapter1/DomainDimension.lean), [`FundamentalDomain.lean`](KushkuleyBalanov/Chapter1/FundamentalDomain.lean), [`Section2.lean`](KushkuleyBalanov/Chapter1/Section2.lean) |
| Theorem 1.1, metrizable spaces | `theorem_1_1_metric`, `theorem_1_1_metric_of_finite_dim`, `theorem_1_1_metric_finite` | [`MetrizableDomains.lean`](KushkuleyBalanov/Chapter1/MetrizableDomains.lean) |
| Theorem 1.2 | `theorem_1_2_local`, `theorem_1_2`, `theorem_1_2_metric_local`, `theorem_1_2_metric` | [`Borsuk.lean`](KushkuleyBalanov/Chapter1/Borsuk.lean), [`LocallyConnected.lean`](KushkuleyBalanov/Chapter1/LocallyConnected.lean) |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_local`, `theorem_1_3_metric`, `theorem_1_3_metric_local` | [`Kuratowski.lean`](KushkuleyBalanov/Chapter1/Kuratowski.lean), [`LocallyConnected.lean`](KushkuleyBalanov/Chapter1/LocallyConnected.lean) |
| Proposition 1.1 | `proposition_1_1`, `proposition_1_1_homotopy` | [`Filtration.lean`](KushkuleyBalanov/Chapter1/Filtration.lean) |
| Lemma 1.1 | `lemma_1_1_of_slices`, `lemma_1_1_finite_orbits`, `lemma_1_1` | [`Actions.lean`](KushkuleyBalanov/Chapter1/Actions.lean), [`Gleason.lean`](KushkuleyBalanov/Chapter1/Gleason.lean) |
| Lemma 1.2 | `lemma_1_2` | [`Actions.lean`](KushkuleyBalanov/Chapter1/Actions.lean) |
| Lemma 1.3 | `lemma_1_3_metric`; earlier cases: `lemma_1_3_zero`, `lemma_1_3_separable`, `lemma_1_3_compact`, `lemma_1_3` | [`MetrizableFrontier.lean`](KushkuleyBalanov/Chapter1/MetrizableFrontier.lean), [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.4 | `lemma_1_4` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.5 | `lemma_1_5`; earlier cases: `lemma_1_5_finite`, `lemma_1_5_eq_prod`, `lemma_1_5_eq_prod_euclidean`, `lemma_1_5_le`, `lemma_1_5_of_locallyEuclidean`, `lemma_1_5_of_locallyClosed_cover`, `lemma_1_5_of_isEmbedding`, `lemma_1_5_of_dim_one`, `lemma_1_5_of_cohomology`, `lemma_1_5_of_dim_le_one`, `lemma_1_5_of_infiniteDim`, `lemma_1_5_zero_iff`, `lemma_1_5_of_dim_le_group` | [`ProductDimension.lean`](KushkuleyBalanov/Chapter1/ProductDimension.lean), [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean), [`FreeOrbitDimension.lean`](KushkuleyBalanov/Chapter1/FreeOrbitDimension.lean), [`Morita.lean`](KushkuleyBalanov/Chapter1/Morita.lean) |
| Lemma 1.6 | `lemma_1_6`, `lemma_1_6_countable`; earlier cases: `lemma_1_6_of_orbit_dimension`, `lemma_1_6_locallySmooth`, `lemma_1_6_manifold`, `lemma_1_6_strata`, `lemma_1_6_of_locallyEuclidean_strata`, `lemma_1_6_locallySmooth_of_dim`, `lemma_1_6_of_prod_euclidean`, `lemma_1_6_of_strata_dim_le_one`, `lemma_1_6_of_strata_cohomology`, `lemma_1_6_zero`, `lemma_1_6_finite_zero`, `lemma_1_6_finite_separable`, `lemma_1_6_finite_compact`, `lemma_1_6_finite` | [`MetrizableFrontier.lean`](KushkuleyBalanov/Chapter1/MetrizableFrontier.lean), [`InvariantManifold.lean`](KushkuleyBalanov/Chapter1/InvariantManifold.lean), [`InvariantStrata.lean`](KushkuleyBalanov/Chapter1/InvariantStrata.lean), [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.7 | `lemma_1_7` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.8 | `lemma_1_8` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.9 | `lemma_1_9` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.10 | `lemma_1_10_local`, `lemma_1_10`, `lemma_1_10_sum` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.11 | `lemma_1_11` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.12 | `lemma_1_12` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.13 | `lemma_1_13_fundamentalClass`, `lemma_1_13`, `lemma_1_13_cylinder` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.14 | `lemma_1_14_closure_metric`; earlier cases: `lemma_1_14_zero`, `lemma_1_14_closure_separable`, `lemma_1_14_closure_compact`, `lemma_1_14_closure` | [`MetrizableFrontier.lean`](KushkuleyBalanov/Chapter1/MetrizableFrontier.lean), [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.15 | `lemma_1_15_normalizer`, `lemma_1_15` | [`Section3.lean`](KushkuleyBalanov/Chapter1/Section3.lean) |
| Lemma 1.16 | `lemma_1_16` | [`Section3.lean`](KushkuleyBalanov/Chapter1/Section3.lean) |
| Lemma 1.17 | `lemma_1_17`, `lemma_1_17_of_dim`, `lemma_1_17_metric` | [`Free.lean`](KushkuleyBalanov/Chapter1/Free.lean), [`LocallyConnected.lean`](KushkuleyBalanov/Chapter1/LocallyConnected.lean) |
| Lemma 1.18 | `lemma_1_18`, `lemma_1_18_triangulation`; the manifold with boundary alone: `lemma_1_18_regular_cut` | [`InvariantTriangulation.lean`](KushkuleyBalanov/Chapter1/InvariantTriangulation.lean), [`RegularCut.lean`](KushkuleyBalanov/Chapter1/RegularCut.lean) |
| Lemma 1.18, compact manifolds with boundary | `lemma_1_18_boundary`, `exists_invariant_triangulation_boundary` | [`TriangulationBoundary.lean`](KushkuleyBalanov/Chapter1/TriangulationBoundary.lean) |
| Corollary 1.1 | `corollary_1_1_closed_times`, `corollary_1_1`, `corollary_1_1_local`, `corollary_1_1_metric`, `corollary_1_1_metric_closed_times`, `corollary_1_1_metric_ends`, `corollary_1_1_metric_local` | [`HomotopyExtension.lean`](KushkuleyBalanov/Chapter1/HomotopyExtension.lean), [`LocallyConnected.lean`](KushkuleyBalanov/Chapter1/LocallyConnected.lean) |
| Corollary 1.2 | `corollary_1_2_of_isGENR`, `corollary_1_2`, `corollary_1_2_metric` | [`Homotopy.lean`](KushkuleyBalanov/Chapter1/Homotopy.lean), [`HomotopyExtension.lean`](KushkuleyBalanov/Chapter1/HomotopyExtension.lean), [`LocallyConnected.lean`](KushkuleyBalanov/Chapter1/LocallyConnected.lean) |
| Corollary 1.3 | `corollary_1_3_closed`, `corollary_1_3`, `corollary_1_3_isotropy` | [`Jaworowski.lean`](KushkuleyBalanov/Chapter1/Jaworowski.lean), [`JaworowskiIsotropy.lean`](KushkuleyBalanov/Chapter1/JaworowskiIsotropy.lean) |
| Corollary 1.4 | `corollary_1_4_smooth`, `corollary_1_4_lie`, `corollary_1_4_compl`, `corollary_1_4`, `corollary_1_4_free`, `corollary_1_4_radius`, `corollary_1_4_prescribed_zeros` | [`Ball.lean`](KushkuleyBalanov/Chapter1/Ball.lean), [`Sphere.lean`](KushkuleyBalanov/Chapter1/Sphere.lean) |
| Corollary 1.5 | `corollary_1_5` | [`Ball.lean`](KushkuleyBalanov/Chapter1/Ball.lean) |
| Corollary 1.6 | `corollary_1_6`, `corollary_1_6_weyl`; earlier cases: `corollary_1_6_of_fixed_dimension`, `corollary_1_6_finite`, `corollary_1_6_strata`, `corollary_1_6_metric`, `corollary_1_6_metric_finite` | [`ProductDimension.lean`](KushkuleyBalanov/Chapter1/ProductDimension.lean), [`Extendability.lean`](KushkuleyBalanov/Chapter1/Extendability.lean), [`ExtendablePairs.lean`](KushkuleyBalanov/Chapter1/ExtendablePairs.lean) |
| Remark 1.1 | `remark_1_1_a`, `remark_1_1_b` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Remark 1.2 | `remark_1_2`, `remark_1_2_equivariant` | [`Join.lean`](KushkuleyBalanov/Chapter1/Join.lean) |

### Chapter 2

Degree theory for equivariant maps of manifolds. Theorems 2.1 and 2.1′, Lemmas 2.1, 2.2 and 2.4, Lemma 2.3 for infinite compact Lie groups, Corollaries 2.1, 2.2 and 2.8, cases of the other corollaries, Examples 2.1 and 2.3, a variant of Example 2.2.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 2.1′ | `theorem_2_1_prime_connected`; other versions: `theorem_2_1_prime_mixed`, `theorem_2_1_prime_of_partition_homeomorph`, `theorem_2_1_prime_of_partition`, `theorem_2_1_prime_orthogonal`, `theorem_2_1_prime`, `theorem_2_1_prime_topological` | [`PrintedForm.lean`](KushkuleyBalanov/Chapter2/PrintedForm.lean), [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`OrbitPieces.lean`](KushkuleyBalanov/Chapter2/OrbitPieces.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Theorem 2.1 | `theorem_2_1_connected`, `theorem_2_1_connected_dvd`; other versions: `theorem_2_1_mixed`, `theorem_2_1_mixed_dvd`, `theorem_2_1_mixed_of_dvd_index`, `theorem_2_1_of_partition`, `theorem_2_1_orthogonal`, `theorem_2_1_mod_actionKernel`, `theorem_2_1`, `theorem_2_1_topological` | [`PrintedForm.lean`](KushkuleyBalanov/Chapter2/PrintedForm.lean), [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`OrbitPieces.lean`](KushkuleyBalanov/Chapter2/OrbitPieces.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Lemma 2.1 | `lemma_2_1` | [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean) |
| Lemma 2.2 | `lemma_2_2`, `lemma_2_2_mixed`, `lemma_2_2_topological` | [`Extension.lean`](KushkuleyBalanov/Chapter2/Extension.lean), [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Lemma 2.3 | `lemma_2_3` | [`Subgroups.lean`](KushkuleyBalanov/Chapter2/Subgroups.lean) |
| Lemma 2.4 | `lemma_2_4` | [`Subgroups.lean`](KushkuleyBalanov/Chapter2/Subgroups.lean) |
| Corollary 2.1 | `corollary_2_1_connected`; other versions: `corollary_2_1_mixed`, `corollary_2_1_orthogonal`, `corollary_2_1`, `corollary_2_1_free` | [`PrintedForm.lean`](KushkuleyBalanov/Chapter2/PrintedForm.lean), [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.2 | `corollary_2_2_connected`; other versions: `corollary_2_2`, `corollary_2_2_orthogonal` | [`PrintedForm.lean`](KushkuleyBalanov/Chapter2/PrintedForm.lean), [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean) |
| Corollary 2.3 | `corollary_2_3` | [`TorusComparison.lean`](KushkuleyBalanov/Chapter2/TorusComparison.lean) |
| Corollary 2.4 | `corollary_2_4_finite`, `corollary_2_4_infinite`, `corollary_2_4`, `corollary_2_4_free`, `corollary_2_4_of_eq`, `corollary_2_4_topological` | [`Section2.lean`](KushkuleyBalanov/Chapter2/Section2.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Corollary 2.5 | `corollary_2_5_of_dim`, `corollary_2_5`, `corollary_2_5_topological_kernel`, `corollary_2_5_topological`, `corollary_2_5_finiteSubgroupModulus`, `corollary_2_5_eq_of_unbounded` | [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`PrincipalTopological.lean`](KushkuleyBalanov/Chapter2/PrincipalTopological.lean) |
| Corollary 2.6 | `corollary_2_6_of_dim`, `corollary_2_6`, `corollary_2_6_topological_kernel`, `corollary_2_6_topological`, `corollary_2_6_finiteSubgroupModulus`, `corollary_2_6_eq_zero_of_unbounded` | [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`PrincipalTopological.lean`](KushkuleyBalanov/Chapter2/PrincipalTopological.lean) |
| Corollary 2.7 | `corollary_2_7_dimension`, `corollary_2_7_finite`, `corollary_2_7_infinite`, `corollary_2_7` | [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.8 | `corollary_2_8_connected`, `isCoprime_degree_connected`; other versions: `corollary_2_8`, `corollary_2_8_orthogonal`, `corollary_2_8_of_free_subgroup` | [`PrintedForm.lean`](KushkuleyBalanov/Chapter2/PrintedForm.lean), [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.9 | `corollary_2_9_torus`, `corollary_2_9_maximalTorus`, `corollary_2_9_lieRank`; the example O(3) on S²: `exists_degree_ne_of_transitive`; other versions: `corollary_2_9_of_no_torsion`, `corollary_2_9_of_embedding`, `corollary_2_9_abelian`, `corollary_2_9_abelian_eq`, `corollary_2_9_countable_conjugacy` | [`MaximalTorusComparison.lean`](KushkuleyBalanov/Chapter2/MaximalTorusComparison.lean), [`SubgroupComparison.lean`](KushkuleyBalanov/Chapter2/SubgroupComparison.lean) |
| Example 2.1 | `example_2_1`, `example_2_1_not_congruent` | [`Reflection.lean`](KushkuleyBalanov/Chapter2/Reflection.lean) |
| Example 2.2 | `example_2_2` | [`Translation.lean`](KushkuleyBalanov/Chapter2/Translation.lean) |
| Example 2.3 | `example_2_3`, `example_2_3_not_congruent` | [`Torus.lean`](KushkuleyBalanov/Chapter2/Torus.lean) |

### Chapter 3

Smooth actions and fixed-set degrees. Theorem 3.1 and Corollaries 3.1, 3.2 and 3.6–3.10 for finite groups, Theorems 3.2 and 3.2′ and Corollaries 3.3–3.10 for compact Lie groups. Normalizer indices, comparison on joins, equal-dimension orbit types, torus fixed sets, cap products and local degree, normal discs in product tubes, invariant tubes on spheres, equivariant general position, cylinder extensions with finitely many zeros, gluing over orbit types, cases of the Euler characteristic formula.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 3.1 | `theorem_3_1`, `theorem_3_1_normalizer`, `theorem_3_1_of_normal`, `NormalMap`, `exists_normalMap`, `fixedCosetSum`, `alpha`, `card_fixedPoints_fourGroup`; other versions: `theorem_3_1_three_types`, `theorem_3_1_bottom_single`, `theorem_3_1_bottom_of_dvd`, `theorem_3_1_bottom_of_coprime`, `theorem_3_1_bottom_of_coveringDim`, `theorem_3_1_bottom_equal_types`, `theorem_3_1_semifree` | [`DegreeFormula.lean`](KushkuleyBalanov/Chapter3/DegreeFormula.lean), [`Chain.lean`](KushkuleyBalanov/Chapter3/Chain.lean), [`Comparison.lean`](KushkuleyBalanov/Chapter3/Comparison.lean), [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean), [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Theorem 3.2 | `theorem_3_2_a`, `theorem_3_2`, `theorem_3_2_maximalRank`; the parts: `theorem_3_2_b`, `theorem_3_2_c`, `exists_normalMap_of_fixedRow` | [`CompactDegreeFamily.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFamily.lean), [`CompactDegreeFormula.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFormula.lean) |
| Theorem 3.2′ | `theorem_3_2'_a`, `theorem_3_2'`, `theorem_3_2'_maximalRank`; the parts: `theorem_3_2'_b`, `theorem_3_2'_c` | [`CompactDegreeFamily.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFamily.lean), [`CompactDegreeFormula.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFormula.lean) |
| Proposition 3.1 | `proposition_3_1_a` | [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean) |
| Lemma 3.2 | `lemma_3_2_submanifold`; other versions: `lemma_3_2_point`, `lemma_3_2_product_of_point`, `lemma_3_2_bundle`, `lemma_3_2_product`, `lemma_3_2_project`, `lemma_3_2`, `lemma_3_2_tube`, `lemma_3_2_closed_tube` | [`SubmanifoldDegree.lean`](KushkuleyBalanov/Chapter3/SubmanifoldDegree.lean), [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`ProductCap.lean`](KushkuleyBalanov/Chapter3/ProductCap.lean), [`ThomBundle.lean`](KushkuleyBalanov/Chapter3/ThomBundle.lean), [`ThomProduct.lean`](KushkuleyBalanov/Chapter3/ThomProduct.lean), [`ThomTube.lean`](KushkuleyBalanov/Chapter3/ThomTube.lean), [`TubeCap.lean`](KushkuleyBalanov/Chapter3/TubeCap.lean) |
| Lemma 3.3 | `lemma_3_3_point`, `lemma_3_3_product`, `lemma_3_3_linear`, `lemma_3_3_submodule` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`LinearThom.lean`](KushkuleyBalanov/Chapter3/LinearThom.lean) |
| Lemma 3.4 | `lemma_3_4_point`, `lemma_3_4_product`, `lemma_3_4_linear`, `lemma_3_4_submodule` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`LinearThom.lean`](KushkuleyBalanov/Chapter3/LinearThom.lean) |
| Lemma 3.5 | `lemma_3_5_a`, `lemma_3_5_b`, `lemma_3_5_b_general`, `localDegree_eq_zero_of_excess_nonempty`; for tubes: `lemma_3_5_a_tube`, `lemma_3_5_b_tube` | [`SubmanifoldDegree.lean`](KushkuleyBalanov/Chapter3/SubmanifoldDegree.lean), [`NormalDisc.lean`](KushkuleyBalanov/Chapter3/NormalDisc.lean) |
| Lemma 3.6 | `lemma_3_6`; representation spheres: `lemma_3_6_orthogonal_sphere`, `lemma_3_6_orthogonal_principal` | [`InvariantFoliation.lean`](KushkuleyBalanov/Chapter3/InvariantFoliation.lean), [`Product.lean`](KushkuleyBalanov/Chapter3/Product.lean) |
| Lemma 3.7 | `lemma_3_7_orthogonal` | [`Product.lean`](KushkuleyBalanov/Chapter3/Product.lean) |
| Lemma 3.8 for `dim Mᴷ ≤ dim Sᴷ` | `lemma_3_8`, `lemma_3_8_vi`, `ZeroConditions` | [`CylinderZeros.lean`](KushkuleyBalanov/Chapter3/CylinderZeros.lean) |
| Lemma 3.8, cases | `lemma_3_8_semifree`, `lemma_3_8_semifree_prescribed`, `lemma_3_8_three_stabilizers`, `lemma_3_8_three_zeros` | [`SemifreeExtension.lean`](KushkuleyBalanov/Chapter3/SemifreeExtension.lean), [`SemifreeCylinder.lean`](KushkuleyBalanov/Chapter3/SemifreeCylinder.lean), [`ChainCylinder.lean`](KushkuleyBalanov/Chapter3/ChainCylinder.lean), [`ChainZeros.lean`](KushkuleyBalanov/Chapter3/ChainZeros.lean) |
| Lemma 3.8, ingredients | `lemma_3_8_cylinder_free_complement`, `lemma_3_8_cylinder_regions`, `lemma_3_8_cylinder_on`, `lemma_3_8_cylinder_relative`, `lemma_3_8_cylinder_regular`, `lemma_3_8_cylinder_ends` | [`CylinderPosition.lean`](KushkuleyBalanov/Chapter3/CylinderPosition.lean) |
| Lemma 3.9 | `lemma_3_9_of_le_normalizer`, `lemma_3_9_of_finiteIndex`, `lemma_3_9_iff_multiplicativity`, `lemma_3_9_fixed_cosets`, `lemma_3_9`, `lemma_3_9_of_lieRank_eq`, `lemma_3_9_cech` | [`Euler.lean`](KushkuleyBalanov/Chapter3/Euler.lean), [`Normalizer.lean`](KushkuleyBalanov/Chapter3/Normalizer.lean), [`MaximalRank.lean`](KushkuleyBalanov/Chapter3/MaximalRank.lean) |
| Lemma A | `lemma_A`; representation spheres: `lemma_A_orthogonal` | [`InvariantFoliation.lean`](KushkuleyBalanov/Chapter3/InvariantFoliation.lean), [`SphereTube.lean`](KushkuleyBalanov/Chapter3/SphereTube.lean) |
| Lemma B | `lemma_B_arrangement`, `lemma_B_cylinder_approx`, `lemma_B_free_complement`, `lemma_B_approx_transverse`, `lemma_B_approx_in_dim_supported`, `lemma_B_approx_in_dim`, `lemma_B_approx`, `lemma_B`, `lemma_B_dimension_single`, `lemma_B_dimension_on`, `lemma_B_dimension`, `lemma_B_dimension_of_transverse`, `lemma_B_finite`, `lemma_B_avoidance`, `lemma_B_relative`, `lemma_B_approx_dimH`, `lemma_B_sphereTube` | [`ArrangementPosition.lean`](KushkuleyBalanov/Chapter3/ArrangementPosition.lean), [`CylinderPosition.lean`](KushkuleyBalanov/Chapter3/CylinderPosition.lean), [`FreeComplement.lean`](KushkuleyBalanov/Chapter3/FreeComplement.lean), [`GeneralPosition.lean`](KushkuleyBalanov/Chapter3/GeneralPosition.lean), [`RegularDimension.lean`](KushkuleyBalanov/Chapter3/RegularDimension.lean), [`RelativePosition.lean`](KushkuleyBalanov/Chapter3/RelativePosition.lean), [`TubeDimension.lean`](KushkuleyBalanov/Chapter3/TubeDimension.lean) |
| Corollary 3.1 | `corollary_3_1`; other versions: `corollary_3_1_free_block` | [`DegreeFormula.lean`](KushkuleyBalanov/Chapter3/DegreeFormula.lean), [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Corollary 3.2 | `corollary_3_2`; other versions: `corollary_3_2_a`, `corollary_3_2_a_of_coveringDim`, `corollary_3_2_a_of_notMem_equalDimensionTypes`, `corollary_3_2_b_of_two_rows` | [`DegreeFormula.lean`](KushkuleyBalanov/Chapter3/DegreeFormula.lean), [`Comparison.lean`](KushkuleyBalanov/Chapter3/Comparison.lean), [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean), [`NormalDegree.lean`](KushkuleyBalanov/Chapter3/NormalDegree.lean) |
| Corollary 3.3 | `corollary_3_3`; other versions: `corollary_3_3_a_of_connectivity`, `corollary_3_3_a_of_dim` | [`CompactDegreeFormula.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFormula.lean), [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Corollary 3.4 | `corollary_3_4`, `corollary_3_4_types`, `exists_isotropy_representatives` | [`CompactDegreeFormula.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFormula.lean) |
| Corollary 3.5 | `corollary_3_5`, `corollary_3_5_unique`; other version: `corollary_3_5_of_no_maximalRank` | [`CompactDegreeFormula.lean`](KushkuleyBalanov/Chapter3/CompactDegreeFormula.lean), [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Corollary 3.6 | `corollary_3_6`, `corollary_3_6_map`, `corollary_3_6_pGroup`, `corollary_3_6_self` | [`DegreeCorollaries.lean`](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean) |
| Corollary 3.6, compact Lie groups | `corollary_3_6_maximalRank`, `corollary_3_6_compact`, `corollary_3_6_a`, `corollary_3_6_vanishing`, `corollary_3_6_torus`, `corollary_3_6_e_torus`, `corollary_3_6_e_degree`, `corollary_3_6_e_formula` | [`CompactTargets.lean`](KushkuleyBalanov/Chapter3/CompactTargets.lean) |
| Corollary 3.6, relative form | `corollary_3_6_vanishing_relative`, `corollary_3_6_relative` | [`CompactCorollaries.lean`](KushkuleyBalanov/Chapter3/CompactCorollaries.lean) |
| Corollary 3.7 | `corollary_3_7_a`, `corollary_3_7_b`; other versions: `corollary_3_7_join`, `corollary_3_7_sign`, `corollary_3_7_coprime` | [`DegreeCorollaries.lean`](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean), [`JoinComparison.lean`](KushkuleyBalanov/Chapter3/JoinComparison.lean), [`NormalDegree.lean`](KushkuleyBalanov/Chapter3/NormalDegree.lean), [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Corollary 3.7(c), (d) | `corollary_3_7_c`, `corollary_3_7_d` | [`CompactCorollaries.lean`](KushkuleyBalanov/Chapter3/CompactCorollaries.lean) |
| Corollary 3.7(a), (b), (d) in relative form (p. 54) | `corollary_3_7_a_relative`, `corollary_3_7_b_relative`, `corollary_3_7_d_relative` | [`RelativeCorollaries.lean`](KushkuleyBalanov/Chapter3/RelativeCorollaries.lean) |
| Example for the conditions on dimensions in 3.2(a), 3.3(a) and 3.7(d) | `example_3_2_a`, `example_3_7_d` | [`BlowDownExample.lean`](KushkuleyBalanov/Chapter3/BlowDownExample.lean) |
| Example for the condition on dimensions in Theorem 3.1 and Corollary 3.2(a) | `InvolutionExample.example_3_1` | [`InvolutionExample.lean`](KushkuleyBalanov/Chapter3/InvolutionExample.lean) |
| Corollary 3.8 | `corollary_3_8`, `corollary_3_8_target` | [`DegreeCorollaries.lean`](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean) |
| Corollary 3.8, compact Lie groups | `corollary_3_8_compact`, `corollary_3_8_compact_target` | [`CompactCorollaries.lean`](KushkuleyBalanov/Chapter3/CompactCorollaries.lean) |
| Corollary 3.8 with the orbit types in `O_*(M, N)` only | `corollary_3_8_equalDimension`, `corollary_3_8_equalDimension_target`, `corollary_3_8_compact_equalDimension`, `corollary_3_8_compact_equalDimension_target` | [`RelativeCorollaries.lean`](KushkuleyBalanov/Chapter3/RelativeCorollaries.lean) |
| Corollary 3.9 | `corollary_3_9`, `corollary_3_9_target` | [`DegreeCorollaries.lean`](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean) |
| Corollary 3.9, compact abelian Lie groups | `corollary_3_9_compact`, `corollary_3_9_compact_target` | [`CompactCorollaries.lean`](KushkuleyBalanov/Chapter3/CompactCorollaries.lean) |
| Corollary 3.9, an example for the condition on the isotropy groups | `ChainExample.example_3_9` | [`ChainExample.lean`](KushkuleyBalanov/Chapter3/ChainExample.lean) |
| Corollary 3.10 | `corollary_3_10` | [`DegreeCorollaries.lean`](KushkuleyBalanov/Chapter3/DegreeCorollaries.lean) |
| Corollary 3.10 for a target manifold (p. 53) | `corollary_3_10_target` | [`DegreeCorollariesTarget.lean`](KushkuleyBalanov/Chapter3/DegreeCorollariesTarget.lean) |
| Corollary 3.10, compact abelian Lie groups | `corollary_3_10_compact`, `corollary_3_10_compact_target` | [`CompactCorollaries.lean`](KushkuleyBalanov/Chapter3/CompactCorollaries.lean) |
| Corollaries 3.8 and 3.9 in relative form (p. 54) | `corollary_3_8_relative`, `corollary_3_8_relative_target`, `corollary_3_9_relative`, `corollary_3_9_relative_target` | [`RelativeCorollaries.lean`](KushkuleyBalanov/Chapter3/RelativeCorollaries.lean) |
| Corollary 3.10 in relative form (p. 54) | `corollary_3_10_relative`, `corollary_3_10_relative_compact`, `corollary_3_10_relative_compact_target` | [`RelativeCorollaries.lean`](KushkuleyBalanov/Chapter3/RelativeCorollaries.lean) |
| Example for the condition on isotropy groups in Corollary 3.10 | `IncomparableExample.example_3_10` | [`IncomparableExample.lean`](KushkuleyBalanov/Chapter3/IncomparableExample.lean) |
| Corollary 3.11 | `corollary_3_11`; integral degrees: `corollary_3_11_oriented`, `corollary_3_11_integral`; the bound on the dimensions: `corollary_3_11_dimension_condition` | [`InvolutionDegree.lean`](KushkuleyBalanov/Chapter3/InvolutionDegree.lean) |
| Corollary 3.12 | `corollary_3_12_of_coveringDim` | [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean) |
| Remark 3.1 | `remark_3_1`, `remark_3_1_maximalRank` | [`Normalizer.lean`](KushkuleyBalanov/Chapter3/Normalizer.lean) |
| Remark 3.2 | `remark_3_2`; representation spheres: `remark_3_2_orthogonal`, `remark_3_2_dimension_orthogonal` | [`InvariantFoliation.lean`](KushkuleyBalanov/Chapter3/InvariantFoliation.lean), [`SphereTube.lean`](KushkuleyBalanov/Chapter3/SphereTube.lean), [`TubeDimension.lean`](KushkuleyBalanov/Chapter3/TubeDimension.lean) |
| Remark 3.3 | `remark_3_3`; representation spheres: `remark_3_3_orthogonal_sphere` | [`InvariantFoliation.lean`](KushkuleyBalanov/Chapter3/InvariantFoliation.lean), [`StratumProduct.lean`](KushkuleyBalanov/Chapter3/StratumProduct.lean) |
| Remark 3.3, compact Lie groups | `remark_3_3_compact`, `remark_3_3_compact_function` | [`InvariantFoliationFixed.lean`](KushkuleyBalanov/Chapter3/InvariantFoliationFixed.lean) |
| Remark 3.4, compact Lie groups | `remark_3_4_lemma_3_6`, `remark_3_4_lemma_A`, `remark_3_4_projection`, `remark_3_4_orbit_types`, `remark_3_4_finite` | [`InvariantFoliationCompact.lean`](KushkuleyBalanov/Chapter3/InvariantFoliationCompact.lean) |
| Example for Remark 3.4, two circles in the torus | `SubmanifoldFamilies.remark_3_4_example` | [`SubmanifoldFamilies.lean`](KushkuleyBalanov/Chapter3/SubmanifoldFamilies.lean) |

### Chapter 4

Winding numbers of equivariant compact vector fields in spaces of arbitrary dimension: Lemmas 4.1–4.5, Proposition 4.1, Theorem 4.1, Corollaries 4.1 and 4.2, Theorem 4.2, and Remark 4.1. The [chapter guide](KushkuleyBalanov/Chapter4/README.md) describes the definitions.

| Book | Lean | File |
| --- | --- | --- |
| Lemma 4.1 | `exists_equivariant_of_almost_equivariant`, `lemma_4_1`, `lemma_4_1_orbit_types` | [`AlmostEquivariant.lean`](KushkuleyBalanov/Chapter4/AlmostEquivariant.lean) |
| Lemma 4.2 | `lemma_4_2` | [`Auxiliary.lean`](KushkuleyBalanov/Chapter4/Auxiliary.lean) |
| Lemma 4.3 | `lemma_4_3` | [`Auxiliary.lean`](KushkuleyBalanov/Chapter4/Auxiliary.lean) |
| Lemma 4.4 | `lemma_4_4` | [`Auxiliary.lean`](KushkuleyBalanov/Chapter4/Auxiliary.lean) |
| Lemma 4.5 | `lemma_4_5`, `exists_pow_eq_one_opNorm_sub_le` | [`Auxiliary.lean`](KushkuleyBalanov/Chapter4/Auxiliary.lean) |
| Proposition 4.1 | `proposition_4_1` | [`Auxiliary.lean`](KushkuleyBalanov/Chapter4/Auxiliary.lean) |
| M-manifold | `IsMManifoldBoundary`, `isMManifoldBoundary_ball`, `IsMManifoldBoundary.eq_one_of_fixed` | [`MManifold.lean`](KushkuleyBalanov/Chapter4/MManifold.lean) |
| Theorem 4.1 | `theorem_4_1` | [`Winding.lean`](KushkuleyBalanov/Chapter4/Winding.lean) |
| Corollary 4.1 | `corollary_4_1` | [`Winding.lean`](KushkuleyBalanov/Chapter4/Winding.lean) |
| Corollary 4.2 | `corollary_4_2`, `windingNumber_eq_of_unbounded_orders` | [`Winding.lean`](KushkuleyBalanov/Chapter4/Winding.lean) |
| Theorem 4.2(a), (b), free actions | `theorem_4_2_free` | [`Winding.lean`](KushkuleyBalanov/Chapter4/Winding.lean) |
| Theorem 4.2 | `theorem_4_2_a`, `theorem_4_2_a_ne_zero`, `theorem_4_2_b`, `theorem_4_2_c`, `theorem_4_2_c_ne_zero`, `theorem_4_2_d`; finite groups: `theorem_4_2_a_finite`, `theorem_4_2_c_finite`, `theorem_4_2_d_finite`; other version: `theorem_4_2_d_weyl` | [`WindingOrbitTypes.lean`](KushkuleyBalanov/Chapter4/WindingOrbitTypes.lean) |
| Remark 4.1, finite groups | `remark_4_1_formula`, `remark_4_1`, `remark_4_1_of_isPGroup` | [`WindingOrbitTypes.lean`](KushkuleyBalanov/Chapter4/WindingOrbitTypes.lean) |
| Remark 4.1, compact Lie groups | `remark_4_1_theorem_3_2_a`, `remark_4_1_theorem_3_2_a_zero`, `remark_4_1_theorem_3_2_b`, `remark_4_1_theorem_3_2_c`, `remark_4_1_corollary_3_3`, `remark_4_1_corollary_3_5`, `remark_4_1_corollary_3_5_unique` | [`WindingCompact.lean`](KushkuleyBalanov/Chapter4/WindingCompact.lean) |
| Remark 4.1, free complement | `remark_4_1_free` | [`Winding.lean`](KushkuleyBalanov/Chapter4/Winding.lean) |

### Chapter 5

Section 5.2: the genus of the free part of a sphere with a group action, and of spheres of spherical harmonics. Section 5.3: classification of equivariant maps up to homotopy, for maps from manifolds to spheres in terms of degrees, and groups of order `pq` (Example 5.5, Propositions 5.4 and 5.5). Section 5.4: lower bounds for the dimension of targets of equivariant maps. Section 5.5: the theorem of Atiyah and Tall for finite p-groups, Lemmas 5.3–5.6, Theorems 5.7R and 5.7C, maps of degree prime to p from manifolds (Theorem 5.8, Corollary 5.5), Remarks 5.11 (in part), 5.12 and 5.13.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 5.2 | `theorem_5_2_compact`; `gen`, `theorem_5_2`, `theorem_5_2_empty` | [`CompactGenus.lean`](KushkuleyBalanov/Chapter5/CompactGenus.lean), [`Genus.lean`](KushkuleyBalanov/Chapter5/Genus.lean) |
| Corollary 5.1 | `corollary_5_1`, `corollary_5_1_empty` | [`Genus.lean`](KushkuleyBalanov/Chapter5/Genus.lean) |
| Remark 5.3 | `remark_5_3`, `remark_5_3_dim`, `remark_5_3_genus` | [`NonprincipalStratum.lean`](KushkuleyBalanov/Chapter5/NonprincipalStratum.lean) |
| Proposition 5.1 | `proposition_5_1` | [`Genus.lean`](KushkuleyBalanov/Chapter5/Genus.lean) |
| Lemma 5.2 | `lemma_5_2`, `lemma_5_2_empty`; the range of `p`: `lemma_5_2_antipodal` | [`Genus.lean`](KushkuleyBalanov/Chapter5/Genus.lean) |
| Dimensions and (5.21), Section 5.2.4 | `finrank_P`, `finrank_H`, `isGreatest_d`, `d_of_even`, `d_of_odd`, `d_five_three` | [`SphericalHarmonics.lean`](KushkuleyBalanov/Chapter5/SphericalHarmonics.lean) |
| Theorem 5.3 | `theorem_5_3`, `exists_orthogonal_model` | [`SphericalHarmonics.lean`](KushkuleyBalanov/Chapter5/SphericalHarmonics.lean) |
| Properties 1) and 2) of `γ(n, l)`, p. 101 | `ceil_gamma_three`, `freeLocus_eq_empty`, `ceil_gamma_one`, `ceil_gamma_two`, `ceil_gamma_three_right`, `ceil_gamma_four` | [`SphericalHarmonics.lean`](KushkuleyBalanov/Chapter5/SphericalHarmonics.lean) |
| Property 3) of `γ(n, l)`, p. 101 | `gamma_monotone`, `ceil_gamma_monotone` | [`HarmonicsMonotone.lean`](KushkuleyBalanov/Chapter5/HarmonicsMonotone.lean) |
| Proposition 5.2 | `proposition_5_2`, `proposition_5_2_extension` | [`ExtensionClasses.lean`](KushkuleyBalanov/Chapter5/ExtensionClasses.lean) |
| Proposition 5.3 | `proposition_5_3` | [`ExtensionClasses.lean`](KushkuleyBalanov/Chapter5/ExtensionClasses.lean) |
| Basic Lemma, Section 5.3.2 | `basicLemma_i`, `basicLemma_ii`, `basicLemma_iii` | [`ExtensionClasses.lean`](KushkuleyBalanov/Chapter5/ExtensionClasses.lean) |
| Corollary 5.2 | `corollary_5_2`, `corollary_5_2_ordinary`, `corollary_5_2_bijective` | [`ExtensionClasses.lean`](KushkuleyBalanov/Chapter5/ExtensionClasses.lean) |
| Theorem 5.4 | `theorem_5_4_a`, `theorem_5_4_b`, `theorem_5_4_c`, `theorem_5_4_d`, `theorem_5_4_d_iff` | [`EquivariantHopf.lean`](KushkuleyBalanov/Chapter5/EquivariantHopf.lean) |
| Theorem 5.5 | `theorem_5_5_a`, `theorem_5_5_b`, `theorem_5_5_c`, `theorem_5_5_d`, `theorem_5_5_d_iff`; with normalizers: `theorem_5_5_b_normalizer`, `theorem_5_5_b_of_normal`, `theorem_5_5_c_normalizer`; condition (5.25): `theorem_5_5_condition_iff`, `theorem_5_5_condition_of_isNilpotent` | [`ManifoldClassification.lean`](KushkuleyBalanov/Chapter5/ManifoldClassification.lean) |
| Theorem 5.5, compact Lie groups | `theorem_5_5_a_lie`, `theorem_5_5_b_vanishing`, `theorem_5_5_c_lie`, `theorem_5_5_b_lie`, `theorem_5_5_b_maximalRank`, `theorem_5_5_d_lie`, `theorem_5_5_d_iff_lie`, `theorem_5_5_condition_iff_lie`; normal maps: `exists_normalMap_off_lie` | [`CompactClassification.lean`](KushkuleyBalanov/Chapter5/CompactClassification.lean) |
| Corollary 5.3 | `corollary_5_3_b`, `corollary_5_3_b_degree`, `corollary_5_3_c`, `corollary_5_3_d` | [`ManifoldClassification.lean`](KushkuleyBalanov/Chapter5/ManifoldClassification.lean) |
| Corollary 5.3, compact Lie groups | `corollary_5_3_a_lie`, `corollary_5_3_a_extension`, `corollary_5_3_b_lie`, `corollary_5_3_c_lie`, `corollary_5_3_d_lie` | [`CompactClassification.lean`](KushkuleyBalanov/Chapter5/CompactClassification.lean) |
| Example for the condition on dimensions in Corollary 5.3(a) | `example_5_3_a` | [`BlowDownExample.lean`](KushkuleyBalanov/Chapter3/BlowDownExample.lean) |
| Corollary 5.4, finite groups | `corollary_5_4`, `corollary_5_4_c` | [`AbelianClassification.lean`](KushkuleyBalanov/Chapter5/AbelianClassification.lean) |
| Corollary 5.4, compact abelian Lie groups | `corollary_5_4_lie`, `corollary_5_4_c_lie` | [`CompactClassificationAbelian.lean`](KushkuleyBalanov/Chapter5/CompactClassificationAbelian.lean) |
| Example for the condition on isotropy groups in Corollary 5.4(a), (b) | `IncomparableExample.example_5_4` | [`AbelianClassificationExample.lean`](KushkuleyBalanov/Chapter5/AbelianClassificationExample.lean) |
| Remark 5.5 | `remark_5_5_extension`, `remark_5_5_homotopy`, `remark_5_5_infinite`; relative to a subcomplex: `remark_5_5_relative_a_of_dim`, `remark_5_5_relative_a`, `remark_5_5_relative_b`, `remark_5_5_relative_b_absolute`, `remark_5_5_relative_c_pair`, `remark_5_5_relative_surjective`, `remark_5_5_relative_c`, `remark_5_5_relative_c_maps`, `remark_5_5_relative_d`, `remark_5_5_relative_d_iff`, `remark_5_5_relative_condition_iff`, `remark_5_5_relative_classes`, `remark_5_5_relative_over`, `remark_5_5_relative_degrees`, `remark_5_5_relative_degrees_iff`, `remark_5_5_relative_degrees_realization` | [`EquivariantHopf.lean`](KushkuleyBalanov/Chapter5/EquivariantHopf.lean), [`RelativeHopf.lean`](KushkuleyBalanov/Chapter5/RelativeHopf.lean) |
| Remark 5.6 | `remark_5_6`, `remark_5_6_connected`, `remark_5_6_classification`, `remark_5_6_nilpotent` | [`EquivariantHopf.lean`](KushkuleyBalanov/Chapter5/EquivariantHopf.lean) |
| Example 5.5 | `example_5_5_irreducible`, `example_5_5_induced`, `example_5_5_directSum`, `example_5_5_finrank`, `example_5_5_stabilizer`, `example_5_5_orbitTypes`, `example_5_5_dim` | [`IrreducibleRepresentations.lean`](KushkuleyBalanov/Chapter5/IrreducibleRepresentations.lean), [`SemidirectProducts.lean`](KushkuleyBalanov/Chapter5/SemidirectProducts.lean) |
| Proposition 5.4 | `proposition_5_4_a`, `proposition_5_4_b`, `proposition_5_4_c` | [`SemidirectProducts.lean`](KushkuleyBalanov/Chapter5/SemidirectProducts.lean) |
| Proposition 5.5 | `proposition_5_5_sphere`, `proposition_5_5_a`, `proposition_5_5_b₁`, `proposition_5_5_b₂` | [`SemidirectProducts.lean`](KushkuleyBalanov/Chapter5/SemidirectProducts.lean) |
| Property (Γ), Proposition 5.6 | `PropertyGamma`, `proposition_5_6` | [`ExistenceOfMaps.lean`](KushkuleyBalanov/Chapter5/ExistenceOfMaps.lean) |
| Property (Γ′), Theorem 5.6 | `PropertyGammaPrime`, `theorem_5_6`, `theorem_5_6_of_property` | [`ExistenceOfMaps.lean`](KushkuleyBalanov/Chapter5/ExistenceOfMaps.lean) |
| Remark 5.9 | `remark_5_9_finite`, `remark_5_9_finite_index`, `remark_5_9`, `remark_5_9_unique`, `remark_5_9_torus`, `remark_5_9_fixed` | [`ExistenceOfMapsSmooth.lean`](KushkuleyBalanov/Chapter5/ExistenceOfMapsSmooth.lean) |
| Theorem 5.7R | `theorem_5_7_real`, `theorem_5_7_real_components`, `theorem_5_7_real_oriented` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Theorem 5.7C | `theorem_5_7_complex`, `theorem_5_7_complex_components` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Lemma 5.3 | `lemma_5_3`, `lemma_5_3_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Lemma 5.4 | `lemma_5_4`, `lemma_5_4_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Lemma 5.5 | `lemma_5_5`, `lemma_5_5_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Lemma 5.6 | `lemma_5_6`, `lemma_5_6_faithful`, `lemma_5_6_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Theorem 5.8 | `theorem_5_8`, `theorem_5_8_dim` | [`PrimeDegree.lean`](KushkuleyBalanov/Chapter5/PrimeDegree.lean) |
| Theorem 5.8 for odd `p`, orientations of the fixed sets (p. 46) | `theorem_5_8_odd`, `orientable_fixedSet` | [`PrimeDegreeOdd.lean`](KushkuleyBalanov/Chapter5/PrimeDegreeOdd.lean) |
| Theorem 5.8, an example for condition (c) | `PrimeExample.example_5_8` | [`PrimeDegreeExamples.lean`](KushkuleyBalanov/Chapter5/PrimeDegreeExamples.lean) |
| Corollary 5.5 | `corollary_5_5`, `corollary_5_5_exists` | [`PrimeDegree.lean`](KushkuleyBalanov/Chapter5/PrimeDegree.lean) |
| Remark 5.11 | `remark_5_11` | [`FixedSetDimensions.lean`](KushkuleyBalanov/Chapter5/FixedSetDimensions.lean) |
| Remark 5.12 | `remark_5_12`, `remark_5_12_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |
| Remark 5.13 | `remark_5_13`, `remark_5_13_real` | [`AtiyahTall.lean`](KushkuleyBalanov/Chapter5/AtiyahTall.lean) |

## Differences from the book

**Theorems 1.2 and 1.3, local connectedness (encoding).** A space is locally connected through
dimension `n` if every neighbourhood `V` of a point contains a neighbourhood `W` such that every
map of a sphere of dimension at most `n` to `W` is nullhomotopic in `V`. In Theorem 1.3 the
bounds are attached to the isotropy groups of the points outside the closed set.

**Theorem 1.1, fundamental domains (reading).** The Chapter 1 guide specifies the dimension
inequalities used for condition (d) on p. 20.
This reading is confirmed by the maintainer.

**Chapter 1, Corollary 1.6 (reading).** The fixed sets of the target are also assumed to be
locally connected in the same range, which Theorem 1.3 requires. With this condition the bound
`dim X^{G_x} − dim W(G_x)` holds for all compact Lie groups as printed, and connectivity in degrees
below this number suffices (`corollary_1_6_weyl`).

**Chapter 1, Lemma 1.6 (more general).** The invariant set `F` is closed; the book assumes that it is
compact. Countably many orbit types are allowed in `lemma_1_6_countable`.

**Chapter 1, Lemma 1.18 (encoding).** Lemma 1.18 gives a compact free manifold with boundary.
This encoding is confirmed by the maintainer.

**Chapter 1, Lemma 1.18, triangulation (reading).** The manifold is closed in `lemma_1_18`. Compact
manifolds with boundary are treated in `lemma_1_18_boundary`, where the set `K` may meet the
boundary. The invariant triangulation is an equivariant homeomorphism with a finite simplicial
complex, and smoothness on the simplices is not asserted. `lemma_1_18` assumes positive dimension;
`lemma_1_18_triangulation` holds in every dimension and for actions that are not free.

**Chapter 2, Corollary 2.8 (reading).** The fixed sets `Sᴴ` are assumed nonempty for the stabilizers
`H` of `M`. The dimension condition gives this if `dim Mᴴ > 0`.

**Chapter 2, Corollary 2.9 (correction).** For an infinite compact Lie group the degrees are equal if
some torus lies in no stabilizer outside the prescribed set, in particular if these stabilizers have
smaller rank than the group; finitely many orbit types outside the set are assumed. A condition of
this kind is needed: `O(3)` acts transitively on `S²`, and the identity and the antipodal map are
equivariant of degrees 1 and −1. The Chapter 2 guide describes the statement for abstract groups.

**Chapter 2, Lemma 2.3 (restricted).** Lemma 2.3 is formalized for infinite compact Lie
groups only. The printed hypothesis is a compact group that is not totally disconnected. The
compact Lie case is the one named in the book's parenthetical and the one used for
Corollary 2.4.
This version is confirmed by the maintainer.

**Chapter 2, Example 2.2 (variant).** The example is formalized as a variant. The group acts
by translation on the one-point compactification of the line, with one fixed point, and the
two equivariant maps have degrees 1 and 0. The printed example uses an action on two arcs
with two fixed points and maps of degrees 1 and −1. Both give maps that agree on the
nonprincipal set and have different degrees.
This version is confirmed by the maintainer.

**Theorem 3.1 and Corollaries 3.1 and 3.2 (correction).** Two points differ from the printed
statement. The inequality `dim Mᴷ ≤ dim Sᴷ` is assumed for the stabilizers `K`, as in observation 3) on
p. 45; the orbit types with `dim Mᴷ > dim Sᴷ` do not belong to `O_*(M, S)` and can contribute to the
degrees. In the row of `H` the factor `|N(H, K)|` is replaced by the number of points of `G/K` fixed by
`H`, each with the coefficient of the corresponding conjugate of `H`. The two agree if these points
form one orbit of `N(H)`: for normal `H`, in particular for abelian `G` and for `H = e`, and for `H = K`.
For the alternating group of degree four, its four-group `K` and `H` of order two, the numbers are 3
and 1.
This version is confirmed by the maintainer.

**Theorem 3.1 and Corollary 3.2(a), example.** The condition on the dimensions is needed: the
involution `[z₀ : z₁ : z₂] ↦ [z₀ : −z₁ : −z₂]` of the complex projective plane has an equivariant
map of degree `±1` to `S⁴` in `ℝ ⊕ ℂ²`, where `−1` acts by `(a, w) ↦ (a, −w)`, and a constant
equivariant map of degree 0. Only the type of the trivial group belongs to `O_*(M, S)`, so the
formula would give an even difference (`InvolutionExample.example_3_1`).

**Theorem 3.1, setting (encoding).** The action on `M` is locally linear, which is proved for smooth
actions. The rows are those with `Mᴴ` and `Sᴴ` connected oriented manifolds of the same positive
dimension. The coefficient `α(K, H)` is defined as a local degree with the orientations of the row; it
is the degree of the map of the normal spheres up to a sign, and `α(K, K) = ±1`. The action need not be
effective, and the concordance of p. 45 is needed only for the form with `|N(H, K)|`.

**Corollaries 3.7–3.10 (reading).** They are stated for finite groups and for compact Lie groups;
Corollary 3.10 for infinite groups concerns abelian groups. The formulas have the form of Theorem
3.1 described above, with the same condition on the dimensions; for infinite groups in Corollary
3.10 it concerns the isotropy groups that contain `T`. The remark on p. 54 on relative forms is
carried out for Corollaries 3.6–3.10, for maps that are equivariantly homotopic over a closed
invariant set `A`; the conditions on the dimensions, the isotropy groups and the orbit types then
concern the points outside `A`. For Corollary 3.7(c) the relative form is the difference of the
equations for the two maps.

**Corollary 3.6 (reading).** It is stated for finite groups with the formula of Theorem 3.1 and for
compact Lie groups with the formula of Theorem 3.2, with the conditions on the dimensions described
for these theorems. In part (e) the number `α` is 1 if source and target have the same orientations;
in the case (a) this is the factor in front of the sum, and `deg Φ = deg(Φ | Mᵀ)`.

**Corollary 3.7(b) and (d) (correction).** The fixed set of `M` is empty or `dim Mᴳ < dim Nᴳ`. For
`dim Mᴳ > dim Nᴳ` the degree need not be divisible by `|G|`: the group `ℤ/p` acts by scalars on the
vectors `v` of the closed manifold of all `(l, t, v)` with `l ∈ ℂP¹`, `v ∈ l`, `t ∈ ℝ^{d+1}` and
`|t|² + |v|² = 1`, and `(l, t, v) ↦ (t, v)` has degree `±1`. This family is not formalized; for `p =
2` the map in `InvolutionExample.example_3_1` is an example. The same map is an example for (d),
with the circle in place of `ℤ/p`; a similar example for (d) is `example_3_7_d`.

**Corollary 3.8 (reading).** A dense chain `(H) < (K)` is one without an orbit type in `O_*(M, N)`
strictly between them; the group `H` need not be normal in `K` (`corollary_3_8_equalDimension`,
`corollary_3_8_compact_equalDimension`). For arbitrary orientations `α(K, K) = ±1` is a factor in
Corollaries 3.8–3.10; the book sets it to 1. For an infinite compact Lie group the group `W(K, H)`
is finite and the points of `Mᴴ` are assumed to have only finitely many isotropy groups. The second
condition holds if the Weyl group of `H` is finite, and also if the group is abelian.

**Corollaries 3.9 and 3.10 (correction).** Each isotropy group in the largest group of the chain is
assumed to be comparable with the smaller groups of the chain, or to satisfy a condition on
dimensions (`ComparableIsotropy`). Some condition is needed: for `G = ℤ/2 × ℤ/4` there are
representation spheres with `α(G, e) ≡ 0` and `α(G, K) α(K, e) ≡ 2` modulo 4 for all choices
(`ChainExample.example_3_9`). In Corollary 3.9 the group `K` is normal in `L`, and the group need
not be abelian. For Corollary 3.10 and Corollary 5.4(a), (b) a condition is needed as well:
`IncomparableExample.example_3_10` and `IncomparableExample.example_5_4` give actions of the same
group on `S⁷` with the chain `G > K > e` and one further isotropy group `J`, where
`dim Mᴶ < dim Sᴶ`.

**Theorem 3.1 (different proof).** The proof changes a map near one orbit at a time and uses an
induction over the orders of the stabilizers. It does not use Lemma 3.8.

**Theorems 3.2 and 3.2′, Corollaries 3.3–3.5, dimensions (correction).** As in Theorem 3.1 the
inequality `dim Mᴷ ≤ dim Sᴷ` is assumed, here for the stabilizers `K` that contain the subgroup of
the row (`T` or `H`), and for all stabilizers in Corollary 3.3. Parts (a) of Theorems 3.2 and 3.2′
need only the assumption on `Mᵀ`. It is needed there: see `example_3_2_a`, where the circle acts on
`S² × S³` and on `S⁵`, the fixed sets have dimension 3 and 1, and there are equivariant maps of
degree 0 and ±2.

**Theorem 3.2, the orbit type of the torus (reading).** A maximal torus `T` need not be a stabilizer.
As in the note after the theorem (p. 50), the condition `(T) ∈ O_**(M, S)` is expressed by the fixed
sets of `T`: `dim Mᵀ = dim Sᵀ`, with a normal map for `T`. The condition `(T) ∉ O_**(M, S)` is
`dim Mᵀ < dim Sᵀ` or `Mᵀ = ∅`. The integer `a` in part (b) exists and does not depend on the maps; its
uniqueness is not stated.

**Theorem 3.2(c) and Corollary 3.4 (reading).** The sum is over the stabilizers `K ≥ H` up to
conjugation by elements of `N(H)`, with the printed factor `|N(H, K)|`. It is a sum over orbit types
if the points of `G/K` fixed by `H` form one orbit of `N(H)` (`corollary_3_4_types`), in particular
for `H = T`. In `theorem_3_2` and `theorem_3_2_maximalRank` the integers `b(K)` are the same for all
`H` of maximal rank. In Corollary 3.4 the Weyl group of `H` is finite, as in Remark 3.1.

**Theorems 3.2 and 3.2′, setting (encoding).** The action on `M` is locally smooth, and the fixed sets
in the rows are connected oriented manifolds of positive dimension on which `N(H)` acts concordantly
(p. 45). The normal maps are hypotheses in part (b); `exists_normalMap_of_fixedRow` gives their
existence.

**Chapter 3, Corollary 3.11 (correction).** The components of the fixed set of `M` have at most the
dimension of the fixed set of `N`; then all coefficients `a_i` are one.
`corollary_3_11_dimension_condition` shows that a condition of this kind is needed: for
`M = S^k × ℝP^{r+1}` and `N = S^{k+r+1}` with suitable involutions, no coefficients that depend only
on the actions give the formula for all equivariant maps. The dimension of a component is its
covering dimension.

**Chapter 3, Lemma 3.2 (reading).** `lemma_3_2_submanifold` concerns a closed smooth oriented
submanifold `N` of a manifold `M` without boundary, a compact subset `X` of `N` and any open subset
`W` of `M` that contains `N ∖ X`; the condition `W ⊆ M ∖ X` is not needed. `M` is Hausdorff and
second countable, and the dimension and the codimension of `N` are positive.
The versions for tubes with a fibrewise contraction, product tubes and zero sections of oriented
vector bundles are confirmed by the maintainer.

**Chapter 3, Lemma 3.2, orientation order (reading).** The orientation of the ambient
manifold puts the normal coordinates first. The printed lemma cites Dold and fixes no order.
The other order changes the sign by `(−1)^{nk}`.
This convention is confirmed by the maintainer.

**Chapter 3, Lemma 3.5 (reading).** The conditions of the lemma are the fields of `IsAdaptedFamily`;
compactness of the manifolds is not needed. If the set `E` in condition (b) is nonempty, as printed,
then conditions (c) and (d) give `deg₀ f = 0` (`localDegree_eq_zero_of_excess_nonempty`). Hence
`lemma_3_5_b_general` states part (b) without this assumption; `lemma_3_5_b` is the printed form.
The disc is the image of the closed unit ball under a smooth embedding of the open ball of radius 2,
and orthogonality refers to any given inner products on the tangent spaces of `M`.

**Chapter 3, Lemma 3.5, trivial tubes (in part).** `lemma_3_5_b_tube` treats a trivial tube without
further strata. `lemma_3_5_a_tube` is a separate normal-rank vanishing lemma: the local degree
vanishes when the zero section of the tube has smaller dimension than the subspace `D`. It is not a
case of Lemma 3.5(a), which treats the opposite inequality under condition (c).
This version is confirmed by the maintainer.

**Lemma 3.6, Lemma A and Remark 3.3 (reading).** `M` is compact, connected and without boundary. The
function is the product of the squared displacements in an equivariant embedding in an orthogonal
representation; a lower bound for the gradient of its logarithm takes the place of items (iii) and
(iv) of Lemma 3.7. Remark 3.3 is stated for the subset `Mᴴ` of `M`, whose components can have
different dimensions; there `M` need not be connected and the action need not be effective.

**Remark 3.2 (in part).** Existence, uniqueness, continuity and equivariance of the projection `π`
are proved for every foliation as in Lemma A. Its smoothness over the sets `Mᴷ` is not included: for
the reflections `x ↦ −x` and `y ↦ −y` of the plane the projection along the gradient lines is
`(√(x² − y²), 0)` for `x > y > 0`, which has no derivative at `x = y`. That `π` does not increase
the dimension is proved for representation spheres.

**Remark 3.4, compact Lie groups (correction, different proof).** Lemma 3.6, Lemma A and the
continuity of the projection in Remark 3.2 are proved for smooth actions of compact Lie groups on
closed manifolds with connected orbit space; the action need not be effective. The remark replaces
the function `r_{d,H}` by its integral over `G/H`. For a subgroup `H` that is not normal the
integral can be positive on `M′`, since it vanishes only at points whose whole orbit lies in `Mᴴ`.
An example is the action of `SO(3)` on the unit sphere of the symmetric `3 × 3` matrices with trace
0, which is not formalized. The proof uses `exp(-1/F)` instead, where `F` is a regularized power of
the distance to `M′` in an equivariant embedding.

**Remark 3.3, compact Lie groups (reading, different proof).** The statement has the form of
`remark_3_3` for finite groups: `Mᴴ` is considered as a subset of `M`, its components can have
different dimensions, and the curves that show the absence of critical points lie in `Mᴴ`. The
function is `exp(-1/F)` as for Remark 3.4, where `F` is a regularized power of the distance to the
points of `Mᴴ` with larger isotropy group. `F` is the parameter of the foliation; it is smooth where
it is positive, and `exp(-1/F)` is smooth on `M`. The subgroup `H` need not be an isotropy group.

**Remark 3.4, families of submanifolds (in part).** For two smooth circles in the torus whose common
points accumulate, neither a function as in Lemma 3.6 nor a foliation as in Lemma A exists
(`SubmanifoldFamilies.remark_3_4_example`). A form for finite families of submanifolds needs a
condition on their intersections; the fixed sets of the subgroups have clean intersections. This
form is not included.

**Lemma A and Remarks 3.2 and 3.3 on representation spheres (in part).** For semifree actions the
radial tube and retraction are constructed. For general finite orthogonal actions equivariant
deformations that do not increase Hausdorff dimension replace the smooth frontier and the foliation
by smooth curves.
This version is confirmed by the maintainer.

**Lemma B (different proof).** The proof uses supported smooth perturbations and
Sard's theorem and does not require an equivariant triangulation.
This version is confirmed by the maintainer.

**Lemma 3.8 (correction).** As in Theorem 3.1 the inequality `dim Mᴷ ≤ dim Sᴷ` is assumed for the
stabilizers `K`; the printed statement has no condition on the dimensions. With it the components in
condition (ii) are points, condition (c) of Lemma 3.5 concerns no orbit type, and every zero has the
form of condition (iii). The normal maps at the zeros have the degrees `α(K, H)` up to one sign for
each zero. Condition (vi) is stated for a stage of the filtration by orbit types, with the splitting
for all normal directions in the stage. The statement is relative to a closed invariant set `A` with
a given homotopy, and the inequality is then assumed outside `A`. The proof is different: it does
not use Lemmas A and B.

**Lemma 3.8, separate cases (in part).** The printed lemma concerns a finite group acting smoothly
on a manifold and gives one map with conditions (i)–(vi) on p. 63. The Lean results treat spheres of
orthogonal representations whose points have stabilizer 1, H or G, under the dimension bounds `dim
Eᴷ ≤ dim Vᴷ` for these subgroups. The maps have finitely many zeros, none at a stabilizer with
strict inequality (condition (v)). For normal H and positive fixed dimensions they have the product
form of condition (iii) near the zeros, with a normal map that is the same at all of them.
Conditions (i), (ii), (iv) and (vi) are not stated. For general orbit types the induction assumes
relative extensions on the fixed cylinders that satisfy the required local conditions.
This version is confirmed by the maintainer.

**Chapter 5, Theorem 5.2 and Corollary 5.1 (restricted).** The group is nontrivial. For the trivial
group the genus of a nonempty space is 1, and the bound can be larger. The bound is stated for the
least integer that is at least `(n − k)/(1 + m)`. The case of an empty set `A`, with `k = −1`, is a
separate theorem. The condition `k < n` is not needed.

**Chapter 5, Theorem 5.2 (different proof).** The proof uses general position and the theorem of
Dold for a subgroup of prime order. Lemma 5.2 is proved separately.

**Chapter 4, Lemma 4.1 (restricted).** The reduction of almost equivariant maps to equivariant maps
is proved for every compact group. The degrees are compared under the hypotheses of Corollary 2.4
(free complement) and of Theorem 2.1 (finite groups, several orbit types).

**Chapter 4, M-manifolds (encoding).** The definition asks for no orientation, and the empty set
counts as connected. The example of a sphere is proved in inner product spaces of dimension at least
two.

**Chapter 4, Theorem 4.1 and Corollaries 4.1 and 4.2 (more general).** The space is an inner product
space that need not be complete, and the corollaries need no hypothesis on the boundary. In
Corollary 4.2 the group is isomorphic to an infinite compact Lie group, as in Lemma 2.3.

**Chapter 4, Theorem 4.2 (reading).** The space is an inner product space that need not be complete,
and no hypothesis on the boundary is needed. In (d) the number `|N(H, K)|` can depend on the
representative `K ≥ H` of the orbit type. For compact Lie groups all isotropy groups `K ≥ H` of
points of the boundary are used, and for finite groups there is also a form with the number of
points of `G/K` fixed by `H`. The greatest common divisor of an empty family is zero, and the
congruence is then an equality.

**Chapter 4, Remark 4.1 (reading).** The book omits the reformulations of the results of Chapter 3.
The remark is proved on inner product spaces, for bounded maps `f₁`, for finite groups and for
compact Lie groups. The spaces `V` and `W` of the same dimension are identified by a linear
isomorphism, which determines the sign of the winding number. For finite groups it contains the
formula of Theorem 3.1, the congruence modulo the greatest common divisor of the orbit sizes, and
the congruence for `p`-groups. For compact Lie groups it contains Theorem 3.2 and Corollaries 3.3
and 3.5, relative to a closed invariant set. In part (c) the integers depend on the subgroup `H`.

**Chapter 4, Remark 4.1, dimensions (correction).** As in Chapter 3 the inequality `dim Vᴷ ≤ dim Wᴷ`
is assumed for the isotropy groups `K` outside the prescribed set, for compact Lie groups only for
those that contain the subgroup of the row. In part (b) and in Corollaries 3.3 and 3.5 it is also
assumed for the isotropy groups of the action of the maximal torus on `V`. Theorem 3.2(a) needs no
such condition here: if `dim Vᵀ ≠ dim Wᵀ`, the winding number is zero.

**Chapter 5, Remark 5.3 (reading).** The sphere has dimension `n ≥ 1`; for `n = 0` all orbits are
principal. The manifold which is mapped onto the union `A` of the nonprincipal orbits is a disjoint
union of finitely many spheres `Sᵏ`, for any `k ≥ dim A`.

**Chapter 5, Remark 5.9 (reading).** The book gives no statement. Here `S` is the unit sphere of an
orthogonal representation, and the number `α(G)` in Theorem 5.6 is replaced by the greatest common
divisor of the numbers that determine the degrees in Theorems 3.1 and 3.2. Only the orbit types in
`O_*(M, S)` occur in it, and it is enough that it does not divide the degree of the map `M → S`.

**Chapter 5, Remark 5.11 (restricted).** The target is the unit sphere of an orthogonal representation,
and `dim Mᴴ ≤ dim S(V)ᴴ` is assumed for all subgroups `H`.

**Chapter 5, Lemma 5.2 (correction).** The chain is constructed for every integer
`p < (n − k)/(1 + m)`, the condition used in its construction. For the printed value of `p`, the
least integer that is at least `(n − k)/(1 + m)`, a chain need not exist: for the antipodal action
on `S⁰` and `A = ∅` this value is 1, and there is no chain with `p = 1`.

**Chapter 5, Proposition 5.1 (reading).** The cone with vertex `x₀` over `B` is defined if `−x₀` is
not in `B`. This condition is used, and `x₀` may lie in `B`.

**Chapter 5, formula (5.21) (correction).** The number `d(n, l)` is defined as on p. 98, as the
largest dimension of a fixed space `H(n, l)^g` with `g ≠ 1`. For even `l` it is `dim P(2m, l)`, as
printed. For odd `l` it is `∑ (2i + 1) dim H(2m − 1, l − 2i)`, the sum over `0 ≤ i ≤ l/2`; formula (5.21) has the
summands `dim H(2m − 2, l − 2i)`. For example, `d(5, 3) = 16`, and the sum in (5.21) is 4. With the
formula stated here `⌈γ(n, 3)⌉ = 1`, the value given on p. 101.

**Chapter 5, Theorem 5.3 (reading).** The set `A` consists of the points with nontrivial isotropy
group. This is the union of the non-principal orbits if the principal isotropy groups are trivial;
for `l = 1, 2` it is the whole sphere, as stated on p. 101. The unit sphere is taken in any
orthogonal representation isomorphic to `H(n, l)`. The properties 1) and 2) on p. 101 are proved for
the rounded number `⌈γ(n, l)⌉`, which the theorem uses; `γ(n, l)` need not be an integer.
Property 3) is proved for `γ(n, l)` and for the rounded number, for fixed `n = 2m + 1` and with the
formula for `d(n, l)` stated above.

**Chapter 5, Corollary 5.2 (variant).** The equivariant homotopy classes of the equivariant extensions
correspond to the elements of the equivariant cohomology group `𝔥ⁿ_G(K, L; πₙ Y)`. They correspond
to the elements of `ω · Hⁿ(K, L)`, as printed, if and only if the homomorphism
`𝔥ⁿ_G(K, L; πₙ Y) → Hⁿ(K, L)` is injective.
`example_antipodal` is a case in which it is not injective.
This version is confirmed by the maintainer.

**Chapter 5, Theorem 5.4(d) (variant).** The condition (5.25) is the injectivity of
`𝔥^{n(H)}_{W(H)}(Xᴴ, X^{>H}; π_{n(H)} Yᴴ) → H^{n(H)}(Xᴴ)`. It implies the printed condition and the
classification of `G`-maps. For each `H` it is equivalent to the classification of the `W(H)`-maps
`Xᴴ → Yᴴ` relative to `X^{>H}`.
This version is confirmed by the maintainer.

**Chapter 5, Theorem 5.4 (reading).** Connectivity is expressed by homotopy groups, and the fixed sets
of `Y` are not empty. Local connectivity is not used, and `dim Xᴴ ≤ n(H)` takes the place of
equality. Part (b) does not use `dim X^{>H} < n(H)`.

**Chapter 5, Corollary 5.4 (reading).** It is stated for finite abelian and for compact abelian Lie
groups, with the conditions on the chain and the isotropy groups of Corollary 3.10 in parts (a) and
(b). The integers `α` in (a) and (b) are the same for all maps. In part (c) for infinite groups the
sets `Mᴶ` are connected for all isotropy groups `J`, the spheres `Sᴶ` have positive dimension if
`W(J)` is finite, and a structure of a `G`-complex on `M` is part of the data. Condition (5.25) is
proved, as noted on p. 110.

**Chapter 5, Theorem 5.5 and Corollary 5.3 (reading).** They are stated for finite groups and for
compact Lie groups. The degree formula has the form of Theorem 3.1 described above, with `|N(H, K)|`
in the cases stated there. For finite groups the sets `O_*` and `O_**` agree, and the condition on
the dimensions is `dim Mᴴ ≤ dim Sᴴ`. For compact Lie groups the condition `(T) ∈ O_**(M ∖ A, S)` is
expressed by the fixed sets of `T`, and the normal maps for the orbit types in the formula are a
hypothesis; `exists_normalMap_off_lie` gives them under a condition on dimensions.

**Chapter 5, Corollary 5.3(a) (correction).** The degree of every equivariant map `M → S` is zero if
`dim Mᵀ < dim Sᵀ` or `Mᵀ` is empty. If only `(T) ∉ O_**(M ∖ A, S)` is assumed, the maps are those
that are equal to the constant map on `A`. For `dim Mᵀ > dim Sᵀ` the degree need not be zero
(`example_5_3_a`): the circle acts by scalars on `ℂ²`, and the source is the unit sphere bundle of
`ℂ ⊕ TS²` over `S²`, which is `S² × S³`. The equivariant map to `S⁵ ⊂ ℂ ⊕ ℂ²` is the blow-down map
composed with the map of `S²` to a conic in `ℂP¹`. It has degree ±2, and the fixed sets have the
dimensions 3 and 1.

**Chapter 5, Theorem 5.5(d) (variant).** Condition (5.25) is the injectivity condition of Theorem
5.4(d). It gives the classification of the extensions, and for each `H` it is equivalent to the
classification of the `W(H)`-maps `Mᴴ → Sᴴ` relative to `M^{>H}`. A structure of a `G`-complex on
`M` is part of the data; smooth actions have one.

**Chapter 5, Theorem 5.5 and Corollary 5.3, setting (reading).** The action on `M` is locally
linear, as for Theorem 3.1, or locally smooth for compact Lie groups. The spheres `Sᴴ` have positive
dimension in (c) and (d), and in (d) the action of `N(H)` is concordant with the orientations. The
condition that `A` is a `G`-ENR is not used. In Corollary 5.3 the set `A` of the points with `dim
M^{G_x} > dim S^{G_x} + dim W(G_x)` is assumed to be closed.

**Chapter 5, Remark 5.5 (reading).** The relative form of Theorem 5.4 is stated for a relative
`G`-complex `(X, A)`, for example a subcomplex `A` of a `G`-complex `X`. The dimension conditions
concern the sets `Xᴴ ∖ A`, and only the stabilizers of the points of `X ∖ A` occur. Condition (5.25)
is the injectivity of `𝔥(Xᴴ, X^{>H} ∪ Aᴴ; π Yᴴ) → H(Xᴴ, Aᴴ)` in the degree `n(H)`, and the extensions
are classified relative to `A` by classes in `H(Xᴴ, Aᴴ)`. For the classification by the classes on
`Xᴴ`, which are the degrees in Theorem 3.2′, the target is `H(Xᴴ)`: maps that agree on `A` and have
the same degrees need not be homotopic relative to `A`.

**Chapter 5, Remarks 5.5 and 5.6 (reading).** Other statements are relative to the set of points
whose isotropy group belongs to a closed family of subgroups. For infinite compact Lie groups the
element `ω` is 0. In Remark 5.6 the fixed sets can have several components, the action on
orientations is stated for the classes of points, and the structure of a `G`-complex on the manifold
is a hypothesis.

**Chapter 5, Proposition 5.4(b) (reading).** The congruence concerns the degree of the map `g` that
is named in the statement.

**Chapter 5, Proposition 5.5 (encoding).** A free action of `G` on the sphere of dimension
`2bq − 1` by homeomorphisms is part of the data; the book takes it from a theorem of Petrie. The
fixed set of `Q` in the join has dimension `2a − 1`, the dimension of the sphere of `A^Q`. The
order of the group is a product of two different primes, which may be even. The divisibility in
(b₂) is proved by comparison with a map through a sphere of smaller dimension.

**Chapter 5, Theorem 5.6 (restricted).** The fixed sets of the sphere are Euclidean neighbourhood
retracts, connected below a bound for the dimension of the corresponding orbit type. The
manifold has positive dimension. The dimension is covering dimension and `n ≤ dim N` is proved separately.

**Chapter 5, Lemma 5.5 (reading).** Condition (c) asks for empty spheres `S(Vᵢᴺ)` for the proper
normal subgroups `N`. The sign representation of the cyclic group of order four has a proper
subgroup that acts trivially. In Lean, `Vᵢ` and `Wᵢ` are representations of a quotient `G/Nᵢ`,
and the condition holds for the nontrivial normal subgroups of this quotient. The summands
are irreducible.

**Chapter 5, Theorem 5.7R (more general).** The theorem holds for all primes `p`; the book
assumes `p > 2`. In the real case the degree is defined up to sign. It is 0 for spheres of
different dimensions, so `dim V = dim W` is not a hypothesis. For spheres of positive dimension
`theorem_5_7_real_oriented` uses the degree of maps of oriented manifolds.

**Chapter 5, Theorem 5.8 and Corollary 5.5 (correction).** Condition (a) includes `dim Mᴷ ≤ dim
S(Vᴷ)` for the isotropy groups `K`, and the equality `dim Mᴴ = dim S(Vᴴ)` is part of conditions (b)
and (c). In the book this equality selects the subgroups `H` to which (b) and (c) apply; the
condition (c) in that form does not imply (a) (`PrimeExample.example_5_8`). This version is
confirmed by the maintainer.

**Chapter 5, Theorem 5.8 and Corollary 5.5 (reading).** The dimension of `M` is positive, the action
is locally linear, and the sets `Mᴴ` are connected or empty. The orientations of the fixed sets of
positive dimension are given as data in Theorem 5.8; they are used only for the implication from (a)
to (b). For odd `p` they exist, and `theorem_5_8_odd` does not have them as data. A minimal orbit
type is the type of a maximal isotropy group. The condition on the normal representations is stated
for all points of `Mᴴ`. The proofs include `p = 2`.

**Chapter 5, Section 5.5 (different proof).** Lemma 5.3 is derived from localization in
equivariant cohomology and a result on homotopy representations. Theorems 5.7R and 5.7C follow
from the kernel of the dimension function on the representation ring, without monomial
representations.

## Beyond the numbered results

For separable metrizable spaces the library proves that covering dimension, small
inductive dimension and large inductive dimension agree, including for infinite dimension.
See [InductiveEquality](../../lib/TopComb/Dimension/InductiveEquality.lean). Covering dimension and
large inductive dimension agree for all metrizable spaces
([MetrizableFrontier](../../lib/TopComb/Dimension/MetrizableFrontier.lean)).

The library constructs smooth equivariant embeddings and nearest-point projections for finite
groups. It also gives an example distinguishing the compact Lie hypothesis of Lemma 2.3 from
the weaker condition of being compact and not totally disconnected.

## Not formalized

The guides to [Chapter 1](KushkuleyBalanov/Chapter1/README.md), [Chapter
2](KushkuleyBalanov/Chapter2/README.md), [Chapter 3](KushkuleyBalanov/Chapter3/README.md) and
[Chapter 4](KushkuleyBalanov/Chapter4/README.md) list the omitted results and the mathematical
ingredients they require. Proposition 3.1(b) is not included. Of Chapter 5 the package includes
Theorem 5.2, Corollary 5.1, Proposition 5.1, Lemma 5.2 and Theorem 5.3 of Section 5.2, with Remark
5.3, Sections 5.3 and 5.4, and Section 5.5 without Theorem P. Section 5.1 with Lemma 5.1 and Theorem
5.1 on elliptic equations is not included. Remark 5.10 refers to other work and has no statement of
its own. In Chapter 4 the results on equivariant fields are stated on inner
product spaces, not on Banach spaces.

Lemma 3.8 (pp. 62–70) is formalized under the condition on the dimensions described above; Theorem
3.1 does not depend on it here. The treatment on pp. 64–66 of the orbit types with `dim Mᴷ > dim Sᴷ`
is not included. The package also contains earlier cases on spheres of orthogonal representations
and ingredients of the printed proof: the cylinder extension with free complement, relative
extensions that keep prescribed germs at zeros, the gluing over the translates of a fixed set, and
an induction over orbit types (`HasFiniteTraceSteps`, `HasFixedCylinderSteps`).

## Building and checking

From this directory, run

```bash
scripts/verify.sh
```

This builds `KushkuleyBalanov` with warnings as errors, checks the statements and transitive
axioms in the chapter and library audits, and replays the proof modules with `leanchecker`.
The results use only `propext`, `Classical.choice` and `Quot.sound`.
See [verification.log](verification.log).

## License and authorship

Apache 2.0 (see `LICENSE`). The Lean code was written by AI coding agents under the direction of
Florian Frick.
