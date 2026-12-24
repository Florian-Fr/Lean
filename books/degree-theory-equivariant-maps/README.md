# Geometric Methods in Degree Theory for Equivariant Maps

> A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
> Lecture Notes in Mathematics 1632, Springer, Berlin and Heidelberg, 1996.
> ISBN 3-540-61529-6.

This Lean package covers parts of Chapters 1–3. It treats fundamental domains,
extension over finitely many orbit types and comparison of degrees for actions by
homeomorphisms.

* **[Theorem 1.1](KushkuleyBalanov/Chapter1/FundamentalDomain.lean).** Suppose a compact
  Lie group acts freely on a separable metrizable space with orbit space of dimension
  `n`. The orbit projection has a section over a dense open set. The section image
  and its closure have dimension `n`. The points added by taking the closure and
  the omitted part of the orbit space each have dimension less than `n`. For a
  [finite group](KushkuleyBalanov/Chapter1/DomainDimension.lean) the section image is
  open and the union of all translates of its frontier has dimension less than `n`.
* **[Theorem 1.3](KushkuleyBalanov/Chapter1/Kuratowski.lean).** Consider a compact Lie group
  acting on a metrizable space. An equivariant map on a closed invariant subset extends if
  there are finitely many orbit types outside it and, for each such type `H`, the corresponding
  quotient stratum has dimension at most `n` and the target fixed set is a compact Euclidean
  neighbourhood retract connected through dimension `n − 1`. The bound can vary with `H`.
  The neighbourhood version uses finite-dimensional quotient strata and arbitrary Euclidean
  neighbourhood retracts as fixed sets.
* **[Theorems 2.1 and 2.1′](KushkuleyBalanov/Chapter2/Mixed.lean).** Let a finite group
  act by homeomorphisms on a closed connected oriented topological manifold `M` of positive
  dimension and on a sphere `S` of the same dimension. Suppose two equivariant maps
  `M → S` are equivariantly homotopic on a closed invariant subset `N`. For each stabilizer
  `H` outside `N`, assume `Sᴴ` is a Euclidean neighbourhood retract connected through
  dimension `dim Mᴴ − 1`, including nonemptiness. The degree difference is an integral
  linear combination of the sizes of the orbits outside `N`. In particular the degrees
  agree modulo the gcd of those sizes.
* **[Corollary 2.4](KushkuleyBalanov/Chapter2/Topological.lean).** Let the group act by
  homeomorphisms on a closed connected oriented topological manifold of positive dimension
  and on an oriented sphere of the same dimension. Suppose two continuous equivariant maps
  to the sphere are equivariantly homotopic on an invariant set containing all points with
  nontrivial stabilizer. Then their degrees are congruent modulo the order of a finite group
  and equal for an infinite compact Lie group.
* **[A case of Theorem 3.1](KushkuleyBalanov/Chapter3/Chain.lean).** Let a finite group act on
  an iterated join of three positive-dimensional spheres. The first sphere is fixed,
  the second carries a free action of a nontrivial quotient with nontrivial kernel,
  and the third carries a free action of the whole group. For maps into a join with
  the corresponding normal actions free, two normal degrees determine the comparison
  formulas on all three fixed spheres. The same integers occur in the different rows.
  This is the case of orthogonal joins with free normal factors.
* **[Lemma 3.2 for vector bundles](KushkuleyBalanov/Chapter3/ThomBundle.lean).** For an oriented
  real vector bundle with compatible normal-first orientations, capping the
  fundamental class along the zero section over a compact set with the integral
  Thom class gives the image of the base fundamental class under the section.
  The same identity holds in tubes with a fibrewise contraction and in product
  tubes. The relative open set is the part of the tube over the complement of the
  compact set, or an open set containing the product tube over this complement.
* **[Lemma B](KushkuleyBalanov/Chapter3/GeneralPosition.lean).** For a free smooth
  finite group action on a compact manifold without boundary of dimension `d − k`,
  there is a smooth equivariant map into the open unit ball in a representation
  of dimension `d + 1` in general position with respect to any given finite family
  of subspaces. The inverse image of all translates of a subspace `L` has covering
  dimension at most `dim L − k − 1`. It is finite for `dim L = k + 1` and empty
  for `dim L ≤ k`. Two relative versions allow prescribed values.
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
| Theorem 1.2 | `theorem_1_2_local`, `theorem_1_2` | [`Borsuk.lean`](KushkuleyBalanov/Chapter1/Borsuk.lean) |
| Theorem 1.3 | `theorem_1_3`, `theorem_1_3_local` | [`Kuratowski.lean`](KushkuleyBalanov/Chapter1/Kuratowski.lean) |
| Proposition 1.1 | `proposition_1_1`, `proposition_1_1_homotopy` | [`Filtration.lean`](KushkuleyBalanov/Chapter1/Filtration.lean) |
| Lemma 1.1 | `lemma_1_1_of_slices`, `lemma_1_1_finite_orbits`, `lemma_1_1` | [`Actions.lean`](KushkuleyBalanov/Chapter1/Actions.lean), [`Gleason.lean`](KushkuleyBalanov/Chapter1/Gleason.lean) |
| Lemma 1.2 | `lemma_1_2` | [`Actions.lean`](KushkuleyBalanov/Chapter1/Actions.lean) |
| Lemma 1.3 | `lemma_1_3_zero`, `lemma_1_3_separable`, `lemma_1_3_compact`, `lemma_1_3` | [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.4 | `lemma_1_4` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.5 | `lemma_1_5_finite`, `lemma_1_5_eq_prod`, `lemma_1_5_eq_prod_euclidean`, `lemma_1_5_le`, `lemma_1_5_of_locallyEuclidean`, `lemma_1_5_of_locallyClosed_cover`, `lemma_1_5_of_isEmbedding`, `lemma_1_5_of_dim_one`, `lemma_1_5_of_cohomology`, `lemma_1_5_of_dim_le_one`, `lemma_1_5_of_infiniteDim`, `lemma_1_5_zero_iff`, `lemma_1_5_of_dim_le_group` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean), [`FreeOrbitDimension.lean`](KushkuleyBalanov/Chapter1/FreeOrbitDimension.lean), [`Morita.lean`](KushkuleyBalanov/Chapter1/Morita.lean) |
| Lemma 1.6 | `lemma_1_6_of_orbit_dimension`, `lemma_1_6_locallySmooth`, `lemma_1_6_manifold`, `lemma_1_6_strata`, `lemma_1_6_of_locallyEuclidean_strata`, `lemma_1_6_locallySmooth_of_dim`, `lemma_1_6_of_prod_euclidean`, `lemma_1_6_of_strata_dim_le_one`, `lemma_1_6_of_strata_cohomology`, `lemma_1_6_zero`, `lemma_1_6_finite_zero`, `lemma_1_6_finite_separable`, `lemma_1_6_finite_compact`, `lemma_1_6_finite` | [`InvariantManifold.lean`](KushkuleyBalanov/Chapter1/InvariantManifold.lean), [`InvariantStrata.lean`](KushkuleyBalanov/Chapter1/InvariantStrata.lean), [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.7 | `lemma_1_7` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.8 | `lemma_1_8` | [`Dimension.lean`](KushkuleyBalanov/Chapter1/Dimension.lean) |
| Lemma 1.9 | `lemma_1_9` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.10 | `lemma_1_10_local`, `lemma_1_10`, `lemma_1_10_sum` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.11 | `lemma_1_11` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.12 | `lemma_1_12` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.13 | `lemma_1_13_fundamentalClass`, `lemma_1_13`, `lemma_1_13_cylinder` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Lemma 1.14 | `lemma_1_14_zero`, `lemma_1_14_closure_separable`, `lemma_1_14_closure_compact`, `lemma_1_14_closure` | [`MetricFrontier.lean`](KushkuleyBalanov/Chapter1/MetricFrontier.lean), [`SmallFrontier.lean`](KushkuleyBalanov/Chapter1/SmallFrontier.lean) |
| Lemma 1.15 | `lemma_1_15_normalizer`, `lemma_1_15` | [`Section3.lean`](KushkuleyBalanov/Chapter1/Section3.lean) |
| Lemma 1.16 | `lemma_1_16` | [`Section3.lean`](KushkuleyBalanov/Chapter1/Section3.lean) |
| Lemma 1.17 | `lemma_1_17`, `lemma_1_17_of_dim` | [`Free.lean`](KushkuleyBalanov/Chapter1/Free.lean) |
| Lemma 1.18 | `lemma_1_18_regular_cut` | [`RegularCut.lean`](KushkuleyBalanov/Chapter1/RegularCut.lean) |
| Corollary 1.1 | `corollary_1_1_closed_times`, `corollary_1_1`, `corollary_1_1_local` | [`HomotopyExtension.lean`](KushkuleyBalanov/Chapter1/HomotopyExtension.lean) |
| Corollary 1.2 | `corollary_1_2_of_isGENR`, `corollary_1_2` | [`Homotopy.lean`](KushkuleyBalanov/Chapter1/Homotopy.lean), [`HomotopyExtension.lean`](KushkuleyBalanov/Chapter1/HomotopyExtension.lean) |
| Corollary 1.3 | `corollary_1_3_closed`, `corollary_1_3` | [`Jaworowski.lean`](KushkuleyBalanov/Chapter1/Jaworowski.lean) |
| Corollary 1.4 | `corollary_1_4_smooth`, `corollary_1_4_lie`, `corollary_1_4_compl`, `corollary_1_4`, `corollary_1_4_free`, `corollary_1_4_radius`, `corollary_1_4_prescribed_zeros` | [`Ball.lean`](KushkuleyBalanov/Chapter1/Ball.lean), [`Sphere.lean`](KushkuleyBalanov/Chapter1/Sphere.lean) |
| Corollary 1.5 | `corollary_1_5` | [`Ball.lean`](KushkuleyBalanov/Chapter1/Ball.lean) |
| Corollary 1.6 | `corollary_1_6_of_fixed_dimension`, `corollary_1_6_finite` | [`Extendability.lean`](KushkuleyBalanov/Chapter1/Extendability.lean) |
| Remark 1.1 | `remark_1_1_a`, `remark_1_1_b` | [`Degree.lean`](KushkuleyBalanov/Chapter1/Degree.lean) |
| Remark 1.2 | `remark_1_2`, `remark_1_2_equivariant` | [`Join.lean`](KushkuleyBalanov/Chapter1/Join.lean) |

### Chapter 2

Degree theory for equivariant maps of manifolds. Theorems 2.1 and 2.1′ for multiple orbit types, Lemmas 2.1, 2.2 and 2.4, Lemma 2.3 for infinite compact Lie groups, cases of Corollaries 2.1–2.9, Examples 2.1 and 2.3, a variant of Example 2.2.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 2.1′ | `theorem_2_1_prime_mixed`, `theorem_2_1_prime_of_partition_homeomorph`, `theorem_2_1_prime_of_partition`, `theorem_2_1_prime_orthogonal`, `theorem_2_1_prime`, `theorem_2_1_prime_topological` | [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`OrbitPieces.lean`](KushkuleyBalanov/Chapter2/OrbitPieces.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Theorem 2.1 | `theorem_2_1_mixed`, `theorem_2_1_mixed_dvd`, `theorem_2_1_mixed_of_dvd_index`, `theorem_2_1_of_partition`, `theorem_2_1_orthogonal`, `theorem_2_1_mod_actionKernel`, `theorem_2_1`, `theorem_2_1_topological` | [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`OrbitPieces.lean`](KushkuleyBalanov/Chapter2/OrbitPieces.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Lemma 2.1 | `lemma_2_1` | [`Section1.lean`](KushkuleyBalanov/Chapter2/Section1.lean) |
| Lemma 2.2 | `lemma_2_2`, `lemma_2_2_mixed`, `lemma_2_2_topological` | [`Extension.lean`](KushkuleyBalanov/Chapter2/Extension.lean), [`Mixed.lean`](KushkuleyBalanov/Chapter2/Mixed.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Lemma 2.3 | `lemma_2_3` | [`Subgroups.lean`](KushkuleyBalanov/Chapter2/Subgroups.lean) |
| Lemma 2.4 | `lemma_2_4` | [`Subgroups.lean`](KushkuleyBalanov/Chapter2/Subgroups.lean) |
| Corollary 2.1 | `corollary_2_1_mixed`, `corollary_2_1_orthogonal`, `corollary_2_1`, `corollary_2_1_free` | [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.2 | `corollary_2_2`, `corollary_2_2_orthogonal` | [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean) |
| Corollary 2.3 | `corollary_2_3` | [`TorusComparison.lean`](KushkuleyBalanov/Chapter2/TorusComparison.lean) |
| Corollary 2.4 | `corollary_2_4_finite`, `corollary_2_4_infinite`, `corollary_2_4`, `corollary_2_4_free`, `corollary_2_4_of_eq`, `corollary_2_4_topological` | [`Section2.lean`](KushkuleyBalanov/Chapter2/Section2.lean), [`Topological.lean`](KushkuleyBalanov/Chapter2/Topological.lean) |
| Corollary 2.5 | `corollary_2_5_of_dim`, `corollary_2_5`, `corollary_2_5_topological_kernel`, `corollary_2_5_topological`, `corollary_2_5_finiteSubgroupModulus`, `corollary_2_5_eq_of_unbounded` | [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`PrincipalTopological.lean`](KushkuleyBalanov/Chapter2/PrincipalTopological.lean) |
| Corollary 2.6 | `corollary_2_6_of_dim`, `corollary_2_6`, `corollary_2_6_topological_kernel`, `corollary_2_6_topological`, `corollary_2_6_finiteSubgroupModulus`, `corollary_2_6_eq_zero_of_unbounded` | [`Principal.lean`](KushkuleyBalanov/Chapter2/Principal.lean), [`PrincipalTopological.lean`](KushkuleyBalanov/Chapter2/PrincipalTopological.lean) |
| Corollary 2.7 | `corollary_2_7_dimension`, `corollary_2_7_finite`, `corollary_2_7_infinite`, `corollary_2_7` | [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.8 | `corollary_2_8`, `corollary_2_8_orthogonal`, `corollary_2_8_of_free_subgroup` | [`MixedApplications.lean`](KushkuleyBalanov/Chapter2/MixedApplications.lean), [`Orthogonal.lean`](KushkuleyBalanov/Chapter2/Orthogonal.lean), [`Reverse.lean`](KushkuleyBalanov/Chapter2/Reverse.lean) |
| Corollary 2.9 | `corollary_2_9_of_no_torsion`, `corollary_2_9_of_embedding`, `corollary_2_9_abelian`, `corollary_2_9_abelian_eq`, `corollary_2_9_countable_conjugacy` | [`SubgroupComparison.lean`](KushkuleyBalanov/Chapter2/SubgroupComparison.lean) |
| Example 2.1 | `example_2_1`, `example_2_1_not_congruent` | [`Reflection.lean`](KushkuleyBalanov/Chapter2/Reflection.lean) |
| Example 2.2 | `example_2_2` | [`Translation.lean`](KushkuleyBalanov/Chapter2/Translation.lean) |
| Example 2.3 | `example_2_3`, `example_2_3_not_congruent` | [`Torus.lean`](KushkuleyBalanov/Chapter2/Torus.lean) |

### Chapter 3

Smooth actions and fixed-set degrees. Normalizer indices, comparison on joins, equal-dimension orbit types, torus fixed sets, cap products and local degree, normal discs in product tubes, invariant tubes on spheres, equivariant general position, cylinder extensions with free complement, gluing over orbit types, cases of the Euler characteristic formula.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 3.1 | `theorem_3_1_three_types`, `theorem_3_1_bottom_single`, `theorem_3_1_bottom_of_dvd`, `theorem_3_1_bottom_of_coprime`, `theorem_3_1_bottom_of_coveringDim`, `theorem_3_1_bottom_equal_types`, `theorem_3_1_semifree` | [`Chain.lean`](KushkuleyBalanov/Chapter3/Chain.lean), [`Comparison.lean`](KushkuleyBalanov/Chapter3/Comparison.lean), [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean), [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Proposition 3.1 | `proposition_3_1_a` | [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Lemma 3.1 | `lemma_3_1` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean) |
| Lemma 3.2 | `lemma_3_2_point`, `lemma_3_2_product_of_point`, `lemma_3_2_bundle`, `lemma_3_2_product`, `lemma_3_2_project`, `lemma_3_2`, `lemma_3_2_tube`, `lemma_3_2_closed_tube` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`ProductCap.lean`](KushkuleyBalanov/Chapter3/ProductCap.lean), [`ThomBundle.lean`](KushkuleyBalanov/Chapter3/ThomBundle.lean), [`ThomProduct.lean`](KushkuleyBalanov/Chapter3/ThomProduct.lean), [`ThomTube.lean`](KushkuleyBalanov/Chapter3/ThomTube.lean), [`TubeCap.lean`](KushkuleyBalanov/Chapter3/TubeCap.lean) |
| Lemma 3.3 | `lemma_3_3_point`, `lemma_3_3_product`, `lemma_3_3_linear`, `lemma_3_3_submodule` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`LinearThom.lean`](KushkuleyBalanov/Chapter3/LinearThom.lean) |
| Lemma 3.4 | `lemma_3_4_point`, `lemma_3_4_product`, `lemma_3_4_linear`, `lemma_3_4_submodule` | [`Cap.lean`](KushkuleyBalanov/Chapter3/Cap.lean), [`LinearThom.lean`](KushkuleyBalanov/Chapter3/LinearThom.lean) |
| Lemma 3.5 | `lemma_3_5_a_tube`, `lemma_3_5_b_tube` | [`NormalDisc.lean`](KushkuleyBalanov/Chapter3/NormalDisc.lean) |
| Lemma 3.6 | `lemma_3_6_orthogonal_sphere`, `lemma_3_6_orthogonal_principal` | [`Product.lean`](KushkuleyBalanov/Chapter3/Product.lean) |
| Lemma 3.7 | `lemma_3_7_orthogonal` | [`Product.lean`](KushkuleyBalanov/Chapter3/Product.lean) |
| Lemma 3.8, cases | `lemma_3_8_semifree`, `lemma_3_8_semifree_prescribed`, `lemma_3_8_three_stabilizers`, `lemma_3_8_three_zeros` | [`SemifreeExtension.lean`](KushkuleyBalanov/Chapter3/SemifreeExtension.lean), [`SemifreeCylinder.lean`](KushkuleyBalanov/Chapter3/SemifreeCylinder.lean), [`ChainCylinder.lean`](KushkuleyBalanov/Chapter3/ChainCylinder.lean), [`ChainZeros.lean`](KushkuleyBalanov/Chapter3/ChainZeros.lean) |
| Lemma 3.8, ingredients | `lemma_3_8_cylinder_free_complement`, `lemma_3_8_cylinder_regions`, `lemma_3_8_cylinder_on`, `lemma_3_8_cylinder_relative`, `lemma_3_8_cylinder_regular`, `lemma_3_8_cylinder_ends` | [`CylinderPosition.lean`](KushkuleyBalanov/Chapter3/CylinderPosition.lean) |
| Lemma 3.9 | `lemma_3_9_of_le_normalizer`, `lemma_3_9_of_finiteIndex`, `lemma_3_9_iff_multiplicativity`, `lemma_3_9_fixed_cosets` | [`Euler.lean`](KushkuleyBalanov/Chapter3/Euler.lean), [`Normalizer.lean`](KushkuleyBalanov/Chapter3/Normalizer.lean) |
| Lemma A | `lemma_A_orthogonal` | [`SphereTube.lean`](KushkuleyBalanov/Chapter3/SphereTube.lean) |
| Lemma B | `lemma_B_arrangement`, `lemma_B_cylinder_approx`, `lemma_B_free_complement`, `lemma_B_approx_transverse`, `lemma_B_approx_in_dim_supported`, `lemma_B_approx_in_dim`, `lemma_B_approx`, `lemma_B`, `lemma_B_dimension_single`, `lemma_B_dimension_on`, `lemma_B_dimension`, `lemma_B_dimension_of_transverse`, `lemma_B_finite`, `lemma_B_avoidance`, `lemma_B_relative`, `lemma_B_approx_dimH`, `lemma_B_sphereTube` | [`ArrangementPosition.lean`](KushkuleyBalanov/Chapter3/ArrangementPosition.lean), [`CylinderPosition.lean`](KushkuleyBalanov/Chapter3/CylinderPosition.lean), [`FreeComplement.lean`](KushkuleyBalanov/Chapter3/FreeComplement.lean), [`GeneralPosition.lean`](KushkuleyBalanov/Chapter3/GeneralPosition.lean), [`RegularDimension.lean`](KushkuleyBalanov/Chapter3/RegularDimension.lean), [`RelativePosition.lean`](KushkuleyBalanov/Chapter3/RelativePosition.lean), [`TubeDimension.lean`](KushkuleyBalanov/Chapter3/TubeDimension.lean) |
| Corollary 3.1 | `corollary_3_1_free_block` | [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Corollary 3.2 | `corollary_3_2_a`, `corollary_3_2_a_of_coveringDim`, `corollary_3_2_a_of_notMem_equalDimensionTypes`, `corollary_3_2_b_of_two_rows` | [`Comparison.lean`](KushkuleyBalanov/Chapter3/Comparison.lean), [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean), [`NormalDegree.lean`](KushkuleyBalanov/Chapter3/NormalDegree.lean) |
| Corollary 3.3 | `corollary_3_3_a_of_connectivity`, `corollary_3_3_a_of_dim` | [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Corollary 3.5 | `corollary_3_5_of_no_maximalRank` | [`Torus.lean`](KushkuleyBalanov/Chapter3/Torus.lean) |
| Corollary 3.7 | `corollary_3_7_join`, `corollary_3_7_sign`, `corollary_3_7_coprime` | [`JoinComparison.lean`](KushkuleyBalanov/Chapter3/JoinComparison.lean), [`NormalDegree.lean`](KushkuleyBalanov/Chapter3/NormalDegree.lean), [`Semifree.lean`](KushkuleyBalanov/Chapter3/Semifree.lean) |
| Corollary 3.12 | `corollary_3_12_of_coveringDim` | [`EqualTypes.lean`](KushkuleyBalanov/Chapter3/EqualTypes.lean) |
| Remark 3.1 | `remark_3_1`, `remark_3_1_maximalRank` | [`Normalizer.lean`](KushkuleyBalanov/Chapter3/Normalizer.lean) |
| Remark 3.2 | `remark_3_2_orthogonal`, `remark_3_2_dimension_orthogonal` | [`SphereTube.lean`](KushkuleyBalanov/Chapter3/SphereTube.lean), [`TubeDimension.lean`](KushkuleyBalanov/Chapter3/TubeDimension.lean) |
| Remark 3.3 | `remark_3_3_orthogonal_sphere` | [`StratumProduct.lean`](KushkuleyBalanov/Chapter3/StratumProduct.lean) |

## Differences from the book

**Theorems 1.2, 1.3 and 2.1, targets and fixed sets (restricted).** The extension and comparison theorems use Euclidean
neighbourhood retracts in place of the general local connectivity assumptions on targets or
fixed sets.
This version is confirmed by the maintainer.

**Theorem 1.1 and Lemmas 1.5 and 1.6, fundamental domains (restricted).** The dimension bounds for fundamental domains use
separability. The Chapter 1 guide specifies the dimension inequalities used for condition (d) on
p. 20 and the settings of Lemmas 1.5 and 1.6.
This reading is confirmed by the maintainer.

**Chapter 1, Corollary 1.3 (restricted).** For the "if" direction of Corollary 1.3 the
fixed set of every closed subgroup is assumed to be a Euclidean neighbourhood retract. The
book assumes this only for the isotropy subgroups. The "only if" direction gives the
conclusion for all subgroups.
This version is confirmed by the maintainer.

**Chapter 1, Lemma 1.18 (encoding).** Lemma 1.18 gives a compact free manifold with boundary.
This encoding is confirmed by the maintainer.

**Theorem 2.1 and Corollary 2.9, mixed-orbit comparison (restricted).** The comparison assumes a closed invariant
homotopy set or imposes extra fixed-set conditions. Neither restriction is needed for equivariant
self-maps of representation spheres. The Chapter 2 guide details the group assumptions in
Corollary 2.9.
This version is confirmed by the maintainer.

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

**Theorem 3.1, simultaneous formulas (restricted).** The simultaneous formulas are a case of
Theorem 3.1. They use orthogonal joins with free normal factors.
On general manifolds the comparison under fixed-set dimension bounds gives the degree difference
on the whole manifold.
This version is confirmed by the maintainer.

**Chapter 3, Lemma 3.2 (restricted).** Lemma 3.2 is formalized for tubes with a fibrewise
contraction, product tubes and zero sections of oriented vector bundles. The relative open
set W is the part of the tube over the complement of the compact set, or an open set
containing the product tube over it. A general submanifold with arbitrary W is not covered.
This version is confirmed by the maintainer.

**Chapter 3, Lemma 3.2, orientation order (reading).** The orientation of the ambient
manifold puts the normal coordinates first. The printed lemma cites Dold and fixes no order.
The other order changes the sign by `(−1)^{nk}`.
This convention is confirmed by the maintainer.

**Chapter 3, Lemma 3.5 (in part).** Lemma 3.5(b) is formalized in a trivial tube without
further strata. The Lean result `lemma_3_5_a_tube` is a separate normal-rank vanishing
lemma: the local degree vanishes when the zero section of the tube has smaller dimension
than the subspace D. It is not a case of Lemma 3.5(a), which treats the opposite inequality
under condition (c).
This version is confirmed by the maintainer.

**Lemma A and Remarks 3.2 and 3.3 (in part).** These are formalized for
representation spheres only. For semifree actions the radial tube and retraction are
constructed. For general finite orthogonal actions equivariant deformations that do not
increase Hausdorff dimension replace the smooth frontier and the foliation by smooth curves.
This version is confirmed by the maintainer.

**Lemma B (different proof).** The proof uses supported smooth perturbations and
Sard's theorem and does not require an equivariant triangulation.
This version is confirmed by the maintainer.

**Lemma 3.8 (in part).** The printed lemma concerns a finite group acting smoothly on a
manifold and gives one map with conditions (i)–(vi) on p. 63. The Lean results treat
spheres of orthogonal representations whose points have stabilizer 1, H or G, under the
dimension bounds `dim Eᴷ ≤ dim Vᴷ` for these subgroups. The maps have finitely many zeros,
none at a stabilizer with strict inequality (condition (v)). For normal H and positive
fixed dimensions they have the product form of condition (iii) near the zeros, with a
normal map that is the same at all of them. Conditions (i), (ii), (iv) and (vi) are not
stated. For general orbit types the induction assumes relative extensions on the
fixed cylinders that satisfy the required local conditions.
This version is confirmed by the maintainer.

## Beyond the numbered results

For separable metrizable spaces the library proves that covering dimension, small
inductive dimension and large inductive dimension agree, including for infinite dimension.
See [InductiveEquality](../../lib/TopComb/Dimension/InductiveEquality.lean).

The library constructs smooth equivariant embeddings and nearest-point projections for finite
groups. It also gives an example distinguishing the compact Lie hypothesis of Lemma 2.3 from
the weaker condition of being compact and not totally disconnected.

## Not formalized

The guides to [Chapter 1](KushkuleyBalanov/Chapter1/README.md),
[Chapter 2](KushkuleyBalanov/Chapter2/README.md) and
[Chapter 3](KushkuleyBalanov/Chapter3/README.md) list the omitted results and the
mathematical ingredients they require. Chapters 4 and 5 are outside this package's coverage.

Lemma 3.8 (pp. 62–70) is formalized in part, as described above: for semifree actions and
for three stabilizers on spheres of orthogonal representations. For other actions the package
proves ingredients: the cylinder extension with finitely many regular zeros when every
non-free point carries a prescribed nonvanishing homotopy, relative extensions that keep
prescribed germs at zeros, the gluing of a Weyl map over the translates of a fixed set, and
an induction over orbit types that assumes the fixed-set extensions at every stage
(`HasFiniteTraceSteps`, `HasFixedCylinderSteps`). Conditions (i), (ii), (iv) and (vi), general
smooth manifolds, incomparable stabilizers, the coefficients `α` and the treatment of spurious
orbit types on pp. 64–66 are open.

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
