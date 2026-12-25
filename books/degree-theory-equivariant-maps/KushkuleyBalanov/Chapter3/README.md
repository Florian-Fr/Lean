# Chapter 3. Degree theory for equivariant maps of manifolds with smooth actions

## Results

| Pages | Statements | Lean |
| --- | --- | --- |
| 44, 49 | Relative Weyl groups, normalizer indices, finiteness at maximal rank | [Normalizer](Normalizer.lean), `card_relativeWeyl_mul`, `remark_3_1`, `remark_3_1_maximalRank` |
| 45, 71 | Orbit types with equal fixed dimensions and the gcd of their orbit sizes | [EqualTypes](EqualTypes.lean), `mem_equalDimensionTypes_iff`, `corollary_3_12_of_coveringDim` |
| 47, 49–50 | Stabilization of fixed sets along a dense chain, torus comparison, equality when no stabilizer has maximal rank | [Torus](Torus.lean), `proposition_3_1_a`, `corollary_3_3_a_of_dim`, `corollary_3_5_of_no_maximalRank` |
| 45–48 | Theorem 3.1 and Corollaries 3.1 and 3.2 for finite groups: normal maps, coefficients `α`, all fixed sets at once | [DegreeFormula](DegreeFormula.lean), `theorem_3_1`, `theorem_3_1_normalizer`, `theorem_3_1_of_normal`, `corollary_3_1`, `corollary_3_2` |
| 48 | Degree comparison on the whole manifold under fixed-set dimension bounds | [Comparison](Comparison.lean), [EqualTypes](EqualTypes.lean), `theorem_3_1_bottom_equal_types`, `corollary_3_2_a_of_notMem_equalDimensionTypes` |
| 48 | Example for the condition on the dimensions in Theorem 3.1 and Corollary 3.2(a) | [InvolutionExample](InvolutionExample.lean), `InvolutionExample.example_3_1` |
| 48, 51–53 | A case of Theorem 3.1: simultaneous formulas on joins with two and three orbit types | [Semifree](Semifree.lean), [Chain](Chain.lean), `corollary_3_1_free_block`, `theorem_3_1_semifree`, `theorem_3_1_three_types` |
| 48, 51–52 | Restriction to a face, degrees of normal maps, reduction modulo a prime | [JoinComparison](JoinComparison.lean), [NormalDegree](NormalDegree.lean), `corollary_3_7_join`, `corollary_3_7_sign`, `corollary_3_2_b_of_two_rows` |
| 54–56 | Cap product on excisive triads and detection of local degree at a point | [Cap](Cap.lean), `lemma_3_1`, `lemma_3_2_point`, `lemma_3_3_point`, `lemma_3_4_point` |
| 55 | Supported Thom cap in products, open tubes and oriented vector bundles (cases of Lemma 3.2) | [ProductCap](ProductCap.lean), [ThomProduct](ThomProduct.lean), [TubeCap](TubeCap.lean), [LocalTubeCap](LocalTubeCap.lean), [ThomTube](ThomTube.lean), [ThomBundle](ThomBundle.lean), `lemma_3_2_product`, `lemma_3_2_closed_tube`, `lemma_3_2`, `lemma_3_2_bundle` |
| 55–57 | Lemma 3.2 for closed submanifolds and Lemma 3.5 for a family of submanifolds | [SubmanifoldDegree](SubmanifoldDegree.lean), `lemma_3_2_submanifold`, `IsAdaptedFamily`, `lemma_3_5_a`, `lemma_3_5_b`, `lemma_3_5_b_general` |
| 55–56 | Thom class of a linear subspace and vanishing of local degree | [LinearThom](LinearThom.lean), `linearThom_restrict`, `lemma_3_3_submodule`, `lemma_3_4_submodule` |
| 56–57 | Normal-rank vanishing in a trivial tube, separate from Lemma 3.5(a), and equal normal ranks in a trivial tube (Lemma 3.5(b)) | [NormalSlice](NormalSlice.lean), [NormalDisc](NormalDisc.lean), `lemma_3_5_a_tube`, `lemma_3_5_b_tube`, `tubeNormalMap_eq_zero_iff` |
| 58–60 | Smooth invariant defining function for the nonprincipal locus on an orthogonal sphere | [Product](Product.lean), `lemma_3_6_orthogonal_principal`, `lemma_3_7_orthogonal` |
| 58–60 | Lemma 3.6, Lemma A, continuity in Remark 3.2 and Remark 3.3 on compact manifolds | [InvariantFoliation](InvariantFoliation.lean), `lemma_3_6`, `InvariantFoliation`, `lemma_A`, `remark_3_2`, `remark_3_3` |
| 60 | Remark 3.3 for compact Lie groups | [InvariantFoliationFixed](InvariantFoliationFixed.lean), `remark_3_3_compact`, `remark_3_3_compact_function` |
| 60 | Remark 3.4: Lemma 3.6, Lemma A and the projection for compact Lie groups | [InvariantFoliationCompact](InvariantFoliationCompact.lean), `remark_3_4_lemma_3_6`, `remark_3_4_lemma_A`, `remark_3_4_projection`, `remark_3_4_orbit_types` |
| 60 | Remark 3.4: two circles in the torus without a function as in Lemma 3.6 | [SubmanifoldFamilies](SubmanifoldFamilies.lean), `SubmanifoldFamilies.remark_3_4_example` |
| 60 | Invariant tubes, radial arcs and retraction for semifree orthogonal actions | [SphereTube](SphereTube.lean), `lemma_A_orthogonal`, `remark_3_2_orthogonal`, `sphereTube_strong_deformation` |
| 60 | Regular neighbourhoods of the higher-isotropy set in a fixed sphere | [StratumProduct](StratumProduct.lean), `remark_3_3_orthogonal_sphere`, `exists_stratumProduct_neighborhood` |
| 60–61 | Retractions for intersecting fixed spheres and dimensions of projected traces | [ArrangementTube](ArrangementTube.lean), [TubeDimension](TubeDimension.lean), [ArrangementPosition](ArrangementPosition.lean), `exists_higherIsotropy_strong_deformation`, `lemma_B_arrangement` |
| 61 | General position for a finite family of subspaces | [RegularDimension](RegularDimension.lean), [GeneralPosition](GeneralPosition.lean), `lemma_B_dimension_of_transverse`, `lemma_B_approx`, `lemma_B` |
| 61 | General position with prescribed values | [RelativePosition](RelativePosition.lean), [FreeComplement](FreeComplement.lean), `lemma_B_relative`, `lemma_B_free_complement` |
| 62–63 | Lemma 3.8 for `dim Mᴷ ≤ dim Sᴷ`, relative to a closed invariant set | [CylinderZeros](CylinderZeros.lean), `lemma_3_8`, `lemma_3_8_vi`, `ZeroConditions` |
| 62–70 | Lemma 3.8, case or ingredient: relative cylinder construction with free complement | [CylinderPosition](CylinderPosition.lean), `lemma_3_8_cylinder_regions`, `lemma_3_8_cylinder_ends` |
| 62–70 | Lemma 3.8, case or ingredient: Preservation of local models at prescribed zeros | [ProtectedCylinder](ProtectedCylinder.lean), `lemma_3_8_cylinder_local`, [CylinderModel](CylinderModel.lean), `lemma_3_8_cylinder_model` |
| 62–70 | Lemma 3.8, case or ingredient: Semifree representation spheres | [SemifreeCylinder](SemifreeCylinder.lean), `lemma_3_8_semifree_prescribed`, [SemifreeExtension](SemifreeExtension.lean), `lemma_3_8_semifree` |
| 62–70 | Lemma 3.8, case or ingredient: Local contributions in the semifree case | [RegularIndex](RegularIndex.lean), [NormalIndex](NormalIndex.lean), [NormalContribution](NormalContribution.lean), `HasNormalGerms.fixedContribution` |
| 62–70 | Lemma 3.8, case or ingredient: Normal lines | [LineContribution](LineContribution.lean), `normalLine_isometry`, `HasNormalGerms.lineContribution` |
| 62–70 | Lemma 3.8, case or ingredient: Extension from a normal subgroup | [SubgroupModel](SubgroupModel.lean), [SubgroupCylinder](SubgroupCylinder.lean), `lemma_3_8_subgroup` |
| 62–70 | Lemma 3.8, case or ingredient: Compatible models for three stabilizers | [ChainCylinder](ChainCylinder.lean), `lemma_3_8_chain_deficit`, `lemma_3_8_chain_relative`, `lemma_3_8_three_stabilizers` |
| 62–70 | Lemma 3.8, case or ingredient: Zero types, including empty fixed spheres | [ChainZeros](ChainZeros.lean), `lemma_3_8_three_zeros`, `EqualZeroRanks` |
| 62–70 | Lemma 3.8, case or ingredient: The two successive normal factors | [ChainContribution](ChainContribution.lean), `HasNormalGerms.chainContribution` |
| 62–70 | Lemma 3.8, case or ingredient: gluing over translates, and induction from assumed fixed-set extensions | [StratumExtension](StratumExtension.lean), `existsUnique_stratumExtension`, `IsStratumExtension.bijOn_newTrace`, `lemma_3_8_cylinder_of_finiteTraceSteps`, [StratumInduction](StratumInduction.lean), `lemma_3_8_of_typeModelSteps`, [StratumCylinder](StratumCylinder.lean), `lemma_3_8_cylinder_fixedModels`, `lemma_3_8_cylinder_zeroGerms` |
| 50, 54 | Theorems 3.2 and 3.2′ with one family of integers for all subgroups of maximal rank | [CompactDegreeFamily](CompactDegreeFamily.lean), `theorem_3_2`, `theorem_3_2_maximalRank`, `theorem_3_2'`, `theorem_3_2'_maximalRank` |
| 51 | Corollary 3.6 for compact Lie groups | [CompactTargets](CompactTargets.lean), `corollary_3_6_maximalRank`, `corollary_3_6_compact`, `corollary_3_6_a`, `corollary_3_6_vanishing`, `corollary_3_6_torus`, `corollary_3_6_e_torus`, `corollary_3_6_e_degree`, `corollary_3_6_e_formula` |
| 51–53 | Corollaries 3.6–3.10 for finite groups: maps to manifolds, semi-free actions, relations between the coefficients, chains of orbit types | [DegreeCorollaries](DegreeCorollaries.lean), `corollary_3_6`, `corollary_3_7_a`, `corollary_3_7_b`, `corollary_3_8`, `corollary_3_9`, `corollary_3_10`; Corollary 3.10 for a target manifold: [DegreeCorollariesTarget](DegreeCorollariesTarget.lean), `corollary_3_10_target` |
| 51–54 | Corollaries 3.6 (relative form) and 3.7–3.10 for compact Lie groups | [CompactCorollaries](CompactCorollaries.lean), `corollary_3_6_relative`, `corollary_3_7_c`, `corollary_3_7_d`, `corollary_3_8_compact`, `corollary_3_9_compact`, `corollary_3_10_compact` |
| 51–54 | Corollaries 3.7–3.10 in relative form; Corollary 3.8 with the orbit types in `O_*(M, N)` only | [RelativeCorollaries](RelativeCorollaries.lean), `corollary_3_7_a_relative`, `corollary_3_7_b_relative`, `corollary_3_7_d_relative`, `corollary_3_8_equalDimension`, `corollary_3_8_compact_equalDimension`, `corollary_3_8_relative`, `corollary_3_9_relative`, `corollary_3_10_relative`, `corollary_3_10_relative_compact`, and the forms with `_target` |
| 52 | Example for the condition on the isotropy groups in Corollary 3.9 | [ChainExample](ChainExample.lean), `ChainExample.example_3_9` |
| 53 | Example for the condition on the isotropy groups in Corollary 3.10 | [IncomparableExample](IncomparableExample.lean), `IncomparableExample.example_3_10` |
| 49–51 | Example for the conditions on dimensions in 3.2(a), 3.3(a), 3.7(d) and 5.3(a) | [BlowDownExample](BlowDownExample.lean), `BlowDownExample.example_3_2_a`, `BlowDownExample.example_3_7_d`, `BlowDownExample.example_5_3_a` |
| 49–50, 53–54 | Degree formulas for compact Lie groups: tori, subgroups with finite Weyl group, maximal rank, relative form | [CompactDegreeFormula](CompactDegreeFormula.lean), `corollary_3_3`, `corollary_3_4`, `corollary_3_4_types`, `theorem_3_2_a`, `theorem_3_2_b`, `theorem_3_2_c`, `corollary_3_5`, `theorem_3_2'_a`, `theorem_3_2'_b`, `theorem_3_2'_c` |
| 72 | Counting torus-fixed cosets, Euler characteristic of homogeneous spaces | [Normalizer](Normalizer.lean), [Euler](Euler.lean), `lemma_3_9_fixed_cosets`, `lemma_3_9_of_le_normalizer`, `lemma_3_9_of_finiteIndex`, `lemma_3_9_iff_multiplicativity` |

## The simultaneous degree formula

Let a finite group `G` act on a join of two positive-dimensional spheres. The first
factor is fixed pointwise and the second carries a free orthogonal action. Consider two
equivariant maps into a second join with factors of the same dimensions and free second
factor. Write `Δ` for the difference of their degrees and `Δ₀` for the difference on
the first sphere, with the orientations used in `theorem_3_1_semifree`. Then

```
Δ₀ = d
Δ  = |G| c + α d.
```

The coefficient `α` is the degree of an equivariant map between the second spheres.
It can be chosen before the two maps. Its residue modulo `|G|` is independent of that
choice and is a unit. For each map the join of its restriction and the chosen normal
map agrees with it on the nonfree locus. The comparison follows from Corollary 2.4
and the degree of a join. The maps need not preserve the join parameter.

For a surjection `G → Q` of finite groups with nontrivial kernel `H` and nontrivial
quotient, start with a semifree join for `Q`, pull the action back to `G` and adjoin
a free `G`-sphere. Perform the same construction on the target, allowing a different
orthogonal action on each factor. Write `Δ_H` for the degree difference on the inner
join and `Δ_G` for that on its first sphere. The three rows of
`theorem_3_1_three_types` use the same integers `l, m, n` throughout.

```
Δ_G = n
Δ_H = |Q| m + β n
Δ   = |G| l + α |Q| m + α β n.
```

The adjacent coefficients are units modulo `|G|` and `|Q|`, respectively.
The first face in the target need only contain the images of the fixed points.
The hypotheses impose freeness on the two normal factors in both source and target.

## Definitions

* `normalizerCosets H K` is the quotient of `N(H)` by `K ∩ N(H)`. For `H ≤ K`,
  `relativeWeyl K H` is the quotient of this intersection by `H`.
* `equalDimensionTypes X Y B` represents `O_*(X,Y,B)`. It contains the orbit types
  in the source above the type of `B` for which the two fixed sets have equal covering
  dimension. `equalDimensionTypesBetween` also imposes an upper endpoint.
* `joinFace` includes the first sphere at parameter zero. The auxiliary point on the
  second sphere has no effect on the inclusion.
* `IsExcisiveTriad` in the shared library uses the homology comparison of the sum
  of two singular chain subcomplexes with chains on the union.

## The supported cap in Lemma 3.2

Let `π : M → N` be a tube projection with section `i` and let `A ⊆ N` be compact.
Use the integral Thom class relative to the complement of the section. Capping
the ambient fundamental class along `i(A)` with this class gives the image of
the fundamental class along A under the section. The target is

```
H_q(M, π⁻¹(N ∖ A)),    q = dim N.
```

Projection identifies this group with `H_q(N, N ∖ A)` by fibrewise contraction.
For the projected identity alone the contraction is unnecessary. Projection
commutes with restriction of support. At each point of A a chart reduces the
calculation to the Kronecker pairing of a cup product with the local orientation.

The normal coordinates come first. In the product of two positive-dimensional
oriented manifolds the ordered cup pairing selects a unique product orientation,
even for disconnected or noncompact factors. For an open product tube with
closed core, excision extends the normal class. For a general tube the theorem
assumes a class whose restriction to the central fibre of each chart is the
specified generator. The vector bundle version uses the Thom class of an
oriented real bundle and scalar contraction. Its hypothesis `NormalFirstAt`
specifies compatibility of the given total and base orientations in a positive
trivialization at each point of A. It does not require a global trivialization.

## Differences from the book

* Theorem 3.1 assumes `dim Mᴷ ≤ dim Sᴷ` for the stabilizers `K` and counts the points of `G/K` that are
  fixed by `H`, with the coefficient of the corresponding conjugate of `H`, in place of
  `α(K, H) |N(H, K)|`. The two forms agree for normal `H` and for `H = K`; see `theorem_3_1_normalizer`.
  The proof does not use Lemma 3.8.
* The simultaneous formulas on joins are cases of Theorem 3.1: the orthogonal joins with free
  normal factors described above.
  The case of Corollary 3.2(b) is the arithmetic implication from a two-row formula.
  The normal degree comparison for compact Lie groups uses continuous orthogonal
  sphere actions. For an infinite group the normal degree is unique and equals ±1
  when both normal actions are free.
* For general manifolds the finite group comparison concerns the degree on the
  whole space. It assumes a closed connected oriented source of positive dimension,
  an orthogonal target sphere of the same dimension and `dim Mᴷ ≤ dim Sᴷ` at every
  stabilizer. The sum in `exists_degree_difference_sum_equal_types` uses `O_*`.
  The weighted version assumes a faithful source action, coefficient one at the
  trivial group and coprimality to the stabilizer order at each contributing type.
  These coefficients enter as parameters. The integers in that sum concern one row.
  Corollary 3.12 uses the gcd for equal dimensions. Corollary 3.2(a) applies when
  the whole group is absent from the equal-dimension types.
* Proposition 3.1(a) uses compact locally smooth spaces of a commutative compact
  Lie group. The chain can be any increasing directed family with dense union.
  The torus comparison in Corollary 3.3(a) uses finitely many distinct stabilizers
  and a connectivity bound on the target fixed sphere, implied by a strict dimension
  inequality. Corollary 3.5 covers the case of a torus lying in no stabilizer.
* Lemma 3.1 uses integral singular (co)homology. Lemma 3.2 is formalized for
  closed submanifolds and arbitrary W (`lemma_3_2_submanifold`), and separately for vector
  bundles, tubes and product tubes, with the pairs above. In the latter W is
  the part of the tube over `N ∖ A`, or an open set containing the product tube over
  `N ∖ A`. The orientation of
  the ambient manifold puts the normal coordinates first. The printed lemma cites
  Dold, p. 319, and fixes no order. The other order changes the sign by `(−1)^{nk}`.
  This convention is a reading. For
  Lemmas 3.3 and 3.4 let D be a positive-dimensional proper linear subspace of V.
  Projection onto a chosen complement pulls the local orientation dual at zero
  back to a class in `Hᵖ(V,V ∖ D)`, where p is the codimension. Its restriction to
  every normal fibre is the chosen generator. Pairing the product of two point
  classes with a cycle from sphere charts proves the vanishing criterion. Lemma
  3.4 needs no chosen complement. These statements use the complement pair of
  the entire inverse image of D.
* Lemma 3.5 is formalized for a family of submanifolds in `SubmanifoldDegree.lean`. The
  results of `NormalDisc.lean` use a tube given by an open embedding `B × E → M` containing all
  zeros and a splitting `V ≃ D × F` with both target factors of positive rank.
  Inside the tube the inverse image of `D × {0}` must lie in the zero section.
  If `dim E > dim F` the degree vanishes (`lemma_3_5_a_tube`). Here the zero
  section has smaller dimension than `D × {0}`, so this is a separate normal-rank
  vanishing lemma and not a case of Lemma 3.5(a). The printed Lemma 3.5(a) treats
  the opposite inequality under condition (c); it is `lemma_3_5_a`. The tube version
  of Lemma 3.5(b) has no further strata.
  For equal ranks and a path-connected
  base, nonzero degree forces the inverse image to be the whole zero section
  in this tube. Each normal slice has nonzero local degree, and at some centre
  the full map vanishes. Excision and the exact sequence of a triple give
  injectivity for extension of supports into the zero section in positive
  degrees through the normal rank.
* Lemma 3.6, Lemma A, the continuity in Remark 3.2 and Remark 3.3 are in
  `InvariantFoliation.lean` for smooth actions on compact manifolds. The remaining items
  concern representation spheres. There Lemmas 3.6 and 3.7 use a product of squared
  displacements. The manifold differential is nonzero on all sufficiently small positive
  levels. Passing to the image group accommodates ineffective actions. For
  Lemma 3.7 a directional-derivative estimate for this product takes the place
  of items (iii) and (iv), which concern the book's function.
* On representation spheres the radial foliation in Lemma A and Remark 3.2 uses a finite semifree
  orthogonal action with nontrivial image. Orthogonal projection to the moving directions gives the radius. The
  punctured closed tube is homeomorphic to its smoothly embedded frontier times
  `(0,r]`. Normalized projection to the fixed space is smooth on the open tube
  and constant along the radial arcs. It gives an equivariant strong deformation
  retraction. In Remark 3.3, for any finite group and positive-rank fixed space,
  the product over all elements outside H cuts out exactly the points with
  stabilizer strictly containing H. Its small levels have free Weyl action. A
  point of higher isotropy can itself have trivial Weyl stabilizer.
* For general finite orthogonal actions the strong deformation onto the
  nonprincipal set and the Weyl-equivariant deformation onto the higher-isotropy
  set in the H-fixed sphere use arbitrarily small invariant neighbourhoods.
  The neighbourhoods are defined by minimum displacement. They need not be
  the smooth regular sublevels above, and the deformation is not the foliation
  by smooth curves of Lemma A. In place of smoothness on each orbit
  stratum the dimension proof uses finitely many differentiable pieces.
* For a maximal torus `T`, Lemma 3.9 counts the fixed cosets for all closed `K ≥ T`.
  The Euler characteristic formula is `lemma_3_9` in [MaximalRank](MaximalRank.lean), for
  singular homology, with a form for Čech cohomology and one for `rank K = rank G`.

## General position and prescribed maps

For Lemma B the action of a finite group on a compact metrizable manifold without
boundary is smooth and free. Given a finite family of subspaces `Lᵢ` of a real
representation V, the construction uses the quotient maps to `V/Lᵢ` composed with
all inverse group elements. A common translation vector gives regular values for
all these maps by Sard’s theorem in Baire category form. Localized equivariant
translations cover a compact free set. Openness of regularity on compact sets
preserves the conditions established on earlier patches.

For `dim M = d − k` and `dim V = d + 1` the inverse image of the union of the
translates of `Lᵢ` has covering dimension at most `dim Lᵢ − k − 1`. In expected
dimension zero it is finite, and in negative expected dimension it is empty.
The approximation theorem also applies to compact free subsets of a second
countable manifold, fixing the map outside a prescribed invariant open set.

The relative extension statements use isometric actions on V and a continuous
equivariant map from a closed invariant K to the closed ball, with free action
outside K. When the map misses each subspace, `lemma_B_relative` gives the bounds
on the whole manifold. Without this avoidance assumption, `lemma_B_free_complement`
gives them outside an arbitrarily small invariant neighbourhood of K. On this
regular sublevel the extension agrees with a smooth map to the open ball.

For a finite orthogonal action on a sphere, `lemma_B_arrangement` first
chooses a tube and deformation inside any prescribed neighbourhood of the
nonprincipal set. It uses weighted projections to intersections
of fixed subspaces. Every time slice preserves upper bounds on Hausdorff
dimension. The target representation, subspaces and compact free set
can then be chosen, so the free set can lie inside the tube. A single
perturbation gives the bounds on the free set. For its intersection with the
closed tube, the images of these traces retain the same covering dimension
bound, emptiness in negative expected dimension and finiteness in expected
dimension zero under every time slice of the deformation.

## Cylinder and induction in Lemma 3.8

Lemma 3.8 is proved in [`CylinderZeros.lean`](CylinderZeros.lean) under the condition `dim Mᴷ ≤ dim
Sᴷ` for the stabilizers `K`. The results below are separate cases and ingredients of the printed
proof; `lemma_3_8` does not use them.

Let a finite group act smoothly on a compact metrizable manifold M without
boundary and by linear isometries on the target. Extend on `M × I` using
perturbations on `M × ℝ`. A continuous equivariant map to the closed unit ball
can be prescribed on a closed invariant K with free complement. Choose a closed
region for each subspace L. Where the region meets K, the data must avoid
every translate of L. In that region the inverse image has the usual bounds
for expected dimension `dim M + 1 − codim L`. If the dimension of the cylinder
equals that of the target, nonzero data give finitely many regular zeros on
the entire cylinder. This applies to sphere-valued end maps joined by a prescribed
homotopy on a closed invariant subspace containing the nonfree points. In this case,
or for a free action, the nonfree part of the cylinder carries no zeros, and the
conditions of Lemma 3.8 on zeros in nonfree strata do not arise.

The data on K can also have zeros. In `lemma_3_8_cylinder_local` the input
is a ball-valued map on the cylinder with an open set containing its zeros
on K and no zeros outside K in that open set. The perturbation agrees with
the map near every point of K. For cylinder dimension at most the target
dimension the zeros off K are finite and regular. In strict inequality there
are none. [CylinderEnds](CylinderEnds.lean) adjusts both ends of a model
while preserving its germs at zeros on the prescribed side.

### Semifree representation spheres

Let E and V be finite-dimensional real orthogonal representations. Write
P and Q for their fixed subspaces. Suppose `0 < dim P ≤ dim Q`,
`dim E ≤ dim V` and the action on the sphere of E is free outside the sphere
of P. The target action is arbitrary. Given two equivariant sphere-valued ends,
`lemma_3_8_semifree` constructs an equivariant map F from the cylinder to the
closed ball in V. Its restriction f to the fixed cylinder takes values in Q.
Both f and the restriction of F to the free part have finitely many zeros.
On each part the zeros are regular for equal dimensions and absent for strict
inequality in the corresponding dimension bound.

A fixed zero forces `dim P = dim Q`. The ambient bound then gives
`dim Pᗮ ≤ dim Qᗮ`, and [NormalDirection](NormalDirection.lean) constructs
an equivariant map u from the sphere of Pᗮ to the sphere of Qᗮ. The same
u works at every fixed zero. [NormalModel](NormalModel.lean) and
[NormalCoordinates](NormalCoordinates.lean) give a germ which, in the product
chart, is a positive multiple of the product of f with the cone on u.
Locally the preimage of Q is precisely the fixed cylinder. The version
`lemma_3_8_semifree_prescribed` accepts specified f and u.

In equal fixed and ambient dimensions, the chart puts the fixed cylinder
first and the normal directions second. For compatible orientations,
`splitCylinder_localIndex` computes the product of the two indices.
`splitCylinder_localIndex_comap` identifies the chart index with the ambient
index using the orientations pulled back by the chart and the target splitting.
At an interior regular zero the fixed index is ±1. In normal rank at least two
the cone index equals the homological degree of u with the boundary orientations.
Thus for any finite set A of fixed zeros, `HasNormalGerms.fixedContribution` gives

```
∑ (ambient index at x) = deg(u) · ∑ (fixed index at x),   x ∈ A.
```

For arbitrary normal rank `HasNormalGerms.coneContribution` gives the formula
with the vertex index of the normal cone. In rank one the moving sphere consists
of two points. An equivariant map to the other moving sphere cannot be constant,
since a constant value would give a nonzero fixed vector in the moving summand.
Thus its cone is an equivariant linear isometry. In
`HasNormalGerms.lineContribution` the common index is the degree of this
isometry, hence ±1.

### Three stabilizers

Let the stabilizer of each point of the source sphere be one of `1, H, G`.
Assume `dim Eᴷ ≤ dim Vᴷ` for these three subgroups K. In
`lemma_3_8_three_zeros` the equivariant extension F of the two sphere-valued
ends takes values in the closed unit ball. It has finitely many zeros. If
`F(x,t) = 0`, equality holds in the dimension bound for the stabilizer of x.
There is no positivity hypothesis on the ranks. If H occurs, the stabilizer
condition forces H to be normal. If H does not occur the action is semifree.

For example, let G be cyclic of order four and H its subgroup of order two.
Every orthogonal action of G satisfies the condition on stabilizers. If
`dim Eᴴ < dim Vᴴ` and the other two bounds hold, the cylinder has no zero
whose stabilizer is exactly H. Zeros at G-fixed points are possible when
`dim Eᴳ = dim Vᴳ`.

For normal H and positive source fixed ranks, `lemma_3_8_three_stabilizers`
gives the extension together with the maps on the two fixed cylinders.
[QuotientSphere](QuotientSphere.lean) identifies the fixed space of the
quotient action on Eᴴ with Eᴳ. The action of G/H on the sphere of Eᴴ is
semifree. Write d for the map on the G-fixed cylinder and f for the map on the
H-fixed cylinder. The zero set splits into the zeros of d, the zeros of f
outside the G-fixed cylinder and the zeros of F outside the H-fixed cylinder.
The respective restrictions have regular zeros on these parts.

* When `dim Eᴴ = dim Vᴴ`, the bound on ambient dimensions gives the rank
  inequality between the orthogonal complements of Eᴴ and Vᴴ. The action on
  the source normal sphere is free. A single equivariant normal map works
  at every zero of f. At zeros of d, [NestedProjection](NestedProjection.lean),
  [NestedCone](NestedCone.lean) and [NestedModel](NestedModel.lean) combine
  the two successive cones into a single cone on the orthogonal complement of
  Eᴳ. Its direction map extends the direction on the smaller normal sphere.
* When `dim Eᴴ < dim Vᴴ`, all zeros of f belong to d. At such a zero,
  `dim Eᴳ = dim Vᴳ`. [ChainDirection](ChainDirection.lean) extends the normal
  direction of the quotient action over the ambient normal sphere by
  Corollary 1.4. [RestrictModel](RestrictModel.lean) identifies the restriction
  of the resulting model with the model for f near its zeros.
  [CylinderLift](CylinderLift.lean) corrects the restriction elsewhere by the
  difference of two homogeneous extensions and radial retraction. No inequality
  on the ranks of the orthogonal complements of Eᴴ and Vᴴ is needed here.

Suppose equality holds at all three subgroups and the orientations agree with
the product charts. Write i₁ and i₂ for the cone indices of the two successive
normal maps. For every zero of d, `HasNormalGerms.chainContribution` gives

```
ambient index = index on the G-fixed cylinder · i₁ · i₂.
```

The same factor applies to a sum over any finite family of these zeros.
Changing the model vector space on the middle cylinder transports the
orientation and preserves its index. No regularity of f at the zeros of d
is required.

### Induction over stabilizers

For a finite group, a compatible Weyl map on the H-fixed set extends uniquely
over its translates once the domain contains all points with stabilizer
strictly larger than H in that fixed set. The zero orbits outside the old domain
correspond bijectively to the Weyl zero orbits outside that domain. Incomparable
stages commute when both are available. Induction over the remaining stabilizers
gives a global extension with finitely many zeros outside the initial domain under
`HasFiniteTraceSteps`. That hypothesis requires a compatible Weyl extension
with finitely many zeros outside the current domain at each maximal remaining
stabilizer, including stages where the old map already has zeros. The book's
construction allows zero sets with finitely many connected components (Case I on
p. 69), so the finite-trace hypothesis is a restriction. Lean does not discharge it.

The induction `exists_extension_of_stratumSteps` allows a predicate on the
intermediate maps. In `lemma_3_8_cylinder_fixedModels` this predicate records
conditions on fixed-cylinder restrictions and counts of zero orbits of each
exact type. The relative hypothesis `HasFixedCylinderSteps` only concerns
extensions over a fixed cylinder with free Weyl complement. In
`lemma_3_8_cylinder_zeroGerms` the conditions specify an invariant target
set, allowed orbit types and admissible germs on the fixed cylinders.
The resulting map preserves the two ends and the given nonvanishing side
homotopy. Each zero lies off the prescribed set and has a translated germ
of the required kind on its stabilizer’s fixed cylinder.

## Not formalized

Lemma 3.8 (pp. 62–70) is formalized under the condition `dim Mᴷ ≤ dim Sᴷ`; the treatment on pp.
64–66 of the orbit types with `dim Mᴷ > dim Sᴷ` is not included. The set `O_**` is not defined; it
agrees with `O_*` under this condition. Proposition 3.1(b) is not included. Other open cases are the
bound for the dimension in Remark 3.2 on manifolds, and Remark 3.4 for families of submanifolds with
a condition on their intersections. Lemma B on an independent manifold with boundary would require
control in boundary charts.

Theorems 3.2 and 3.2′ and Corollaries 3.3–3.5 for compact Lie groups are in
[`CompactDegreeFormula.lean`](CompactDegreeFormula.lean). One family of integers `b(K)` for all
subgroups `H` of maximal rank is in [`CompactDegreeFamily.lean`](CompactDegreeFamily.lean).
Corollary 3.6 is in [`DegreeCorollaries.lean`](DegreeCorollaries.lean) for finite groups and in
[`CompactTargets.lean`](CompactTargets.lean) for compact Lie groups. Corollaries 3.7–3.10 are in
[`DegreeCorollaries.lean`](DegreeCorollaries.lean) for finite groups and in
[`CompactCorollaries.lean`](CompactCorollaries.lean) for compact Lie groups.
Corollary 3.12 is formalized in the cases above.

Corollary 3.11 is in [`InvolutionDegree.lean`](InvolutionDegree.lean), with degrees modulo two for
manifolds and fixed components that need not be orientable (`corollary_3_11`), and for integral
degrees (`corollary_3_11_oriented`, `corollary_3_11_integral`). The components of the fixed set of
`M` have at most the dimension of the fixed set of `N`; `corollary_3_11_dimension_condition` shows
that this condition is needed.
