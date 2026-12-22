# Chapter 1. Fundamental domains and extension of equivariant maps

## Results

| Pages | Statements | Lean |
| --- | --- | --- |
| 13–15 | Actions, orbit types, Gleason's orbit bundle with fibre `G/H` and structure group `W(H)`, gluing over an open partition | [Actions](Actions.lean), [Gleason](Gleason.lean), `lemma_1_1`, `lemma_1_2` |
| 15–17 | Retracts and connectivity, locally finite closed sums, finite orbit spaces, shrinking covers and closure of unions | [Dimension](Dimension.lean), `lemma_1_4`, `lemma_1_5_finite`, `lemma_1_7`, `lemma_1_8` |
| 16 | Dimension of a free compact Lie group action and invariant neighbourhoods on manifolds | [FreeOrbitDimension](FreeOrbitDimension.lean), `lemma_1_5_eq_prod`, `lemma_1_5_le`, [InvariantManifold](InvariantManifold.lean), `lemma_1_6_manifold` |
| 16 | Product dimension via relative Čech cohomology, invariant neighbourhoods with separate bounds on quotient strata | [Morita](Morita.lean), `lemma_1_5_of_cohomology`, `lemma_1_5_of_dim_le_one`, [InvariantStrata](InvariantStrata.lean), `lemma_1_6_strata`, `lemma_1_6_locallySmooth_of_dim` |
| 17–18 | Fundamental classes, degree on a pair and its boundary, additivity, degree of homeomorphisms and composition | [Degree](Degree.lean), `lemma_1_9` through `lemma_1_12` |
| 18–20 | Orientation characters, the contribution of a single orbit, product and cylinder orientations | [Degree](Degree.lean), `remark_1_1_a`, `remark_1_1_b`, `lemma_1_13`, `lemma_1_13_fundamentalClass`, `lemma_1_13_cylinder` |
| 20–22 | Quasi-fundamental domains for free compact Lie group actions, Theorem 1.1(a)–(c) | [Section2](Section2.lean), `theorem_1_1_quasi` |
| 20–22 | Fundamental domains with dimension bounds, including open domains for finite groups | [FundamentalDomain](FundamentalDomain.lean), `theorem_1_1`, `theorem_1_1_of_finite_dim`, [DomainDimension](DomainDimension.lean), `theorem_1_1_finite` |
| 23–25 | Admissible orderings, the filtrations (1.1) and (1.2), extension over one orbit type and over a saturation | [Section3](Section3.lean), `exists_admissibleOrder`, `lemma_1_15`, `lemma_1_16` |
| 25 | Borsuk extension, locally into an ENR and globally into a compact ENR | [Borsuk](Borsuk.lean), `theorem_1_2_local`, `theorem_1_2` |
| 16, 20–21 | Small frontiers and disjoint refinements for separable metrizable spaces, clopen versions in dimension zero | [MetricFrontier](MetricFrontier.lean), `lemma_1_3_separable`, `lemma_1_6_finite_separable`, `lemma_1_14_closure_separable`, `lemma_1_14_zero` |
| 16, 20–21 | Small frontiers and disjoint open refinements in the locally Euclidean case | [SmallFrontier](SmallFrontier.lean), `lemma_1_3`, `lemma_1_6_finite`, `lemma_1_14_closure` |
| 19–20 | Degree of a join of sphere maps and equivariance for orthogonal actions | [Join](Join.lean), `remark_1_2`, `remark_1_2_equivariant` |
| 24 | Iteration relative to a closed invariant subset, with one dimension lost per step | [IteratedDomains](IteratedDomains.lean), `exists_domain_step`, `exists_domainFiltration_of_dimension` |
| 24 | Extension along a finite filtration by closed domains | [Filtration](Filtration.lean), `proposition_1_1`, `proposition_1_1_homotopy` |
| 25–26 | Equivariant extension over finitely many orbit types, globally and on a neighbourhood | [Kuratowski](Kuratowski.lean), `theorem_1_3`, `theorem_1_3_local`, [Free](Free.lean), `lemma_1_17` |
| 26–27 | Equivariant extension and expansion of homotopies | [Homotopy](Homotopy.lean), [HomotopyExtension](HomotopyExtension.lean), `corollary_1_1`, `corollary_1_1_local`, `corollary_1_2` |
| 27 | Equivariant neighbourhood retracts and their fixed sets | [Neighborhood](Neighborhood.lean), [Jaworowski](Jaworowski.lean), `corollary_1_3` |
| 27 | Cutting out a compact free manifold with boundary by an invariant regular level | [RegularCut](RegularCut.lean), `exists_invariant_regular_cut`, `lemma_1_18_regular_cut` |
| 27–28 | Extension to a sphere, and extension into a ball with finitely many zeros | [Sphere](Sphere.lean), [TopologicalSphere](TopologicalSphere.lean), [SphereUnion](SphereUnion.lean), [Ball](Ball.lean), `corollary_1_4`, `corollary_1_5` |
| 24–26 | Neighbourhood and global extension from fixed-set bounds for finite groups | [FixedExtension](FixedExtension.lean), `exists_extension_near_fixed`, `exists_extension_on_union_fixed`, `exists_extension_fixed`, `exists_equivariant_map_of_fixed` |
| 28–29 | Extension of maps and homotopies under fixed-set dimension bounds | [Extendability](Extendability.lean), `corollary_1_6_finite`, `corollary_1_6_of_fixed_dimension` |

## Definitions

* On pp. 13–15 the action uses `MulAction` and `ContinuousSMul`. The stabilizer is
  `MulAction.stabilizer`, its conjugacy class `TopComb.orbitTypeOf`. The predicates
  `IsFreeAction`, `IsSemifreeAction` and `IsEffectiveAction` use these data.
  `fixedSet`, `isotropyStratum`, `higherIsotropy` and `orbitStratum` distinguish fixed
  points, exact isotropy, strictly larger isotropy and conjugate isotropy. `WeylGroup`
  is the normalizer quotient. A torus uses `TauCeti.Lie.IsTorus`. `HasMaximalRank`
  compares `TopComb.lieRank` for the subgroup and the ambient group.
* On pp. 15–16, `IsRetraction`, `IsRetract` and `IsNeighborhoodRetract` concern
  subspaces. `IsAR` and `IsANR` use the extension property for metrizable spaces.
  `IsENR` uses a Euclidean embedding. `IsGRetract` and `IsGENR` express equivariance.
  `IsContractible` and `IsLocallyContractible` apply to subspaces. `IsKConnected` and
  `IsLocallyKConnected` include dimension zero.
* On pp. 17–18, `fundamentalClassAround` and `HasDegreeOver` use integer singular homology
  relative to the complement of a compact set. `degreeOver` gives the unique integer for
  connected compact sets with compact inverse image. `degreeZero` uses radial projection.
  Boundary orientations use the connecting homomorphism. `TopComb.EquivHopf.Concordant`
  expresses agreement of the orientation characters.
* On p. 20, `IsQuasiFundamentalDomain` records the covering, disjointness and complement
  conditions for `D₀ ⊆ D`. In `IsFundamentalDomain G D₀ n` the larger domain `D` is
  the closure of `D₀`. The projection π maps `D₀` homeomorphically onto a dense open
  subset of `X/G`. The dimension conditions used for (d) are `dim D ≤ n`,
  `dim (D ∖ D₀) < n` and `dim ((X/G) ∖ π(D₀)) < n`.
* On p. 23, `IsAdmissibleOrder` puts larger isotropy types first.
  `previousStage` and `orbitStage` are the two successive stages used for extension.
* On p. 24, `IsDomainFiltration` and `ExtendsOverDomains` express the conditions on the
  filtration and the ordinary extension problem at each step. On p. 26, `IsPartialHomotopy`
  and `IsExpansion` distinguish the prescribed data from a homotopy on the whole space.
  On pp. 28–29, `ExtendsMapsAndHomotopies` states the two extension properties explicitly.

## Differences from the book

* In Lemma 1.5, `lemma_1_5_eq_prod` gives `dim X = dim ((X/G) × G)` for a free compact
  Lie group action on a metrizable space. The sum `dim (X/G) + dim G` is an upper
  bound. Equality holds for a locally Euclidean quotient, a countable cover of the
  quotient by locally closed manifolds, or a Euclidean subspace realizing its dimension.
  It also holds for a one-dimensional group on a positive-dimensional manifold.
  Equality also holds when the quotient has dimension at most one, has infinite
  dimension, or has nonzero relative Čech cohomology in its top dimension for some
  closed subspace and coefficients. For finite groups `lemma_1_5_finite` allows
  stabilizers. `lemma_1_5_of_morita` is a conditional reduction: it assumes Morita's
  product formula `dim ((X/G) × ℝᵈ) = dim (X/G) + d` for the orbit space.
* In `lemma_1_9` the manifolds with boundary are compact pairs with collared boundary.
  The target interior is connected and the target boundary is nonempty. The boundary
  orientations are induced by the given interior orientations.
* `lemma_1_10` uses finitely many open embeddings that partition the inverse image of the
  compact set. They may overlap elsewhere. `lemma_1_11` concerns connected manifolds.
  `lemma_1_12` uses proper maps and a preconnected intermediate space for global degree.
  `remark_1_1_b` assumes a finite orbit fibre and concordant actions.
* The product statements in Lemma 1.13 use closed connected oriented manifolds and the
  ordered cross product. `lemma_1_13_cylinder` writes the interval last and chooses the
  orientation giving the end at one minus the end at zero.
* Theorem 1.2 uses Euclidean neighbourhood retracts in place of the general metric
  connectivity assumptions. The global version uses compactness of the target,
  connectivity through `n` and covering dimension at most `n + 1` on the complement.
* Lemmas 1.3 and 1.14 use separable metrizable spaces. For a positive dimension bound
  Lemma 1.6 treats finite groups and locally smooth compact Lie group actions on such
  spaces. For arbitrary compact Lie actions `lemma_1_6_strata` assumes that on each
  orbit type the dimension of the quotient stratum plus that of the orbit is at most
  the ambient dimension bound. This includes the case of quotient strata of dimension
  at most one. In dimension zero there are clopen
  neighbourhoods, invariant under a compact group when the initial sets are invariant.
  The disjoint clopen partition in `lemma_1_14_zero` works for paracompact Hausdorff
  spaces. The locally Euclidean versions allow noncompact ambient spaces. In Lemma 1.14
  the closures of the disjoint open sets cover the space. The complement of the union
  of the open sets has dimension at most one less than the positive ambient bound.
* The dimension bounds in Theorem 1.1 use separability. If `n = dim (X/G)` then
  `dim D₀ = dim D = n`. For a group of dimension `d` the saturated remainder
  `G(D ∖ D₀)` has dimension less than `n + d`. The sum formula of Lemma 1.5 identifies
  `n + d` with the source dimension. For a positive-dimensional manifold
  source the strict bound follows independently from empty interior.
* `remark_1_2` computes the degree for positive-dimensional sphere factors.
  `remark_1_2_equivariant` allows zero-dimensional spheres as well.
* Proposition 1.1 uses a finite filtration in which the distinct translates of each
  domain are disjoint off the preceding stage. `exists_domainFiltration` constructs one for
  a compact Lie action free off a closed invariant subset with finite-dimensional quotient
  of its complement. With separability, `exists_domainFiltration_of_dimension` gives
  stages `E₀ = A ⊆ ⋯ ⊆ Eₙ₊₁ = X` from `dim ((X ∖ A)/G) ≤ n`. At step `i` the closed
  domain has dimension at most `i` off `A`. Its intersection with `Eᵢ` off `A` and
  the quotient of `Eᵢ ∖ A` each have dimension less than `i`.
* Theorem 1.3 uses a metrizable source with finitely many orbit types outside the closed
  invariant domain. In the global form, each relevant target fixed set is a compact ENR.
  `IsConnBelow n` means it is nonempty and connected through dimension `n − 1`. The
  corresponding quotient stratum outside the domain has dimension at most `n`. The local
  form uses arbitrary ENR fixed sets and finite-dimensional quotient strata, with no
  connectivity bound. Lemma 1.17 and Corollaries 1.1 and 1.2 use these versions. For
  homotopies with both endpoints prescribed, the interval accounts for one dimension.
* In Corollary 1.3 the "only if" direction gives Euclidean neighbourhood retracts as
  fixed sets of all subgroups. For the "if" direction the fixed set of every closed
  subgroup is assumed to be a Euclidean neighbourhood retract. The book assumes this
  only for the isotropy subgroups `H ∈ Iso(X)`.
* Corollary 1.5 uses a smooth finite group action and an orthogonal representation. Zeros
  are obtained by perturbing a map on the free part of the manifold.
* Corollary 1.6 is expressed by the extension conclusions on all closed invariant domains
  containing the initial set. The bound uses the dimension of the whole fixed set, which
  gives the Weyl dimension correction for finite groups. For a positive-dimensional Weyl
  group this is a stronger connectivity requirement. The target fixed sets are compact ENRs.

In Lemma 1.18 a finite group acts smoothly on a compact manifold without
boundary of positive dimension, freely outside a closed invariant set. A
regular sublevel gives the compact free manifold with boundary outside an
arbitrarily small invariant neighbourhood. Its inclusion is smooth.

## Beyond the numbered results

The quotient projection in `theorem_1_1_of_local_sections` restricts to a homeomorphism
from `D₀` onto a dense open subset of orbit space and `D` is the closure of `D₀`.
`lemma_1_15_normalizer` gives the extension in terms of the normalizer action.
`lemma_1_10_sum` computes the degree over a connected compact set as a sum of integers.

The proof of Theorem 1.3 works with a finite closed cover of each quotient stratum by
sections. In dimension at most `n`, `TopComb.exists_finite_closed_sections` needs only
`n + 1` sets. Closing the sections in the source and adjoining their translates allows
one to use ordinary extension into the corresponding fixed sets.

For a finite group, `exists_extension_on_union_fixed` extends the map on `A` over
`A ∪ B` using a bound on `dim (B ∩ Xᴴ)` for each subgroup `H`. The fixed sets in
`A` may have larger dimension. In Chapter 2 this allows the map to take sphere
values on the frontiers of all the slices in a finite cover.

`corollary_1_1_closed_times` permits a closed set of prescribed times.
`corollary_1_2_of_isGENR` applies to arbitrary compact groups. Fixed sets of a G-ENR are
themselves ENRs for the Weyl action in `IsGENR.isGENR_fixedSubMulAction`. The criterion
`isGENR_iff_finite_orbitTypes_fixed` combines finite orbit type and the fixed-set condition.
`corollary_1_4_prescribed_zeros` realizes a prescribed closed invariant zero set in the
stated dimension range.

## Not formalized

Beyond the cases above, the frontier bounds and Theorem 1.1 require small separators
without separability and control of invariant boundaries for general finite orbit type.
For Lemma 1.5 the product lower bound is open for general finite-dimensional quotients
of dimension at least two. The same bound for quotient strata would give Lemma 1.6
for separable metrizable spaces. Corollary 1.6 requires a Weyl group bound. Theorems 1.2
and 1.3 for general metric targets require extension results beyond ENRs. Lemma 1.18
requires a finite invariant triangulation of the compact free complement.
The precise extendable-pair definitions on pp. 28–29
and the cyclic example on p. 28 are omitted. The example refers to Chapter 3.
