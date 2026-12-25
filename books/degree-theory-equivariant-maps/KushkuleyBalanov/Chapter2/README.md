# Chapter 2. Degree theory for equivariant maps of manifolds

## Results

| Pages | Statements | Lean |
| --- | --- | --- |
| 32 | Degree of a cylinder extension, up to one orientation sign | [Section1](Section1.lean), `lemma_2_1` |
| 32, 36, 38 | Theorems 2.1 and 2.1′ and Corollaries 2.1, 2.2 and 2.8 for locally and globally connected fixed sets | [PrintedForm](PrintedForm.lean), `theorem_2_1_connected`, `theorem_2_1_prime_connected`, `corollary_2_1_connected`, `corollary_2_2_connected`, `corollary_2_8_connected` |
| 39 | Compact Lie groups with a torus that lies in no stabilizer, and the action of `O(3)` on `S²` | [MaximalTorusComparison](MaximalTorusComparison.lean), `corollary_2_9_torus`, `corollary_2_9_lieRank`, `exists_degree_ne_of_transitive` |
| 32–35 | Theorems 2.1 and 2.1′ and Lemma 2.2 for finite groups with multiple orbit types | [Mixed](Mixed.lean), [MixedPartition](MixedPartition.lean), [OrbitModulus](OrbitModulus.lean), `theorem_2_1_mixed`, `theorem_2_1_prime_mixed`, `lemma_2_2_mixed` |
| 32, 36, 38 | Rank conditions for representation spheres | [Orthogonal](Orthogonal.lean), `theorem_2_1_orthogonal`, `corollary_2_1_orthogonal`, `corollary_2_2_orthogonal`, `corollary_2_8_orthogonal` |
| 32 | Theorems 2.1 and 2.1′ for topological actions with free complement | [Topological](Topological.lean), `theorem_2_1_topological`, `theorem_2_1_prime_topological` |
| 32–35 | Counting compact pieces permuted by the group, with arbitrary isotropy | [OrbitPieces](OrbitPieces.lean), `theorem_2_1_prime_of_partition_homeomorph`, `theorem_2_1_prime_of_partition`, `theorem_2_1_of_partition` |
| 33–35 | Extension into the closed ball with a compact set of representatives for the zero orbits | [FreePartition](FreePartition.lean), [Topological](Topological.lean), `lemma_2_2_topological` |
| 32–35 | Smooth action and orthogonal target, with finitely many free zeros | [Section1](Section1.lean), [Extension](Extension.lean), `theorem_2_1_prime`, `theorem_2_1`, `lemma_2_2` |
| 36 | Self-maps of spheres and the congruence modulo a prime for p-groups | [MixedApplications](MixedApplications.lean), `corollary_2_1_mixed`, `corollary_2_2` |
| 36 | Degree of a sphere self-map compared with the identity, free complement | [Reverse](Reverse.lean), `corollary_2_1`, `corollary_2_1_free` |
| 36–37 | Equality of degrees for torus actions with finitely many stabilizers off the homotopy set | [TorusComparison](TorusComparison.lean), `corollary_2_3` |
| 37 | Free complement, finite group and infinite compact Lie group | [Topological](Topological.lean), `corollary_2_4_topological`, [Section2](Section2.lean), `corollary_2_4` |
| 37 | Comparison modulo the size of a principal orbit, including the degree of an invariant map | [Principal](Principal.lean), [PrincipalTopological](PrincipalTopological.lean), `dim_nonprincipal`, `corollary_2_5_topological`, `corollary_2_6_topological` |
| 38 | Coprimality of the degree of a map from the sphere with the gcd of orbit sizes | [MixedApplications](MixedApplications.lean), `isCoprime_degree_of_fixed`, `corollary_2_8` |
| 38 | Maps from a sphere to a free manifold, and the case of a freely acting subgroup | [Reverse](Reverse.lean), `corollary_2_7_dimension`, `corollary_2_7`, `corollary_2_8_of_free_subgroup` |
| 39 | Comparison via all finite subgroups of an abstract group | [SubgroupComparison](SubgroupComparison.lean), `corollary_2_9_of_no_torsion`, `corollary_2_9_countable_conjugacy`, `corollary_2_9_of_embedding` |
| 39–40 | Large finite subgroups of infinite compact Lie groups, algebraic actions of the additive group of p-adic integers on spheres | [Subgroups](Subgroups.lean), `lemma_2_3`, `lemma_2_4` |
| 39 | Circle reflection and two equivariant maps of degrees one and zero | [Reflection](Reflection.lean), `example_2_1`, `example_2_1_not_congruent` |
| 40 | A variant of Example 2.2: translation on the compactified line, with a p-adic subgroup | [Translation](Translation.lean), `example_2_2` |
| 40–41 | Free cyclic actions and degrees of power maps on the two-torus | [Torus](Torus.lean), `example_2_3`, `example_2_3_not_congruent` |

## Definitions

The topological statements use actions by homeomorphisms on a closed connected oriented
topological manifold of dimension `n ≥ 1` and on the unit sphere in a real inner product
space of dimension `n + 1`. Each group element acts continuously. The action on the sphere
extends along rays by `TopComb.EquivHopf.radialHomeomorph`. The degree uses
`TauCeti.HomologicalOrientation`.

The homotopy on the invariant subset has the specified endpoints and satisfies equivariance
at every time. The smooth version packages this as `EquivariantlyHomotopicOn`.
`nonfreeSet` consists of points fixed by some nonidentity element.

`orbitTypesOff G N` consists of the conjugacy classes of stabilizers of points outside
`N`. The comparison modulus `orbitModulus G N` is the gcd of their indices. When
`N` is the whole space, the empty gcd is zero and congruence means equality.
For a nonempty free complement the gcd is the group order. An equivariant map taking
one complement into another makes the target gcd divide the source gcd.
In Corollary 2.9 the modulus `TopComb.finiteSubgroupModulus G` is the least common
multiple of the orders of all finite subgroups, equal to zero for unbounded orders.

## Differences from the book

* Theorem 2.1 in `PrintedForm` has the condition of the book: `ConnectedUpToDim H M S` says that
  `Sᴴ` is locally and globally `k`-connected for every `k < dim Mᴴ`. The extension over the cylinder
  is prescribed on the frontiers of slices, so that no higher connectivity is used.
* For the other mixed-orbit results fix upper bounds `n(H)` for the covering dimensions
  of `Mᴴ`. At each stabilizer outside the closed invariant set `N`, the target fixed
  set must be a Euclidean neighbourhood retract, nonempty and connected through
  dimension `n(H) − 1`. This works for a representation sphere if the fixed subspace
  has rank greater than `n(H)`. For a self-map of a representation sphere these bounds
  are automatic. The comparison uses no separate concordance hypothesis.
* The free-complement comparison allows arbitrary invariant `N`. The mixed version
  `theorem_2_1_mixed_of_dvd_index` also allows nonclosed `N` if the target condition
  holds wherever the orbit size is divisible by the modulus. The complementary locus
  is closed and contained in `N`, so the homotopy restricts to it. This gives
  `corollary_2_1_orthogonal` without a closedness assumption.
* `lemma_2_1` allows any vector-valued extension with the specified endpoints.
  `lemma_2_2_topological` assumes a closed invariant set and gives compact pieces of the
  zero set. `lemma_2_2` requires a smooth action and an orthogonal representation and
  gives finitely many zeros.
* In `corollary_2_3` the action on the source is continuous and has only finitely many
  distinct stabilizers outside the prescribed set. The torus is a finite product of
  circles. For positive rank one can choose a prime-order subgroup acting freely outside
  that set. This argument needs no connectivity hypothesis for the sphere's fixed sets.
* In Corollary 2.2 the p-group action can have a kernel. For Corollary 2.5 every
  stabilizer in the source fixes the whole target sphere. Newman's theorem and the
  dimension estimate for closed sets of empty interior give `dim_nonprincipal` for
  topological actions. The principal stabilizer is the kernel, so the modulus in
  Corollaries 2.5 and 2.6 is the order of the effective quotient.
* `corollary_2_7_dimension` assumes a nontrivial compact Lie group and only requires
  freeness on the target manifold. In equal positive dimensions `corollary_2_7` gives
  coprimality with the finite group order, or degree `±1` for an infinite compact Lie
  group. `corollary_2_8_of_free_subgroup` assumes a nontrivial subgroup acts freely.
* Corollary 2.8 has the fixed-set conditions for extension from the manifold and for
  self-map comparison on the sphere as hypotheses. The latter hold automatically for
  representation spheres. Composition with an equivariant map in the reverse
  direction gives a multiplicative inverse for the degree modulo the gcd.
* In Corollary 2.9 it suffices that every nonidentity finite-order element acts
  without fixed points outside the homotopy set. This holds on the principal orbits
  of a faithful action when finite-order elements have countable conjugacy classes,
  in particular for abelian groups. An algebraic embedding of an infinite compact Lie
  group gives equality in the absence of torsion in stabilizers off the homotopy set.
* Lemma 2.3 is formalized for infinite compact Lie groups only. The printed
  hypothesis is a compact group that is not totally disconnected. The compact Lie
  case is the one named in the book's parenthetical and the one used for
  Corollary 2.4. Compactness and failure of total disconnectedness alone do not
  imply the conclusion about finite subgroups (see `TopComb.rationalDual` below).
  `lemma_2_4` concerns an algebraic embedding for positive-dimensional spheres.
* Example 2.2 is formalized as a variant. The action is translation in logarithmic
  coordinates on the one-point compactification of the real line, with one fixed
  point, and the two equivariant maps are the identity and a constant map, of
  degrees 1 and 0. The printed example acts on two arcs with two fixed points and
  uses maps of degrees 1 and −1. Both versions give equivariant maps that agree on
  the nonprincipal set and have different degrees. The p-adic action has a
  discontinuous orbit map.

## Beyond the numbered results

`degree_modEq_one_pGroup` applies to a representation of a finite p-group with no
nonzero vector fixed by the whole group. Every equivariant self-map of its unit
sphere has degree one modulo `p`, even when individual nonidentity elements have
fixed points on the sphere.

For faithful actions of a group with finite subgroups of unbounded order,
`corollary_2_6_eq_zero_of_unbounded` gives degree zero for every invariant map to
the sphere. More generally, `corollary_2_5_eq_of_unbounded` gives equality of
degrees of equivariant maps if every element of finite order fixing a point in
the source acts trivially on the sphere.

For `lemma_2_2_mixed` a finite slice cover of the cylinder has small frontiers on
every fixed set at once. Prescribing sphere values there keeps the zeros of the
ball extension away from all the frontiers. The first slice orbit containing a
zero determines a unique family and coset. This works for arbitrary compact
metrizable sources in `exists_ball_map_mixed_partition`. On a manifold cylinder
the bound on each fixed set increases by one, exactly the dimension lost on
passing to the frontiers.

The proof of `lemma_2_2_topological` covers the free part outside a neighbourhood of the
prescribed data by translates of finitely many coordinate balls. Each ball has disjoint
translates. The union of their frontiers has dimension at most `n`. Corollary 1.4 extends
the sphere-valued data to these frontiers. Extending into the closed ball then leaves all
zeros away from the frontiers, so the first covering ball gives a locally constant choice
on the zero set.

Suppose the zeros of an equivariant cylinder extension are partitioned by compact pieces
indexed by the cosets of subgroups `Hᵢ`, with the piece at `gHᵢ` a translate of the one at
`Hᵢ`. The difference of degrees is an integer combination of the indices `[G : Hᵢ]`.
This counting argument also applies if each piece contains infinitely many zeros.

`TopComb.rationalDual` is the compact group of characters of the discrete additive rationals
into the circle with the topology of pointwise convergence. It contains a nonconstant path
and every finite subgroup is trivial, since `χ(q) = χ(q/n)ⁿ` for every positive integer `n`.

For every coprime pair of positive integers `p, q`, `example_2_3` gives a free cyclic
action of order `pq` on the torus and equivariant maps of degree `(rp + 1)(zq + 1)` for
arbitrary integers `r, z`. This degree is congruent to one modulo `pq` exactly when `p ∣ z`
and `q ∣ r`. Taking `r = z = 1` and `p, q > 1` illustrates the role of the sphere target.

## Not formalized

Corollary 2.9 for infinite compact Lie groups is proved if some torus lies in no stabilizer outside
the homotopy set. For `O(3)` acting on `S²` the identity and the antipodal map are equivariant and
have degrees 1 and −1, so that a condition on the stabilizers is needed. A congruence for general
stabilizers is not included. Compactness and failure of total disconnectedness alone do not ensure
unbounded finite subgroup orders.
