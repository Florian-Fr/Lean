# Anti-Vietoris–Rips metric thickenings and Borsuk graphs

Henry Adams, Alex Elchesen, Sucharita Mallick, Michael Moy, *Anti-Vietoris–Rips metric thickenings
and Borsuk graphs*, preprint (2025).

Source: arXiv:2503.08862 — https://arxiv.org/abs/2503.08862

Formalized in this collection; the authors of the paper were not involved.

The anti-Vietoris–Rips metric thickening of a metric space X at scale r is the space of all finitely
supported probability measures on X whose atoms have pairwise distances at least r, with an optimal
transport metric. For the sphere of dimension n with angular distances and for scales in (2π/3, π]
it is homotopy equivalent to the real projective space of dimension n. For a compact manifold of
dimension n its covering dimension is at most (n + 1)p − 1, where p is the packing number at scale
r. For the sphere at scale 2π/3 the homology and cohomology vanish in degrees 2n + 2 and higher. For
k > n and r < π there is no graph homomorphism from the Borsuk graph of the k-sphere at scale r to
the Borsuk graph of the n-sphere at a scale larger than 2π/3. The results of the abstract: Theorems
5.1, 6.1, 7.1 and 10.3 and Corollary 6.2, with the statements on large scales and on scale 0.
Further Lemma 4.3, Proposition 5.2, Lemmas 5.3 and 5.5, and the statements on chromatic numbers for
scales close to π.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 5.1 | `TopComb.AntiVietorisRips.sphereHomotopyEquiv` | proved | For 2π/3 < r ≤ π the thickening of the n-sphere is homotopy equivalent to the real projective space of dimension n. |
| Theorem 5.1, homotopy inverse | `TopComb.AntiVietorisRips.weights_sphereHomotopyEquiv_symm` | proved | The homotopy inverse sends the class of a point x to the measure with weight 1/2 at x and at −x. |
| Theorem 5.1, change of the scale | `TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv` | proved | For 2π/3 < s ≤ r ≤ π the inclusion of the thickening at scale r into the thickening at scale s is a homotopy equivalence. |
| Proposition 5.2 | `TopComb.AntiVietorisRips.TwoAtoms.isEmbedding_core` | proved | The map that sends the class of x to the measure with weight 1/2 at x and at −x is an embedding of projective space, for scales in [π/2, π]. |
| Lemma 5.5 | `TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three` | proved | In the thickening of the n-sphere at scale 2π/3, the measures whose number of atoms is not three form a space that is homotopy equivalent to projective space. |
| Sections 1 and 5, large scales | `TopComb.AntiVietorisRips.sphereIsometryEquiv` | proved | For r > π the thickening of the n-sphere is isometric to the n-sphere. |
| Section 4, large scales | `TopComb.AntiVietorisRips.Thickening.isometryEquivOfForallDistLt` | proved | If all distances in X are less than r, then the thickening is isometric to X. |
| Section 1, scale 0 | `TopComb.AntiVietorisRips.contractibleSpace_sphere` | proved | The thickening of the n-sphere at scale 0 is contractible. |
| Section 4, scale 0 | `TopComb.AntiVietorisRips.Thickening.contractibleSpace_of_nonpos` | proved | The thickening of every nonempty metric space at scale 0 is contractible. |
| Lemma 4.3 | `TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos` | proved | For r > 0 the thickening of a compact metric space is compact. |
| Theorem 6.1 | `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace` | proved | For a compact manifold of dimension n with a metric that induces its topology, the covering dimension of the thickening at scale r > 0 is at most (n + 1)p − 1, where p is the packing number. |
| Theorem 6.1, compact metric spaces | `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening` | proved | The same bound for every compact metric space of covering dimension at most n. |
| Corollary 6.2 | `TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace` | proved | The Čech cohomology of the thickening of such a manifold vanishes in all degrees k ≥ (n + 1)p, for coefficients in every module. |
| Theorem 7.1, homology | `TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three` | proved | For n ≥ 1 the singular homology of the thickening of the n-sphere at scale 2π/3 vanishes in all degrees k ≥ 2n + 2, for coefficients in every module. |
| Theorem 7.1, cohomology | `TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing` | proved | For n ≥ 1 the singular cohomology of this thickening vanishes in all degrees k ≥ 2n + 2, for coefficients in every module over a principal ideal domain. |
| Theorem 7.1, cohomology over other rings | `TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three` | proved | The same over every commutative ring for which all modules have projective dimension at most one. |
| Theorem 7.1, Čech cohomology | `TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three` | proved | The Čech cohomology of this thickening vanishes in the same degrees, for coefficients in every module. |
| Section 7, dimension | `TopComb.AntiVietorisRips.coveringDim_two_pi_div_three` | proved | For n ≥ 1 the covering dimension of the thickening of the n-sphere at scale 2π/3 is exactly 2n + 1. |
| Section 7, removal of the centers | `TopComb.AntiVietorisRips.complCentersHomotopyEquiv` | proved | The thickening at scale 2π/3 without the measures with three equal weights is homotopy equivalent to projective space. |
| Section 7, degree 2n + 1 | `TopComb.AntiVietorisRips.projective_singularHomology_two_pi_div_three` | proved | For n ≥ 1 the homology of this thickening in degree 2n + 1 is projective, for projective coefficients over a ring for which all modules have projective dimension at most one. |
| Theorem 10.3 | `TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt` | proved | For k > n, r < π and α > 2π/3 there is no graph homomorphism from the Borsuk graph of the k-sphere at scale r to the Borsuk graph of the n-sphere at scale α. |
| Theorem 10.3, larger range | `TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt` | proved | The same for all α > π/2. |
| Theorem 10.3, scale π/2 | `TopComb.AntiVietorisRips.exists_forall_nonempty_hom_iff` | proved | For n < k ≤ 2n and r < π close to π such a graph homomorphism exists if and only if α ≤ π/2. |
| Section 9, lower bound | `TopComb.AntiVietorisRips.add_two_le_chromaticNumber` | proved | For r < π the chromatic number of the Borsuk graph of the n-sphere at scale r is at least n + 2. |
| Lemma 9.2, scales close to π | `TopComb.AntiVietorisRips.exists_chromaticNumber_eq` | proved-weaker | For r < π close to π the chromatic number is n + 2. |
| Section 9, circular chromatic number | `TopComb.AntiVietorisRips.four_le_circularChromaticNumber` | proved | For k ≥ 2 and 0 < r < π the circular chromatic number of the Borsuk graph of the k-sphere at scale r is at least 4. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AntiVietorisRips.sphereHomotopyEquiv` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.weights_sphereHomotopyEquiv_symm` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.TwoAtoms.isEmbedding_core` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoAtoms.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.sphereIsometryEquiv` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.Thickening.isometryEquivOfForallDistLt` | [Lean file](../../lib/TopComb/AntiVietorisRips/Basic.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.contractibleSpace_sphere` | [Lean file](../../lib/TopComb/AntiVietorisRips/Sphere.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.Thickening.contractibleSpace_of_nonpos` | [Lean file](../../lib/TopComb/AntiVietorisRips/Basic.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos` | [Lean file](../../lib/TopComb/AntiVietorisRips/Strata.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace` | [Lean file](../../lib/TopComb/AntiVietorisRips/CoveringDimension.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening` | [Lean file](../../lib/TopComb/AntiVietorisRips/CoveringDimension.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace` | [Lean file](../../lib/TopComb/AntiVietorisRips/CoveringDimension.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoThirdsHomology.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoThirdsHomology.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoThirdsHomology.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/Triangles.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.coveringDim_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/Triangles.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.complCentersHomotopyEquiv` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoThirds.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.projective_singularHomology_two_pi_div_three` | [Lean file](../../lib/TopComb/AntiVietorisRips/TwoThirdsHomology.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.exists_forall_nonempty_hom_iff` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.add_two_le_chromaticNumber` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.exists_chromaticNumber_eq` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |
| `TopComb.AntiVietorisRips.four_le_circularChromaticNumber` | [Lean file](../../lib/TopComb/AntiVietorisRips/BorsukGraph.lean) | [Audit](../../lib/Audit/AntiVietorisRips.lean) |

## Differences from the paper

Theorem 10.3 is proved for the larger range α > π/2, and the printed range is a special case. The
formal proof applies the Borsuk–Ulam theorem to a continuous odd map that is made from the graph
homomorphism with a partition of unity. The paper uses the fundamental groups of the thickenings and
Theorem 5.1.

The range α > π/2 cannot be extended for n < k ≤ 2n: for α = π/2 there are graph homomorphisms for r
close to π.

In Theorem 7.1 homology with coefficients in every module over a ring is covered. The formal proof
uses the pair of the thickening and the complement of the compact set of measures with three equal
weights, and the local homology of the open set of measures with three atoms, which is a manifold of
dimension 2n + 1. The paper uses a Mayer–Vietoris sequence.

Theorem 6.1 is proved for all compact metric spaces of covering dimension at most n. For a manifold
the metric does not have to be Riemannian. The proof uses maps from products of compact sets with
finite fibers.

The thickenings have the Wasserstein metric of exponent 1.


## Not formalized

- Definition 8.1, Lemma 8.2 and Proposition 8.3 on total anti-Vietoris–Rips complexes and
  thickenings.
- The explicit bound for the scale in Lemma 9.2, and Lemma 9.4 on the relation between the chromatic
  number and the circular chromatic number.
- The description of the thickening of the sphere at scale π as a mapping cylinder in Section 10,
  the fiber bundles in Section 5.2, and the examples in Section 6.
- The appendix on continuity of induced maps, and the open questions in Section 11.

## Sources consulted

- arXiv:2503.08862v2 (full text)
