# Vietoris complexes and their metric thickenings are homotopy equivalent

**Resolves a conjecture of Adamaszek, Adams and Frick and a question of Adams, Frick and Virk.**

This package contains new results. They have not been published in a journal or on the arXiv.

Let `X` be a metric space and `r > 0`. The Vietoris–Rips complex of `X` at scale `r` is the
simplicial complex whose simplices are the nonempty finite sets of points of diameter less than `r`.
A point of its realization is a convex combination of points of `X`, and it can be read as a
probability measure with finite support. The set of these measures with the 1-Wasserstein metric is
the *Vietoris–Rips metric thickening* of M. Adamaszek, H. Adams and F. Frick
([arXiv:1706.04876](https://arxiv.org/abs/1706.04876)). The natural bijection from the complex to
the thickening is continuous, and its inverse is not continuous if `X` has a point that is not
isolated.

This package proves for every metric space `X` and every scale:

1. the natural bijection from the complex to the thickening is a homotopy equivalence;
2. the thickening is an absolute neighborhood retract: if it is embedded as a closed subset of a
   metrizable space, then it is a retract of a neighborhood;
3. every point of the thickening has arbitrarily small open neighborhoods that contract to the point
   within themselves, by a homotopy that fixes the point.

The same is proved for Čech complexes, also with centers in a larger space, and in general for the
Vietoris complex of an open cover of `X`: its simplices are the nonempty finite subsets of the
members of the cover. The diameters of the members need not be bounded. There is no condition on
`X`, such as separability, completeness or finite dimension.

The question whether the two spaces are homotopy equivalent goes back to the paper of Adamaszek,
Adams and Frick. H. Adams, F. Frick and Ž. Virk
([arXiv:2206.08812](https://arxiv.org/abs/2206.08812)) proved that the homotopy groups agree if `X`
is separable. P. Gillespie ([arXiv:2303.01019](https://arxiv.org/abs/2303.01019)) proved that the
natural bijection is a weak homotopy equivalence for all metric spaces. H. Adams, A. Karassev and Ž.
Virk ([arXiv:2512.23108](https://arxiv.org/abs/2512.23108)) proved that it is a homotopy equivalence
if `X` is a finite-dimensional Polish space, and that the thickening is then an absolute
neighborhood retract. The local contractibility of the thickenings is proved in arXiv:2206.08812,
and arXiv:2512.23108 has the third property for compact `X`. These papers assume that the members of
the cover have uniformly bounded diameters, and they ask for the general statements.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code of the three theorems is in the
library, in [`lib/TopComb/MetricThickening/Vietoris/`](../../lib/TopComb/MetricThickening/Vietoris)
(namespace `TopComb`). The package [`papers/1706.04876`](../../papers/1706.04876/README.md) has the
reconstruction theorem and another proof of the homotopy equivalence for uniformly bounded covers
(namespace `MetricReconstruction`). This package collects the results.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Homotopy equivalence for Vietoris complexes of open covers | `TopComb.HasOpenFaces.exists_homotopyEquiv` | [`HomotopyEquivalence.lean`](../../lib/TopComb/MetricThickening/Vietoris/HomotopyEquivalence.lean) |
| The thickening of such a complex is an absolute neighborhood retract | `TopComb.HasOpenFaces.isANR_complexThickening` | [`VietorisRetract.lean`](../../lib/TopComb/MetricThickening/Vietoris/VietorisRetract.lean) |
| Contractible neighborhoods in the thickening of such a complex | `TopComb.HasOpenFaces.exists_contractible_nhds` | [`Contractible.lean`](../../lib/TopComb/MetricThickening/Vietoris/Contractible.lean) |
| Small homotopies: the identity of the thickening factors through the complex up to a homotopy whose paths lie in the members of a given open cover | `TopComb.HasOpenFaces.exists_small_homotopy` | [`SmallHomotopy.lean`](../../lib/TopComb/MetricThickening/Vietoris/SmallHomotopy.lean) |
| The three theorems in the language of open covers | `TopComb.exists_homotopyEquiv_vietorisComplex`, `TopComb.isANR_vietorisComplex`, `TopComb.exists_contractible_nhds_vietorisComplex` | [`Complexes.lean`](../../lib/TopComb/MetricThickening/Vietoris/Complexes.lean) |
| The three theorems for Vietoris–Rips complexes | `TopComb.exists_homotopyEquiv_vietorisRipsLtComplex`, `TopComb.isANR_vietorisRipsLtComplex`, `TopComb.exists_contractible_nhds_vietorisRipsLtComplex` | [`Complexes.lean`](../../lib/TopComb/MetricThickening/Vietoris/Complexes.lean) |
| The three theorems for Čech complexes | `TopComb.exists_homotopyEquiv_cechLtComplex`, `TopComb.isANR_cechLtComplex`, `TopComb.exists_contractible_nhds_cechLtComplex` | [`Complexes.lean`](../../lib/TopComb/MetricThickening/Vietoris/Complexes.lean) |
| The three theorems for Čech complexes with centers in a larger space | `TopComb.exists_homotopyEquiv_ambientCechComplex`, `TopComb.isANR_ambientCechComplex`, `TopComb.exists_contractible_nhds_ambientCechComplex` | [`Complexes.lean`](../../lib/TopComb/MetricThickening/Vietoris/Complexes.lean) |
| Reconstruction of closed Riemannian manifolds | `MetricReconstruction.rips_metric_reconstruction_Ioc` | [`OpenReconstruction.lean`](../../papers/1706.04876/MetricReconstruction/OpenReconstruction.lean) |

The second proof of the homotopy equivalence for uniformly bounded covers, with its steps:

| Result | Lean | File |
| --- | --- | --- |
| Homotopy equivalence for uniformly bounded open covers | `MetricReconstruction.toThickening_homotopyEquiv_of_open_face_enlargements` | [`OpenGeneralHomotopyEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| The case of Vietoris–Rips complexes | `MetricReconstruction.toThickening_openRips_homotopyEquiv` | [`OpenGeneralHomotopyEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| The case of Čech complexes | `MetricReconstruction.toThickening_openCech_homotopyEquiv` | [`OpenGeneralHomotopyEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| The thickening has the homotopy type of a CW complex | `MetricReconstruction.cwType_thickening_of_open_face_enlargements` | [`OpenGeneralHomotopyEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| A good open cover of the thickening | `MetricReconstruction.exists_goodCover_thickening_of_open_face_enlargements` | [`OpenGeneralHomotopyEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| Weak homotopy equivalence (Gillespie) | `MetricReconstruction.toThickening_isWeakHomotopyEquivalence_of_open_face_cover` | [`OpenCoverWeakEquivalence.lean`](../../papers/1706.04876/MetricReconstruction/OpenCoverWeakEquivalence.lean) |

## The proofs

**Homotopy equivalence.** The homotopy inverse is given by a formula. For every `n ≥ 1` take a
locally finite partition of unity of `X` whose functions are positive only on sets of diameter at
most `2⁻ⁿ`. For a measure `ν` and a scale `n`, keep the functions with the largest integrals against
`ν`. The scale `n` acts on `ν` if every nonempty finite set of points at which the sum of these
functions is positive is a simplex, and if the mass that is lost is less than `2⁻ⁿ⁻¹`. For every `ν`
all large `n` act. Since the lost masses have a convergent sum, the scales that act on `ν` keep a
common part of it. The kept parts at the different scales are combined with a locally finite family
of functions on the thickening, whose maximum is one at every point. The result is a point `G(ν)` of
the complex, which depends continuously on `ν` for the weak topology, and a measure `R(ν)` with
support in the support of `ν` such that the supports of `R(ν)` and `G(ν)` lie in a common simplex.
The segments from `ν` to `R(ν)` and from `R(ν)` to `G(ν)` are the homotopy. For the other
composition the same segments are taken in the complex.

**Absolute neighborhood retract.** Let `f` be a continuous map from a closed subset `A` of a
metrizable space `Z` to the thickening. By J. Dugundji's extension theorem (*An extension of
Tietze's theorem*, Pacific J. Math. 1 (1951), 353–367) it extends to a map `F` from `Z` to the space
of all finitely supported probability measures. The construction of `G` applies to `F(z)` for `z` in
a neighborhood of `A` and outside of `A`. If only small scales are used near `A`, then `G(F(z))` is
close to `F(z)`, and together with `f` it is a continuous extension of `f` to the neighborhood with
values in the thickening. The distance is controlled with the weight `1 + d(x, x₀)`, since the
simplices can have arbitrarily large diameters.

**Contractible neighborhoods.** The neighborhood of a measure `μ` consists of the measures that have
almost the same mass as `μ` near every point of the support of `μ`, and little weighted mass
elsewhere. It is convex. A measure in it is first moved to the part of it near the support of `μ`,
and then to `μ` along a segment.

**The second proof for uniformly bounded covers.** The thickening is covered by open sets, all of
whose finite nonempty intersections are contractible. A member of the cover consists of the measures
that have less than a certain mass outside a finite union of sets of an open basis of `X`. By the
nerve theorem the thickening has the homotopy type of a CW complex. The natural bijection is a weak
homotopy equivalence by Gillespie's theorem, which is proved here as well, and Whitehead's theorem
finishes the proof.

**Reconstruction.** The reconstruction theorem combines the homotopy equivalence with the theorem of
J. Latschev (*Vietoris–Rips complexes of metric spaces near a closed Riemannian manifold*, Arch.
Math. 77 (2001), 522–528), which is proved in the package too. It is Conjecture 6.9 of
arXiv:1706.04876. Corollary 3.5 of arXiv:2512.23108 states it for finite-dimensional Polish spaces.

## Not formalized

* The statement that the filtrations by the Vietoris–Rips complexes and by the metric thickenings
  are 0-homotopy interleaved in the sense of A. J. Blumberg and M. Lesnick. The homotopy equivalence
  at every scale is formalized.

## Notes on the statements

* The statements give a homotopy equivalence whose underlying map is the natural bijection
  `toThickening`. The complex has the weak topology.
* In the general form, `K` is a simplicial complex with vertex set `X` such that every simplex lies
  in an open set all of whose nonempty finite subsets are simplices (`TopComb.HasOpenFaces`). These
  complexes are exactly the Vietoris complexes of open covers
  (`TopComb.hasOpenFaces_iff_exists_vietorisComplex`).
* A metrizable space `Y` is an absolute neighborhood retract (`TopComb.IsANR`) if the image of every
  closed embedding of `Y` in a metrizable space is a retract of a neighborhood. The metrizable
  spaces may lie in any universe. The proof gives the extension property for maps from closed
  subsets of metrizable spaces, and the two properties are equivalent (`TopComb.isANR_iff_isANE`).
* The space `X` may be empty. Then the complex and the thickening are empty.
* The Čech complex is the nerve of the balls of radius `r` with centers in `X`: a finite set is a
  simplex if it lies in an open ball of radius `r` around a point of `X`. For centers in a larger
  space `Z` the inclusion can be any continuous map from `X` to `Z`.
* The conditions on diameters and balls are strict. For the condition `diam ≤ r` the analogous
  statement does not hold in general (Remark 3.3 of arXiv:1706.04876).
* In the reconstruction theorem the manifold is compact, without boundary and of class `C^∞`. The
  distance between the metric space and the manifold is the Gromov–Hausdorff distance, defined with
  correspondences.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules of the results through Lean's kernel,
in the library and in the package of arXiv:1706.04876. The
package of arXiv:1706.04876 has its own script, which replays all its modules.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
