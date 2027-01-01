# Persistent cohomology operations and Gromov–Hausdorff estimates

Anibal M. Medina-Mardones, Ling Zhou, *Persistent cohomology operations and Gromov–Hausdorff
estimates*, preprint (2025).

Source: arXiv:2503.17130 — https://arxiv.org/abs/2503.17130

Formalized in this collection; the authors of the paper were not involved.

A linear cohomology operation, such as a Steenrod square, has an image and a kernel at every scale
of a Vietoris–Rips filtration. These form persistence modules. The paper decomposes them for wedges
and products of metric spaces, shows that their interleaving distance is at most twice the
Gromov–Hausdorff distance, and uses the first Steenrod square to separate real projective space from
a wedge of spheres where persistent homology does not. All four main theorems are formalized. The
product formula of Theorem B is proved with a finite-type hypothesis on one factor at each scale;
without it the formula fails for two countably infinite metric spaces. Theorems A, B, C and D, the
decompositions of Section 3.5, the stability results of Section 3.6, the numerical estimates of
Section 5.1 and the bound π/6 for the Gromov–Hausdorff distance.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem C | `TopComb.OperationStability.Operation.image_stability` | proved | For every linear cohomology operation over a field, the image modules of the open Vietoris–Rips filtrations of two metric spaces have interleaving distance at most twice the Gromov–Hausdorff distance. |
| Section 3.6, kernels | `TopComb.OperationStability.Operation.kernel_stability` | proved | The same bound for the kernel modules. |
| Section 3.6, homotopy interleavings | `TopComb.OperationStability.Operation.homotopy_stability` | proved | The interleaving distances of the image modules and of the kernel modules are at most the homotopy interleaving distance of the filtered spaces. |
| Section 3.6, weak equivalence | `TopComb.OperationStability.Operation.weak_equivalence` | proved | Filtered spaces that are related by weak equivalences at every scale have isomorphic image modules and isomorphic kernel modules. |
| Section 3, image modules | `TopComb.OperationStability.Operation.image_obj` | proved | On spaces with a CW structure the image module consists of the images of the given operation. |
| Section 3, kernel modules | `TopComb.OperationStability.Operation.kernel_obj` | proved | On spaces with a CW structure the kernel module consists of the kernels of the given operation. |
| Extension of the operation | `TopComb.OperationStability.Operation.extend_eq` | proved | An operation that is given on spaces with a CW structure extends to all spaces, and the extension agrees with it on spaces with a CW structure. |
| Extension of the operation, naturality | `TopComb.OperationStability.Operation.extend_natural` | proved | The extended operation is natural for all continuous maps. |
| Vietoris–Rips complexes | `TopComb.OperationStability.mem_strictRips` | proved | The simplices at scale r are the nonempty finite sets of diameter less than r. |
| Interleavings from correspondences | `TopComb.OperationStability.openRips_le` | proved | For every homotopy invariant functor the interleaving distance of the values on two open Vietoris–Rips filtrations is at most twice the Gromov–Hausdorff distance. |
| Theorem A | `TopComb.RipsOperations.image_wedge` | proved | For pointed metric spaces X and Y and a realization of their wedge with the gluing metric, the image module of a linear cohomology operation on the wedge is isomorphic to the direct sum of the image modules of X and Y, compatibly with all changes of scale. |
| Section 3.5.2, kernels | `TopComb.RipsOperations.kernel_wedge` | proved | The same decomposition for the kernel modules. |
| Section 3.5.2, gluing metric | `TopComb.RipsOperations.Glue.wedge` | proved | Every two pointed metric spaces have a wedge with the gluing metric. |
| Theorem B, finite type | `TopComb.RipsOperations.TotalOperation.image_product` | proved-weaker | For a total operation whose component in each degree is the identity plus terms of higher degree, the image module of the product with the maximum metric is isomorphic to the tensor product of the image modules of the factors, if the Vietoris–Rips complexes of the first factor have homology of finite type at every scale. |
| Theorem B, a finite factor | `TopComb.RipsOperations.TotalOperation.image_product_of_finite` | proved-weaker | The same if the first factor is a finite metric space. |
| Theorem B, kernels | `TopComb.RipsOperations.TotalOperation.kernel_product` | proved | The kernel module of the product is isomorphic to the tensor product of the kernel modules, for arbitrary metric spaces. |
| Theorem B, two infinite spaces | `TopComb.ProductObstruction.not_image_product` | proved | Over every finite field there are two countably infinite bounded metric spaces for which the image module of the product is not isomorphic to the tensor product of the image modules, for every such total operation and for every family of isomorphisms that commutes with the changes of scale. |
| Theorem B, prime fields | `TopComb.ProductObstruction.prime_counterexample` | proved | The same pair of spaces works for the prime field of every characteristic. |
| Section 3.5.4, comparison with the topological product | `TopComb.RipsOperations.vrCross_bijective` | proved | If the Vietoris–Rips complex of the first factor has homology of finite type, the cross product followed by the projections is an isomorphism from the tensor product of the total cohomology of the two Vietoris–Rips complexes to the total cohomology of the Vietoris–Rips complex of the product. |
| Theorem D (1) | `TopComb.RipsOperations.homology_distance` | proved | For n ≥ 1, the persistent homology modules of real projective space and of the wedge of round spheres of dimensions 1 to n have interleaving distance at most π/5, hence less than π/4, in every degree. |
| Theorem D (2) | `TopComb.RipsOperations.square_distance` | proved | For n ≥ 2 the image modules of the first Steenrod square on degree one have interleaving distance at least π/3. |
| Theorem D | `TopComb.RipsOperations.projective_separation` | proved | Both estimates hold for the explicit spaces: real projective space with twice the angle between lines as metric, and the iterated wedge of round spheres with the arc metric. |
| Introduction, Gromov–Hausdorff distance | `TopComb.RipsOperations.projective_ghDist` | proved | By Theorems C and D the Gromov–Hausdorff distance of the two compact spaces is at least π/6. |
| Introduction, comparison of the bounds | `TopComb.RipsOperations.half_distance_comparison` | proved | The lower bound from persistent homology is at most π/10 in every degree, below the bound π/6 from the Steenrod square. |
| Section 5.2, radii | `TopComb.RipsOperations.round_distance` | proved | The upper estimate of Section 5.2 by (π − ζ(n))/2 for all diagrams with the given transition ranges. |
| Section 5.1, numerical estimates | `TopComb.RipsOperations.matching_cost_lt` | proved | The estimate of Section 5.1.5 (2) for the cost of a matching of bars, in terms of the radii ζ(m) and ζ(n). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OperationStability.Operation.image_stability` | [Lean file](../../lib/TopComb/OperationStability/Stability.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.kernel_stability` | [Lean file](../../lib/TopComb/OperationStability/Stability.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.homotopy_stability` | [Lean file](../../lib/TopComb/OperationStability/Stability.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.weak_equivalence` | [Lean file](../../lib/TopComb/OperationStability/Stability.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.image_obj` | [Lean file](../../lib/TopComb/OperationStability/Modules.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.kernel_obj` | [Lean file](../../lib/TopComb/OperationStability/Modules.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.extend_eq` | [Lean file](../../lib/TopComb/OperationStability/Operation.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.Operation.extend_natural` | [Lean file](../../lib/TopComb/OperationStability/Operation.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.mem_strictRips` | [Lean file](../../lib/TopComb/OperationStability/Geometry.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.OperationStability.openRips_le` | [Lean file](../../lib/TopComb/OperationStability/Geometry.lean) | [Audit](../../lib/Audit/OperationStability.lean) |
| `TopComb.RipsOperations.image_wedge` | [Lean file](../../lib/TopComb/RipsOperations/Reduced.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.kernel_wedge` | [Lean file](../../lib/TopComb/RipsOperations/Reduced.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.Glue.wedge` | [Lean file](../../lib/TopComb/RipsOperations/Gluing.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.TotalOperation.image_product` | [Lean file](../../lib/TopComb/RipsOperations/Product.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.TotalOperation.image_product_of_finite` | [Lean file](../../lib/TopComb/RipsOperations/Product.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.TotalOperation.kernel_product` | [Lean file](../../lib/TopComb/RipsOperations/Product.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.ProductObstruction.not_image_product` | [Lean file](../../lib/TopComb/ProductObstruction/Main.lean) | [Audit](../../lib/Audit/ProductObstruction.lean) |
| `TopComb.ProductObstruction.prime_counterexample` | [Lean file](../../lib/TopComb/ProductObstruction/Main.lean) | [Audit](../../lib/Audit/ProductObstruction.lean) |
| `TopComb.RipsOperations.vrCross_bijective` | [Lean file](../../lib/TopComb/RipsOperations/TotalKunneth.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.homology_distance` | [Lean file](../../lib/TopComb/RipsOperations/Upper.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.square_distance` | [Lean file](../../lib/TopComb/RipsOperations/Lower.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.projective_separation` | [Lean file](../../lib/TopComb/RipsOperations/Concrete.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.projective_ghDist` | [Lean file](../../lib/TopComb/RipsDistance/Comparison.lean) | [Audit](../../lib/Audit/RipsDistance.lean) |
| `TopComb.RipsOperations.half_distance_comparison` | [Lean file](../../lib/TopComb/RipsDistance/Comparison.lean) | [Audit](../../lib/Audit/RipsDistance.lean) |
| `TopComb.RipsOperations.round_distance` | [Lean file](../../lib/TopComb/RipsOperations/Radii.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |
| `TopComb.RipsOperations.matching_cost_lt` | [Lean file](../../lib/TopComb/RipsOperations/Radii.lean) | [Audit](../../lib/Audit/RipsOperations.lean) |

## Differences from the paper

Theorems A, B, C and D are new in the paper.

Theorem B is stated for any two metric spaces. For two countably infinite metric spaces, both
discrete, bounded and not totally bounded, the product formula fails over every finite field, and
not only for the isomorphism given by the cross product: no isomorphism of persistence modules
exists. The formal statement of Theorem B has the hypothesis of the preceding lemma in Section 3.5.3
that the Vietoris–Rips complexes of one factor have homology of finite type at every scale; this
holds for every finite metric space. Whether the formula holds for compact or totally bounded spaces
is not settled here. The kernel formula holds for arbitrary metric spaces.

Theorem B is proved for every natural linear operation on the sum of all cohomology groups whose
component in each degree is the identity plus terms of higher degree. The total Steenrod operation
has this form; the Steenrod operations themselves are not constructed in the library.

In Theorem D the witness is the first Steenrod square on degree one, the cup square, so k = 1. The
upper bound in part (1) is π/5. The real projective space carries the metric 2 arccos |⟨x, y⟩| of
diameter π, and the wedge is an iterated metric wedge of round spheres of diameter π. The proof does
not compute the barcodes of these spaces; it uses contractions of Vietoris–Rips complexes, finite
samples and the cup square on real projective space.

The printed proof of Theorem C combines the estimate by the homotopy interleaving distance with a
theorem of Blumberg and Lesnick. The formal proof constructs the interleavings directly from
correspondences and contiguous simplicial maps and does not use this theorem.

Theorem C and Theorem B use unreduced cohomology, and Theorem A uses reduced cohomology, as in
Section 3.1.1. Theorem D uses reduced homology with coefficients in the field with two elements.

The homotopy interleaving distance is defined with diagrams of all topological spaces, in place of
compactly generated weak Hausdorff spaces.

The Gromov–Hausdorff distance in Theorem C is half of the infimum of the distortions of
correspondences and may be infinite. The formal statements hold for all metric spaces.


## Not formalized

- The Vietoris–Rips complexes of lens spaces and the odd prime Steenrod operations of Sections 4 and
  5.3, which the paper leaves conditional on statements about critical radii.
- The exact critical radii of spheres and projective spaces in Section 4 and the other bidegrees of
  Steenrod squares in Section 5.2.
- The theorem of Blumberg and Lesnick on homotopy interleavings of Vietoris–Rips filtrations.
- The remark on the bottleneck distance for q-tame modules.

## Sources consulted

- arXiv:2503.17130v3 (full text)
