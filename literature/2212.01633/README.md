# Cup Product Persistence and Its Efficient Computation

Tamal K. Dey, Abhishek Rathod, *Cup Product Persistence and Its Efficient Computation*, arXiv
(2022).

Source: arXiv:2212.01633 — https://arxiv.org/abs/2212.01633

Formalized in this collection; the authors of the paper were not involved.

Products of cohomology classes with prescribed degrees span a subspace of the cohomology at every
scale of a filtration. For every partition of the degree this gives a persistence module. The paper
computes the barcodes of the persistent cup modules, of the k-cup modules and of the partition
modules, computes the persistent cup length faster, and proves that the partition modules are
stable. For Vietoris–Rips filtrations their interleaving distance is at most twice the
Gromov–Hausdorff distance, and for Čech filtrations at most twice the Hausdorff distance. The formal
part contains the computation of all these barcodes and of the cup length, with representatives, the
bounds O(dn⁴) and O(d^(1/4) e^(c√d) n⁴) in a charged model, the relative cup modules, and the
stability theorem. Theorems 14, 24 and 33, Proposition 28, Sections 3 to 5 and 6.2 and Appendix A.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 24 | `TopComb.CupStability.partition_stability` | proved | For compact subsets of a metric space and coefficients modulo 2, the bounds for the Vietoris–Rips and the Čech filtrations. |
| Theorem 24, Vietoris–Rips filtrations | `TopComb.CupStability.half_dI_ripsPartition_le` | proved | Half of the interleaving distance of the partition modules is at most the Gromov–Hausdorff distance, for all metric spaces and all commutative coefficient rings. |
| Theorem 24, Čech filtrations | `TopComb.CupStability.dI_cechPartition_le` | proved | The interleaving distance of the partition modules is at most the Hausdorff distance, for all subsets of a metric space. The factor one half of the paper is not needed. |
| Section 5, partition modules | `TopComb.CupStability.partitionFunctor` | proved | The span of the cup products whose factors have the degrees of a partition, with the maps that are induced by continuous maps. |
| Section 5, naturality | `TopComb.CupStability.pull_cupProduct` | proved | The pullback of a cup product of several classes is the cup product of the pullbacks. |
| Section 5, restriction maps | `TopComb.CupStability.pull_mem_partitionImage` | proved | Pullbacks preserve the span of the cup products for a partition. |
| Homotopy invariance | `TopComb.CupStability.partitionFunctor_map_eq_of_homotopic` | proved | Homotopic maps induce the same map of partition modules. |
| Sections 3, 4 and 6.2, products of classes | `TopComb.CupAlgorithms.Filtration.cup_boundaries` | proved | The product of a coboundary with a cocycle is a coboundary, for the absolute cochains and for the cochains vanishing on the subcomplex at each scale, so the cup product is defined on the cohomology at every scale. The proof uses the Leibniz rule for the cup product (1) of ordered simplicial cochains modulo 2. |
| Sections 3, 4 and 6.2, images | `TopComb.CupAlgorithms.Filtration.image_cycles` | proved | The span of the computed products lies in the cocycles at every scale. |
| Theorem 14 | `TopComb.CupAlgorithms.Data.cup_barcode` | proved | The bars computed for the products of two classes of positive degree are an interval decomposition of the persistent cup module. |
| Theorem 33 | `TopComb.CupAlgorithms.Data.order_barcode` | proved | For every k the bars computed for the products of k classes of positive degree are an interval decomposition of the persistent k-cup module. |
| Section 5.1 | `TopComb.CupAlgorithms.Data.partition_barcode` | proved | For every partition the computed bars are an interval decomposition of its partition module, with one independent factor for each part. |
| Sections 3, 4 and 6.2 | `TopComb.CupAlgorithms.Filtration.computes_barcodes` | proved | For a simplicial filtration the same holds for every list of degrees, for the absolute cup modules and for the relative cup modules. |
| Representatives | `TopComb.CupAlgorithms.Data.decomposition_basis` | proved | Each vector of the interval basis is the class of the recorded representative cochain on its bar. |
| Proposition 28 | `TopComb.CupAlgorithms.Data.survives_iff_rank` | proved | A product of k classes of positive degree survives from one scale to another if and only if the rank of the structure map of the k-cup module between them is not zero. |
| Appendix A, bars | `TopComb.CupAlgorithms.Data.survives_iff_bar` | proved | It survives if and only if some bar of the k-cup module contains both scales. |
| Section 4.2 and Appendix A | `TopComb.CupAlgorithms.Filtration.computes_length` | proved | For a simplicial filtration of dimension at most d, the scan of the bars of the k-cup modules for k ≤ d returns the persistent cup length of every interval of scales. |
| Section 4.2, cost | `TopComb.CupAlgorithms.Data.lengthTable_spec` | proved | The table of the persistent cup length of all intervals is computed with at most 10(d + 2)(n + 1)⁴ charged operations for a filtration with at most n + 1 scales. |
| Sections 3 and 4, cost | `TopComb.CupAlgorithms.Data.all_orders` | proved | The barcodes of the k-cup modules for all k ≤ d are computed with one reduction for each k and at most 9(d + 2)(n + 1)⁴ charged operations. |
| Section 5.1, all partitions | `TopComb.CupAlgorithms.Data.all_partitions` | proved | The barcodes of the partition modules for all partitions of numbers up to d are computed with one table and at most (P + 1)·9(n + 1)⁴ charged operations, where P is the number of keys. |
| Section 5, number of partitions | `TopComb.CupAlgorithms.partitions_le_exp` | proved | The number of partitions of all numbers up to d, the empty partition included, is at most exp(π√(2d/3)). |
| Section 5.1, cost | `TopComb.CupAlgorithms.Data.partition_cost` | proved | All partition barcodes are computed with at most (exp(π√(2d/3)) + 1)·9(n + 1)⁴ charged operations. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CupStability.partition_stability` | [Lean file](../../lib/TopComb/CupStability/Main.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.half_dI_ripsPartition_le` | [Lean file](../../lib/TopComb/CupStability/Main.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.dI_cechPartition_le` | [Lean file](../../lib/TopComb/CupStability/Main.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.partitionFunctor` | [Lean file](../../lib/TopComb/CupStability/Partition.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.pull_cupProduct` | [Lean file](../../lib/TopComb/CupStability/Partition.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.pull_mem_partitionImage` | [Lean file](../../lib/TopComb/CupStability/Partition.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupStability.partitionFunctor_map_eq_of_homotopic` | [Lean file](../../lib/TopComb/CupStability/Partition.lean) | [Audit](../../lib/Audit/CupStability.lean) |
| `TopComb.CupAlgorithms.Filtration.cup_boundaries` | [Lean file](../../lib/TopComb/CupAlgorithms/Models.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Filtration.image_cycles` | [Lean file](../../lib/TopComb/CupAlgorithms/Models.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.cup_barcode` | [Lean file](../../lib/TopComb/CupAlgorithms/Products.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.order_barcode` | [Lean file](../../lib/TopComb/CupAlgorithms/Products.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.partition_barcode` | [Lean file](../../lib/TopComb/CupAlgorithms/Products.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Filtration.computes_barcodes` | [Lean file](../../lib/TopComb/CupAlgorithms/Models.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.decomposition_basis` | [Lean file](../../lib/TopComb/CupAlgorithms/Products.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.survives_iff_rank` | [Lean file](../../lib/TopComb/CupAlgorithms/Length.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.survives_iff_bar` | [Lean file](../../lib/TopComb/CupAlgorithms/Length.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Filtration.computes_length` | [Lean file](../../lib/TopComb/CupAlgorithms/Models.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.lengthTable_spec` | [Lean file](../../lib/TopComb/CupAlgorithms/Queries.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.all_orders` | [Lean file](../../lib/TopComb/CupAlgorithms/Batch.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.all_partitions` | [Lean file](../../lib/TopComb/CupAlgorithms/Batch.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.partitions_le_exp` | [Lean file](../../lib/TopComb/CupAlgorithms/Count.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |
| `TopComb.CupAlgorithms.Data.partition_cost` | [Lean file](../../lib/TopComb/CupAlgorithms/Count.lean) | [Audit](../../lib/Audit/CupAlgorithms.lean) |

## Differences from the paper

Theorem 24 is new in the paper for partition modules. It follows from the functoriality of the cup
product. The paper derives the interleavings from known interleavings of the filtered complexes. The
formal proof constructs them from correspondences and contiguous simplicial maps.

The bound for Čech filtrations is proved without the factor one half.

Theorem 24 uses singular cohomology of the geometric realizations; the algorithms use ordered
simplicial cochains modulo 2. The comparison of the two models is not formalized. The filtrations of
Theorem 24 are indexed by all real numbers, with empty complexes at negative scales; the paper has
scales t ≥ 0. The balls of the Čech complexes are closed.

Theorems 14 and 33 are proved for a batched ordered column reduction, of the kind of the U-match
decomposition, that reduces the product columns for all scales together, in place of the loops of
the algorithms CupPers and OrderkCupPers. The whole span of the products is kept for the recursion,
and representatives may be sums of products of cocycles.

The persistent cup module is the image of the products of classes of positive degree. The formula in
Section 2 with all cochains would include degree zero, which gives all of the cohomology; the
algorithms and the cited definition use positive degrees. Cup length counts factors of positive
degree, and a single class has length one.

A filtration is a finite totally ordered set of scales, consecutive levels may differ by more than
one simplex, and a bar contains its birth and not its death in the order of the cohomology maps,
which is the convention (death, birth] of the paper.

The algorithms are specified with choices made by the axiom of choice, and the costs are charged per
step by formula: a reduction of a matrix with n rows and m columns costs m² + n³ + 2mn², and a
product matrix with n rows and n² columns is charged n⁴. The bounds O(dn⁴) and the bound for
partitions are proved in this model.

The bound exp(π√(2d/3)) on the number of partitions is stronger than the bound d^(1/4) e^(c√d), c =
π√(2/3), of the paper.


## Not formalized

- The comparison of the partition modules with the k-cup modules and the examples on their
  discriminating power, the comparison of refinements of partitions, and the lack of duality in
  Section 6.1.
- Theorem 27 of Contessoto et al. on the persistent cup-length diagram, which the paper cites, and
  the comparison of running times with their algorithm.
- The specific loop schedules of the pseudocode and the counts of field operations inside a
  reduction.

## Sources consulted

- arXiv:2212.01633v3 (full text)
