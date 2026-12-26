# A Course in Metric Geometry

> D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in Mathematics 33,
> American Mathematical Society, 2001, ISBN 978-0-8218-2129-9.

The numbered results of the book, stated in its form and named by its numbering (`theorem_2_5_28` is
Theorem 2.5.28). The proofs are in the shared library.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in `MetricGeometry`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

Of the 928 numbered items of the ten chapters, 850 are formalized, some of them in part. Each chapter below
names what is not included. A row of the tables is a numbered item, or a statement in the text that has no
number; these rows begin with the section. The text used is a version of the book produced in 2007;
statements, numbers and pages may be different in the published edition.

### Chapter 1

Metric spaces, all 100 numbered items: metrics and semi-metrics; examples, normed and Euclidean spaces; the
topology of a metric; Lipschitz maps and dilatation; complete spaces, completions with infinite distances and
the theorem of Baire; compact spaces, nets and isometries of compact spaces; the Hausdorff measure with its
normalization, Vitali's covering theorem, and the Hausdorff dimension with the equation of Moran for
self-similar spaces.

| Book | Lean | File |
|---|---|---|
| 1.1.1 Definition, metrics, p. 1 | `definition_1_1_1`, `definition_1_1_1_finite` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.1.2 Exercise, components at finite distance, p. 2 | `exercise_1_1_2` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.1.3 Definition, distance-preserving maps and isometries, p. 2 | `definition_1_1_3`, `definition_1_1_3_isometric` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.1.4 Definition, semi-metrics, p. 2 | `definition_1_1_4` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.1.5 Proposition, the metric quotient of a semi-metric, p. 2 | `proposition_1_1_5` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.1.6 Example, a semi-metric on the plane with quotient `ℝ`, p. 2 | `example_1_1_6` | [`Section1Metrics.lean`](MetricGeometry/Chapter1/Section1Metrics.lean) |
| 1.2.1 Example, the discrete metric, p. 3 | `example_1_2_1` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.2 Example, two metrics on the real line, p. 3 | `example_1_2_2`, `example_1_2_2_log`, `example_1_2_2_not_metric` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.3 Example, the Euclidean plane, p. 3 | `example_1_2_3` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.4 Example, direct products of metric spaces, p. 3 | `example_1_2_4`, `example_1_2_4_finite`, `example_1_2_4_plane` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.5 Exercise, the triangle inequality in direct products, p. 3 | `exercise_1_2_5` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.6 Example, the Euclidean distance on `ℝⁿ`, p. 3 | `example_1_2_6`, `example_1_2_6_product` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.7 Example, dilated spaces, p. 4 | `example_1_2_7`, `example_1_2_7_scaledSpace` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.8 Example, subspaces, p. 4 | `example_1_2_8` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.9 Example, the circle with its arc length metric, p. 4 | `example_1_2_9`, `example_1_2_9_opposite`, `example_1_2_9_polygon` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.10 Exercise, arcs of the circle and isometric embeddings, p. 4 | `exercise_1_2_10_a`, `exercise_1_2_10_b` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.2.11 Definition, norms and their metrics, p. 4 | `definition_1_2_11`, `definition_1_2_11_metric` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.12 Example, the space `ℝⁿ₁`, p. 5 | `example_1_2_12` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.13 Example, the space `ℝⁿ_∞`, p. 5 | `example_1_2_13` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.14 Exercise, isometry of `ℝⁿ₁` and `ℝⁿ_∞`, p. 5 | `exercise_1_2_14_a`, `exercise_1_2_14_b` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.15 Example, the space `ℓ_∞(X)` of bounded functions, p. 5 | `example_1_2_15` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.16 Exercise, `ℝⁿ_∞` as a space of bounded functions, p. 5 | `exercise_1_2_16` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.17 Definition, scalar products, p. 6 | `definition_1_2_17` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.18 Definition, Euclidean norms, p. 6 | `definition_1_2_18` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.19 Exercise, the triangle inequality from a scalar product, p. 6 | `exercise_1_2_19_cauchySchwarz`, `exercise_1_2_19` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.20 Exercise, the parallelogram law characterizes Euclidean norms, p. 6 | `exercise_1_2_20` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.21 Exercise, the norms of `ℝⁿ₁` and `ℝⁿ_∞` are not Euclidean, p. 6 | `exercise_1_2_21_sum`, `exercise_1_2_21_sup` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.22 Proposition, Euclidean spaces are isomorphic to `ℝⁿ`, p. 7 | `proposition_1_2_22` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.23 Exercise, distance-preserving maps of Euclidean spaces are affine, p. 7 | `exercise_1_2_23`, `exercise_1_2_23_example` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.24 Exercise, Euclidean norms by transitivity of linear isometries, p. 7 | `exercise_1_2_24` | [`Section2NormedSpaces.lean`](MetricGeometry/Chapter1/Section2NormedSpaces.lean) |
| 1.2.25 Example, the angular metric on the sphere, p. 7 | `example_1_2_25` | [`Section2Examples.lean`](MetricGeometry/Chapter1/Section2Examples.lean) |
| 1.3.1 Definition, open and closed balls, p. 7 | `definition_1_3_1` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.3.2 Exercise, disjoint and nested balls, p. 8 | `exercise_1_3_2_a`, `exercise_1_3_2_b`, `exercise_1_3_2_c` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.3.3 Exercise, the topology of a subspace, p. 8 | `exercise_1_3_3` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.3.4 Exercise, the topology of a metric product, p. 8 | `exercise_1_3_4` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.3.5 Definition, convergence of sequences, p. 8 | `definition_1_3_5`, `definition_1_3_5_metric` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.3.6 Proposition, limits, closed sets and continuity by sequences, p. 8 | `proposition_1_3_6_1`, `proposition_1_3_6_2`, `proposition_1_3_6_2_closed`, `proposition_1_3_6_3` | [`Section3Topology.lean`](MetricGeometry/Chapter1/Section3Topology.lean) |
| 1.4.1 Definition, Lipschitz maps and dilatation, p. 9 | `definition_1_4_1`, `definition_1_4_1_isLeast`, `definition_1_4_1_nonexpanding` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.2 Exercise, the distance from a set is nonexpanding, p. 9 | `exercise_1_4_2`, `exercise_1_4_2_finite` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.3 Proposition, sums, multiples and compositions of Lipschitz maps, p. 9 | `proposition_1_4_3_1`, `proposition_1_4_3_2`, `proposition_1_4_3_3_add`, `proposition_1_4_3_3_smul` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.4 Definition, locally Lipschitz maps, p. 9 | `definition_1_4_4` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.5 Exercise, dilatation as supremum of local dilatations, p. 9 | `exercise_1_4_5`, `exercise_1_4_5_circle`, `exercise_1_4_5_chordal`, `exercise_1_4_5_chordal_lt` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.6 Definition, bi-Lipschitz maps, p. 9 | `definition_1_4_6`, `definition_1_4_6_isEmbedding` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.7 Definition, Lipschitz equivalence of metrics, pp. 9–10 | `definition_1_4_7_equivalence` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.8 Exercise, equal topology without Lipschitz equivalence, p. 10 | `exercise_1_4_8` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.9 Exercise, three equivalent metrics on a product, p. 10 | `exercise_1_4_9` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.10 Exercise, the metric is a Lipschitz function, p. 10 | `exercise_1_4_10`, `exercise_1_4_10_finite` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.4.11 Theorem, equivalence of norms in finite dimension, p. 10 | `theorem_1_4_11_1`, `theorem_1_4_11_2` | [`Section4LipschitzMaps.lean`](MetricGeometry/Chapter1/Section4LipschitzMaps.lean) |
| 1.5.1 Definition, Cauchy sequences and completeness, p. 10 | `definition_1_5_1`, `definition_1_5_1_complete` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.2 Exercise, completeness under bi-Lipschitz maps, p. 10 | `exercise_1_5_2`, `exercise_1_5_2_equivalent` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.3 Exercise, completeness is not a topological property, p. 11 | `exercise_1_5_3` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.4 Exercise, completeness by decreasing sequences of closed sets, p. 11 | `exercise_1_5_4`, `exercise_1_5_4_example` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.5 Proposition, complete and closed subsets, p. 11 | `proposition_1_5_5_1`, `proposition_1_5_5_2` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.6 Exercise, subsequences of Cauchy sequences, p. 11 | `exercise_1_5_6_a`, `exercise_1_5_6_b` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.7 Exercise, sequences with summable distances, p. 11 | `exercise_1_5_7` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.8 Exercise, the fixed-point theorem for contractions, p. 11 | `exercise_1_5_8`, `exercise_1_5_8_infinite`, `exercise_1_5_8_example` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.9 Proposition, extension of Lipschitz maps from dense subsets, p. 11 | `proposition_1_5_9` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.10 Theorem, existence and uniqueness of the completion, p. 12 | `theorem_1_5_10_exists`, `theorem_1_5_10_unique` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.11 Definition, the completion, p. 12 | `definition_1_5_11` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.12 Definition, nowhere dense sets, p. 13 | `definition_1_5_12`, `definition_1_5_12_ball` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.13 Theorem, Baire's theorem, p. 13 | `theorem_1_5_13`, `theorem_1_5_13_cover` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.14 Remark, countable intersections of dense open sets, p. 13 | `remark_1_5_14` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.5.15 Remark, a dense countable union of nowhere dense sets, p. 13 | `remark_1_5_15` | [`Section5CompleteSpaces.lean`](MetricGeometry/Chapter1/Section5CompleteSpaces.lean) |
| 1.6.1 Definition, nets and totally bounded sets, p. 13 | `definition_1_6_1` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.2 Exercise, nets inside the subset, p. 13 | `exercise_1_6_2` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.3 Exercise, totally bounded subsets of `ℝⁿ`, p. 14 | `exercise_1_6_3_a`, `exercise_1_6_3_b` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.4 Exercise, separated sets and nets, p. 14 | `exercise_1_6_4_1`, `exercise_1_6_4_2` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.5 Theorem, equivalent definitions of compactness, p. 14 | `theorem_1_6_5` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.6 Proposition, properties of compact sets, p. 14 | `proposition_1_6_6_1`, `proposition_1_6_6_2`, `proposition_1_6_6_3`, `proposition_1_6_6_4`, `proposition_1_6_6_5`, `proposition_1_6_6_6`, `proposition_1_6_6_7` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.7 Definition, boundedly compact spaces, p. 14 | `definition_1_6_7` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.8 Exercise, compact spaces with infinite distances, p. 15 | `exercise_1_6_8` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.9 Exercise, the diameter of a compact space, p. 15 | `exercise_1_6_9_2`, `exercise_1_6_9_1` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.10 Exercise, the distance between two sets is attained, p. 15 | `exercise_1_6_10_1`, `exercise_1_6_10_2`, `exercise_1_6_10_warning` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.11 Theorem, Lebesgue's lemma, p. 15 | `theorem_1_6_11` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.12 Theorem, uniform continuity on compact spaces, p. 15 | `theorem_1_6_12` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.13 Exercise, locally Lipschitz maps on compact spaces, p. 15 | `exercise_1_6_13`, `exercise_1_6_13_example` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.14 Theorem, distance-preserving self-maps of compact spaces are surjective, p. 16 | `theorem_1_6_14` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.6.15 Theorem, nonexpanding and noncontracting self-maps of compact spaces, p. 16 | `theorem_1_6_15_2`, `theorem_1_6_15_1` | [`Section6CompactSpaces.lean`](MetricGeometry/Chapter1/Section6CompactSpaces.lean) |
| 1.7.1 Definition, σ-algebras, p. 17 | `definition_1_7_1` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.2 Remark, countable intersections in a σ-algebra, p. 17 | `remark_1_7_2` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.3 Definition, measures, p. 17 | `definition_1_7_3` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.4 Exercise, continuity of measures, p. 18 | `exercise_1_7_4_a`, `exercise_1_7_4_b`, `exercise_1_7_4_c` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.5 Theorem, uniqueness of Lebesgue measure, p. 18 | `theorem_1_7_5_multiple`, `theorem_1_7_5` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.6 Exercise, Lebesgue measure under isometries and linear maps, p. 18 | `exercise_1_7_6_1`, `exercise_1_7_6_2`, `exercise_1_7_6_2_homothety` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.7 Definition, Hausdorff measure, p. 19 | `definition_1_7_7`, `definition_1_7_7_subspace` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.8 Proposition, properties of the Hausdorff measure, p. 20 | `proposition_1_7_8_1`, `proposition_1_7_8_2`, `proposition_1_7_8_3`, `proposition_1_7_8_4`, `proposition_1_7_8_5` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.9 Theorem, the Hausdorff measure is a Borel measure, p. 20 | `theorem_1_7_9` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.10 Exercise, the `0`-dimensional Hausdorff measure counts points, p. 20 | `exercise_1_7_10` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.11 Exercise, Hausdorff measure under maps with bounded local dilatation, p. 20 | `exercise_1_7_11`, `exercise_1_7_11_compact` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.12 Theorem and 1.7.13 Exercise, the Hausdorff measure of the unit cube, p. 20 | `theorem_1_7_12`, `theorem_1_7_12_normalized` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.14 Theorem, Vitali's covering theorem, p. 21 | `theorem_1_7_14` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.15 Corollary, the normalization constant of the Hausdorff measure, p. 22 | `corollary_1_7_15` | [`Section7HausdorffMeasure.lean`](MetricGeometry/Chapter1/Section7HausdorffMeasure.lean) |
| 1.7.16 Theorem, the critical dimension of the Hausdorff measures, p. 22 | `theorem_1_7_16` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.17 Definition, Hausdorff dimension, p. 22 | `definition_1_7_17` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.18 Remark, the Hausdorff dimension need not be an integer, p. 22 | `remark_1_7_18` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.19 Proposition, properties of the Hausdorff dimension, p. 23 | `proposition_1_7_19_1`, `proposition_1_7_19_2`, `proposition_1_7_19_3`, `proposition_1_7_19_3_biLipschitz`, `proposition_1_7_19_4` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.20 Exercise, dimension of images under Hölder maps, p. 23 | `exercise_1_7_20` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.21 Exercise, self-similar spaces and the Cantor set, p. 23 | `exercise_1_7_21_cantorSet`, `exercise_1_7_21`, `exercise_1_7_21_warning` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |
| 1.7.22 Exercise, examples for dimension and measure, p. 23 | `exercise_1_7_22_a`, `exercise_1_7_22_b`, `exercise_1_7_22_c` | [`Section7HausdorffDimension.lean`](MetricGeometry/Chapter1/Section7HausdorffDimension.lean) |

### Chapter 2

Length spaces, 89 of 90 numbered items: length structures with their examples, also nonsymmetric ones; the
length of curves in metric spaces and induced intrinsic metrics; intrinsic metrics, where a lower
semi-continuous length is recovered from its distance (2.4.3) and a complete space with approximate midpoints
is a length space (2.4.16); curves as classes of paths, the theorem of Arzelà and Ascoli, shortest paths and
geodesics, and the theorem of Hopf, Rinow and Cohn-Vossen (2.5.28); length and one-dimensional Hausdorff
measure (2.6.2); and the speed of curves (2.7.6).

**Not formalized:** 2.3.10, the intrinsic distance of the cone over a nonrectifiable curve.

| Book | Lean | File |
|---|---|---|
| 2.1.1 Remark, affine changes of the parameter, p. 27 | `remark_2_1_1` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.2 Exercise, the distance of a length structure, p. 28 | `exercise_2_1_2` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.3 Exercise, accessibility by paths of finite length, p. 28 | `exercise_2_1_3` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.4 Exercise, admissible paths are continuous for the distance, p. 28 | `exercise_2_1_4` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.5 Exercise, open sets of the length metric, p. 28 | `exercise_2_1_5` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.6 Definition, length spaces, p. 29 | `definition_2_1_6` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.7 Exercise, two spaces not homeomorphic to length spaces, p. 29 | `exercise_2_1_7_1`, `exercise_2_1_7_2` | [`Section1NotLengthSpaces.lean`](MetricGeometry/Chapter2/Section1NotLengthSpaces.lean) |
| 2.1.8 Exercise, the fan is not homeomorphic to a length space, p. 29 | `exercise_2_1_8` | [`Section1NotLengthSpaces.lean`](MetricGeometry/Chapter2/Section1NotLengthSpaces.lean) |
| 2.1.9 Exercise, length spaces are locally path connected, p. 30 | `exercise_2_1_9` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.1.10 Definition, strictly intrinsic metrics, p. 30 | `definition_2_1_10` | [`Section1LengthStructures.lean`](MetricGeometry/Chapter2/Section1LengthStructures.lean) |
| 2.2.1 Example, driving in Manhattan, p. 30 | `example_2_2_1` | [`Section2Examples.lean`](MetricGeometry/Chapter2/Section2Examples.lean) |
| 2.2.2 Example, the metric on an island, p. 30 | `example_2_2_2`, `example_2_2_2_rat` | [`Section2Examples.lean`](MetricGeometry/Chapter2/Section2Examples.lean) |
| 2.2.3 Example, induced length structures, p. 31 | `example_2_2_3`, `example_2_2_3_isCompatible`, `example_2_2_3_not_isCompatible` | [`Section2Examples.lean`](MetricGeometry/Chapter2/Section2Examples.lean) |
| 2.2.4 Example, conformal length, p. 32 | `example_2_2_4` | [`Section2Examples.lean`](MetricGeometry/Chapter2/Section2Examples.lean) |
| 2.2.5 Example, Finslerian length, p. 32 | `example_2_2_5` | [`Section2Examples.lean`](MetricGeometry/Chapter2/Section2Examples.lean) |
| 2.2.6 Remark, nonsymmetric length structures, p. 33 | `remark_2_2_6`, `remark_2_2_6_uphill` | [`Section2NonsymmetricLengths.lean`](MetricGeometry/Chapter2/Section2NonsymmetricLengths.lean) |
| 2.2.7 Example, cobwebs and notebooks, p. 33 | `example_2_2_7`, `example_2_2_7_cobweb`, `example_2_2_7_notebook` | [`Section2Cobwebs.lean`](MetricGeometry/Chapter2/Section2Cobwebs.lean) |
| 2.3.1 Definition, the length of a curve in a metric space, p. 34 | `definition_2_3_1`, `definition_2_3_1_lengthStructure` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.3.2 Exercise, length as a limit of sums along partitions, p. 34 | `exercise_2_3_2` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.3.3 Exercise, the length of differentiable curves in normed spaces, p. 34 | `exercise_2_3_3` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.3.4 Proposition, additivity and semi-continuity of the length, p. 35 | `proposition_2_3_4_i`, `proposition_2_3_4_ii`, `proposition_2_3_4_iii`, `proposition_2_3_4_iv` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.3.5 Remark, stairs: the length is not continuous, p. 35 | `remark_2_3_5` | [`Section3IntrinsicExamples.lean`](MetricGeometry/Chapter2/Section3IntrinsicExamples.lean) |
| 2.3.6 Exercise, the intrinsic metric of the circle, p. 36 | `exercise_2_3_6`, `exercise_2_3_6_param`, `exercise_2_3_6_sphere` | [`Section3CircleMetric.lean`](MetricGeometry/Chapter2/Section3CircleMetric.lean) |
| 2.3.7 Exercise, a metric with infinite intrinsic distances, p. 36 | `exercise_2_3_7`, `exercise_2_3_7_lines` | [`Section3IntrinsicExamples.lean`](MetricGeometry/Chapter2/Section3IntrinsicExamples.lean) |
| 2.3.8 Exercise, a fan with changed topology, p. 36 | `exercise_2_3_8` | [`Section3IntrinsicExamples.lean`](MetricGeometry/Chapter2/Section3IntrinsicExamples.lean) |
| 2.3.9 Exercise, segments over the Cantor set, p. 36 | `exercise_2_3_9` | [`Section3IntrinsicExamples.lean`](MetricGeometry/Chapter2/Section3IntrinsicExamples.lean) |
| 2.3.11 Exercise, an intrinsic metric that is a bouquet of rays, p. 37 | `exercise_2_3_11_1`, `exercise_2_3_11_2`, `exercise_2_3_11_3` | [`Section3RayMetric.lean`](MetricGeometry/Chapter2/Section3RayMetric.lean) |
| 2.3.12 Proposition, the induced intrinsic metric preserves lengths, p. 37 | `proposition_2_3_12_1`, `proposition_2_3_12_2` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.3.13 Remark, continuity for the metric and the intrinsic metric, p. 38 | `remark_2_3_13` | [`Section3InducedLength.lean`](MetricGeometry/Chapter2/Section3InducedLength.lean) |
| 2.4.1 Proposition, length spaces and their induced metric, p. 38 | `proposition_2_4_1`, `proposition_2_4_1_iff` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.2 Exercise, a length structure not induced by its metric, p. 39 | `exercise_2_4_2` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.3 Theorem, lower semi-continuous lengths come from their distance, p. 39 | `theorem_2_4_3` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.4 Example, a Finsler length that is not semi-continuous, p. 40 | `example_2_4_4_function`, `example_2_4_4` | [`Section4FinslerLength.lean`](MetricGeometry/Chapter2/Section4FinslerLength.lean) |
| 2.4.5 Exercise, semi-continuity and convexity of Finsler lengths, p. 40 | `exercise_2_4_5`, `exercise_2_4_5_const` | [`Section4FinslerLength.lean`](MetricGeometry/Chapter2/Section4FinslerLength.lean) |
| 2.4.6 Exercise, the topology of a Finsler length structure, p. 41 | `exercise_2_4_6`, `exercise_2_4_6_tendsto` | [`Section4FinslerLength.lean`](MetricGeometry/Chapter2/Section4FinslerLength.lean) |
| 2.4.7 Definition, midpoints, p. 41 | `definition_2_4_7` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.8 Lemma, midpoints in strictly intrinsic metrics, p. 41 | `lemma_2_4_8` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.9 Exercise, closed balls that meet, p. 41 | `exercise_2_4_9` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.10 Lemma, `ε`-midpoints in length spaces, p. 41 | `lemma_2_4_10` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.11 Exercise, open balls that meet, p. 41 | `exercise_2_4_11` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.12 Corollary, chains of points with small steps, p. 42 | `corollary_2_4_12`, `corollary_2_4_12_isLengthSpace` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.13 Exercise, the distance from a ball, p. 42 | `exercise_2_4_13` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.14 Exercise, Lipschitz maps by local conditions, p. 42 | `exercise_2_4_14`, `exercise_2_4_14_metricSpace` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.15 Exercise, the intrinsic metric of an open subset, p. 42 | `exercise_2_4_15` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.16 Theorem, complete spaces with midpoints are length spaces, p. 42 | `theorem_2_4_16_1`, `theorem_2_4_16_2` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.17 Corollary, complete length spaces by chains of points, p. 42 | `corollary_2_4_17` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.18 Exercise, the completion of a length space, p. 43 | `exercise_2_4_18` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.4.19 Exercise, uniform limits of intrinsic metrics, p. 43 | `exercise_2_4_19`, `exercise_2_4_19_metricSpace` | [`Section4IntrinsicMetrics.lean`](MetricGeometry/Chapter2/Section4IntrinsicMetrics.lean) |
| 2.5.1 Definition, curves as classes of paths, p. 44 | `definition_2_5_1_change`, `definition_2_5_1` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.2 Remark, chains of changes of variable, p. 44 | `remark_2_5_2` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.3 Exercise, never locally constant parametrizations, p. 45 | `exercise_2_5_3_definition`, `exercise_2_5_3_a`, `exercise_2_5_3_b`, `exercise_2_5_3_c` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.4 Definition, simple paths, p. 45 | `definition_2_5_4` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.5 Exercise, simple parametrizations of one curve, p. 45 | `exercise_2_5_5` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.6 Exercise, simple paths with the same image, p. 45 | `exercise_2_5_6` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.7 Definition, natural parametrizations, p. 45 | `definition_2_5_7` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.8 Remark, a criterion for natural parametrizations, p. 46 | `remark_2_5_8` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.9 Proposition, existence of natural parametrizations, p. 46 | `proposition_2_5_9`, `proposition_2_5_9_interval` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.10 Exercise, uniqueness of natural parametrizations, p. 46 | `exercise_2_5_10` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.11 Exercise, parametrizations with constant speed, p. 46 | `exercise_2_5_11` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.12 Exercise, length spaces homeomorphic to a segment, p. 47 | `exercise_2_5_12` | [`Section5NaturalParameter.lean`](MetricGeometry/Chapter2/Section5NaturalParameter.lean) |
| 2.5.13 Definition, uniform convergence of curves, p. 47 | `definition_2_5_13` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.14 Theorem, the theorem of Arzelà and Ascoli for curves, p. 47 | `theorem_2_5_14`, `theorem_2_5_14_paths` | [`Section5Curves.lean`](MetricGeometry/Chapter2/Section5Curves.lean) |
| 2.5.15 Definition, shortest paths, p. 48 | `definition_2_5_15` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.16 Remark, shortest paths in length spaces, p. 48 | `remark_2_5_16` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.17 Proposition, limits of shortest paths, p. 48 | `proposition_2_5_17` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.18 Exercise, a limit of shortest paths that is not shortest, p. 49 | `exercise_2_5_18` | [`Section5LimitExamples.lean`](MetricGeometry/Chapter2/Section5LimitExamples.lean) |
| 2.5.19 Proposition, existence of shortest paths in compact spaces, p. 49 | `proposition_2_5_19` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.20 Corollary, existence of shortest paths in boundedly compact spaces, p. 49 | `corollary_2_5_20` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.21 Definition, locally compact spaces, p. 49 | `definition_2_5_21` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.22 Proposition, compactness of closed balls, p. 50 | `proposition_2_5_22` | [`Section5HopfRinow.lean`](MetricGeometry/Chapter2/Section5HopfRinow.lean) |
| 2.5.23 Theorem, existence of shortest paths in length spaces, p. 50 | `theorem_2_5_23` | [`Section5HopfRinow.lean`](MetricGeometry/Chapter2/Section5HopfRinow.lean) |
| 2.5.24 Exercise, a complete length space without some shortest paths, p. 51 | `exercise_2_5_24`, `exercise_2_5_24_graph` | [`Section5NoShortestPath.lean`](MetricGeometry/Chapter2/Section5NoShortestPath.lean) |
| 2.5.25 Exercise, shortest paths in complete locally compact metric spaces, p. 51 | `exercise_2_5_25`, `exercise_2_5_25_hint` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.26 Exercise, a completion that is not locally compact, p. 51 | `exercise_2_5_26` | [`Section5LimitExamples.lean`](MetricGeometry/Chapter2/Section5LimitExamples.lean) |
| 2.5.27 Definition, geodesics, p. 51 | `definition_2_5_27`, `definition_2_5_27_natural` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.5.28 Theorem, Hopf–Rinow–Cohn-Vossen, p. 52 | `theorem_2_5_28` | [`Section5HopfRinow.lean`](MetricGeometry/Chapter2/Section5HopfRinow.lean) |
| 2.5.29 Remark, shortest paths in complete locally compact length spaces, p. 52 | `remark_2_5_29` | [`Section5ShortestPaths.lean`](MetricGeometry/Chapter2/Section5ShortestPaths.lean) |
| 2.6.1 Lemma, the `1`-dimensional measure of connected spaces, p. 53 | `lemma_2_6_1`, `lemma_2_6_1_subset` | [`Section6HausdorffMeasure.lean`](MetricGeometry/Chapter2/Section6HausdorffMeasure.lean) |
| 2.6.2 Theorem, length and one-dimensional Hausdorff measure, p. 54 | `theorem_2_6_2` | [`Section6HausdorffMeasure.lean`](MetricGeometry/Chapter2/Section6HausdorffMeasure.lean) |
| 2.6.3 Remark, length and measure of the image, p. 54 | `remark_2_6_3` | [`Section6HausdorffMeasure.lean`](MetricGeometry/Chapter2/Section6HausdorffMeasure.lean) |
| 2.6.4 Exercise, length by the multiplicity of the points, p. 55 | `exercise_2_6_4` | [`Section6HausdorffMeasure.lean`](MetricGeometry/Chapter2/Section6HausdorffMeasure.lean) |
| 2.7.1 Definition, the speed of a curve, p. 55 | `definition_2_7_1` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.2 Exercise, speed of differentiable paths in normed spaces, p. 55 | `exercise_2_7_2` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.3 Exercise, length as the integral of the speed, p. 55 | `exercise_2_7_3` | [`Section7Speed.lean`](MetricGeometry/Chapter2/Section7Speed.lean) |
| 2.7.4 Theorem, difference quotients of the length almost everywhere, p. 55 | `theorem_2_7_4` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.5 Corollary, distance and length almost everywhere, p. 56 | `corollary_2_7_5` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.6 Theorem, the speed of Lipschitz curves, p. 57 | `theorem_2_7_6` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.7 Exercise, a nonconstant curve with speed zero almost everywhere, p. 58 | `exercise_2_7_7` | [`Section7MetricDerivative.lean`](MetricGeometry/Chapter2/Section7MetricDerivative.lean) |
| 2.7.8 Exercise, dilatation and speed of a curve, p. 58 | `exercise_2_7_8_1`, `exercise_2_7_8_2`, `exercise_2_7_8_3` | [`Section7Dilatation.lean`](MetricGeometry/Chapter2/Section7Dilatation.lean) |

### Chapter 3

Constructions, 118 of 124 numbered items: gluing of length structures and metric quotients; metric graphs,
word metrics and Cayley graphs; spaces glued from Euclidean, spherical and hyperbolic polyhedra; quotients by
groups of isometries; local isometries, coverings and arcwise isometries; products, cones, suspensions and
warped products, whose functions can have zeros; angles, with the triangle inequality for upper angles
(3.6.37), and spaces of directions.

**Not formalized:** 3.1.18, the topological spaces that arise from bouquets of segments; 3.2.1, 3.2.3 and
3.2.5, on the surfaces of convex polyhedra and on subdivisions; the remark 3.4.19 on a weaker condition in
3.4.18; 3.5.5, arcwise isometries of polyhedral spaces onto planar polygons. The examples (a)–(d) of groups
after 3.1.22 are not treated. Of 3.6.2 only the flat tori are included, not the shortest curves and the
isometries.

| Book | Lean | File |
|---|---|---|
| 3.1.1 Lemma, gluing of length structures, p. 59 | `lemma_3_1_1` | [`Section1Locality.lean`](MetricGeometry/Chapter3/Section1Locality.lean) |
| 3.1.2 Corollary, intrinsic metrics are determined locally, p. 60 | `corollary_3_1_2` | [`Section1Locality.lean`](MetricGeometry/Chapter3/Section1Locality.lean) |
| 3.1.3 Exercise, locally distance-preserving homeomorphisms of length spaces, p. 60 | `exercise_3_1_3` | [`Section1Locality.lean`](MetricGeometry/Chapter3/Section1Locality.lean) |
| 3.1.4 Exercise, two different metrics that agree locally, p. 60 | `exercise_3_1_4` | [`Section1Locality.lean`](MetricGeometry/Chapter3/Section1Locality.lean) |
| 3.1.5 Proposition, metrics that are not intrinsic are not determined locally, p. 60 | `proposition_3_1_5` | [`Section1Locality.lean`](MetricGeometry/Chapter3/Section1Locality.lean) |
| 3.1.6 Example, the glued strip, p. 61 | `example_3_1_6`, `example_3_1_6_edist` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.7 Exercise, a shortest path in the glued strip, p. 61 | `exercise_3_1_7` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.8 Exercise, a gluing with finite diameter, p. 61 | `exercise_3_1_8` | [`Section1HyperbolicGluing.lean`](MetricGeometry/Chapter3/Section1HyperbolicGluing.lean) |
| 3.1.9 Remark, the gluing in the hyperbolic plane, p. 61 | `remark_3_1_9` | [`Section1HyperbolicGluing.lean`](MetricGeometry/Chapter3/Section1HyperbolicGluing.lean) |
| 3.1.10 Example, a gluing with vanishing distances, pp. 61–62 | `example_3_1_10` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.11 Exercise, short chains of segments in the glued plane, p. 62 | `exercise_3_1_11` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.12 Definition, the quotient semi-metric, p. 62 | `definition_3_1_12`, `definition_3_1_12_space` | [`Section1Gluing.lean`](MetricGeometry/Chapter3/Section1Gluing.lean) |
| 3.1.13 Exercise, gluing of length spaces, p. 62 | `exercise_3_1_13`, `exercise_3_1_13_isLengthSpace`, `exercise_3_1_13_rational` | [`Section1Gluing.lean`](MetricGeometry/Chapter3/Section1Gluing.lean) |
| 3.1.14 Exercise, topological and metric quotient, p. 63 | `exercise_3_1_14` | [`Section1Gluing.lean`](MetricGeometry/Chapter3/Section1Gluing.lean) |
| 3.1.15 Definition, disjoint unions and gluing along subsets, p. 63 | `definition_3_1_15`, `definition_3_1_15_twoSpaces` | [`Section1Gluing.lean`](MetricGeometry/Chapter3/Section1Gluing.lean) |
| 3.1.16 Example, the circle as a glued interval, p. 64 | `example_3_1_16` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.17 Example, bouquets of segments, p. 64 | `example_3_1_17`, `example_3_1_17_compact`, `example_3_1_17_topology` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.19 Example, the flat torus as a glued square, p. 64 | `example_3_1_19` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.20 Exercise, the flat torus is locally isometric to the plane, p. 65 | `exercise_3_1_20` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.21 Example, orbits of a group of isometries of the plane, p. 65 | `example_3_1_21` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.22 Exercise, quotient distances of orbits, p. 65 | `exercise_3_1_22`, `exercise_3_1_22_rotations` | [`Section1GluingExamples.lean`](MetricGeometry/Chapter3/Section1GluingExamples.lean) |
| 3.1.23 Lemma, the largest semi-metric below a function, p. 66 | `lemma_3_1_23`, `lemma_3_1_23_iSup` | [`Section1MaximalMetrics.lean`](MetricGeometry/Chapter3/Section1MaximalMetrics.lean) |
| 3.1.24 Corollary, the largest semi-metric below given semi-metrics, p. 66 | `corollary_3_1_24` | [`Section1MaximalMetrics.lean`](MetricGeometry/Chapter3/Section1MaximalMetrics.lean) |
| 3.1.25 Exercise, finiteness of the largest semi-metric, p. 66 | `exercise_3_1_25` | [`Section1MaximalMetrics.lean`](MetricGeometry/Chapter3/Section1MaximalMetrics.lean) |
| 3.1.26 Exercise, recovering an intrinsic metric from small distances, p. 66 | `exercise_3_1_26`, `exercise_3_1_26_complete` | [`Section1MaximalMetrics.lean`](MetricGeometry/Chapter3/Section1MaximalMetrics.lean) |
| 3.1.27 Theorem, the quotient metric as a largest semi-metric, p. 67 | `theorem_3_1_27` | [`Section1MaximalMetrics.lean`](MetricGeometry/Chapter3/Section1MaximalMetrics.lean) |
| 3.2.2 Exercise, the flat torus as a polyhedral space, p. 68 | `exercise_3_2_2` | [`Section2PolyhedralSpaces.lean`](MetricGeometry/Chapter3/Section2PolyhedralSpaces.lean) |
| 3.2.4 Definition, spaces glued from simplices, p. 69 | `definition_3_2_4`, `definition_3_2_4_metric`, `definition_3_2_4_polyhedra` | [`Section2PolyhedralSpaces.lean`](MetricGeometry/Chapter3/Section2PolyhedralSpaces.lean) |
| 3.2.6 Exercise, locally finite polyhedral spaces, p. 70 | `exercise_3_2_6` | [`Section2PolyhedralSpaces.lean`](MetricGeometry/Chapter3/Section2PolyhedralSpaces.lean) |
| 3.2.7 Example, the infinite-dimensional cube, p. 70 | `example_3_2_7` | [`Section2PolyhedralSpaces.lean`](MetricGeometry/Chapter3/Section2PolyhedralSpaces.lean) |
| 3.2.8 Exercise, the infinite-dimensional simplex, p. 70 | `exercise_3_2_8` | [`Section2InfiniteSimplex.lean`](MetricGeometry/Chapter3/Section2InfiniteSimplex.lean) |
| 3.2.9 Definition, metric graphs, p. 70 | `definition_3_2_9`, `definition_3_2_9_isLengthSpace`, `definition_3_2_9_edist_le` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.10 Exercise, distances of vertices in metric graphs, p. 71 | `exercise_3_2_10`, `exercise_3_2_10_infimum`, `exercise_3_2_10_not_attained`, `exercise_3_2_10_points` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.11 Exercise, vertices that are identified in a metric graph, p. 71 | `exercise_3_2_11` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.12 Exercise, graphs without identifications and their topology, p. 71 | `exercise_3_2_12`, `exercise_3_2_12_topology`, `exercise_3_2_12_topology_iff` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.13 Exercise, interiors of edges, p. 72 | `exercise_3_2_13`, `exercise_3_2_13_vertex` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.14 Exercise, the length of an edge, p. 72 | `exercise_3_2_14` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.15 Exercise, length spaces covered by finitely many curves, p. 72 | `exercise_3_2_15` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.16 Exercise, finiteness of the family of curves is needed, p. 72 | `exercise_3_2_16` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.17 Example, metric spaces as vertex sets of graphs, pp. 72–73 | `example_3_2_17` | [`Section2MetricGraphs.lean`](MetricGeometry/Chapter3/Section2MetricGraphs.lean) |
| 3.2.18 Remark, generators and their inverses, p. 73 | `remark_3_2_18` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| Section 3.2, the two orders of multiplication in Cayley graphs, p. 73 | `cayleyGraph_inv` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.2.19 Exercise, examples of Cayley graphs, p. 73 | `exercise_3_2_19_int`, `exercise_3_2_19_zmod`, `exercise_3_2_19_square`, `exercise_3_2_19_triangle`, `exercise_3_2_19_free` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.2.20 Definition, the word metric, p. 74 | `definition_3_2_20` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.2.21 Exercise, the word metric is finite, p. 74 | `exercise_3_2_21` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.2.22 Exercise, examples of word metrics, p. 74 | `exercise_3_2_22_int`, `exercise_3_2_22_zmod`, `exercise_3_2_22_square`, `exercise_3_2_22_triangle` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.2.23 Exercise, word length and distance in the Cayley graph, p. 74 | `exercise_3_2_23`, `exercise_3_2_23_right` | [`Section2WordMetrics.lean`](MetricGeometry/Chapter3/Section2WordMetrics.lean) |
| 3.3.1 Definition, isometries, p. 74 | `definition_3_3_1`, `definition_3_3_1_surjective` | [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.2 Definition, homogeneous spaces, p. 75 | `definition_3_3_2` | [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.3 Example, examples of homogeneous spaces, p. 75 | `example_3_3_3`, `example_3_3_3_not` | [`Section3Examples.lean`](MetricGeometry/Chapter3/Section3Examples.lean) |
| 3.3.4 Definition, locally isometric and flat spaces, p. 75 | `definition_3_3_4_examples`, `definition_3_3_4_cone`, `definition_3_3_4` | [`Section3Examples.lean`](MetricGeometry/Chapter3/Section3Examples.lean), [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.5 Definition, group actions, p. 75 | `definition_3_3_5` | [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.6 Lemma, the quotient by a group of isometries, p. 76 | `lemma_3_3_6`, `lemma_3_3_6_points` | [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.7 Exercise, quotients of length spaces by isometries, p. 77 | `exercise_3_3_7`, `exercise_3_3_7_shortest` | [`Section3Quotients.lean`](MetricGeometry/Chapter3/Section3Quotients.lean) |
| 3.3.8 Example, the quotient of the plane by integer translations, p. 77 | `example_3_3_8` | [`Section3Examples.lean`](MetricGeometry/Chapter3/Section3Examples.lean) |
| 3.3.9 Example, cones as quotients of the plane, p. 77 | `example_3_3_9`, `example_3_3_9_rotations` | [`Section3Examples.lean`](MetricGeometry/Chapter3/Section3Examples.lean) |
| 3.3.10 Example, the quotient of the plane by a reflection, p. 78 | `example_3_3_10` | [`Section3Examples.lean`](MetricGeometry/Chapter3/Section3Examples.lean) |
| 3.4.1 Definition, local isometries, p. 78 | `definition_3_4_1` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| 3.4.2 Exercise, local isometries do not increase distances, p. 78 | `exercise_3_4_2` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| 3.4.3 Example, the line and the circle, p. 78 | `example_3_4_3` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| 3.4.4 Example, lifted length metrics, p. 78 | `example_3_4_4` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| 3.4.5 Exercise, uniqueness of the lifted length metric, p. 78 | `exercise_3_4_5` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| 3.4.6 Exercise, projections to orbit spaces as local isometries, p. 78 | `exercise_3_4_6`, `exercise_3_4_6_iff`, `exercise_3_4_6_at` | [`Section4LocalIsometries.lean`](MetricGeometry/Chapter3/Section4LocalIsometries.lean) |
| Section 3.4.2, covering maps, p. 79 | `text_3_4_2_covering` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.7 Exercise, distances of points in a fibre, p. 79 | `exercise_3_4_7` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.8 Exercise, completeness of the covering space, p. 80 | `exercise_3_4_8` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.9 Exercise, lifts of points at given distance, p. 80 | `exercise_3_4_9`, `exercise_3_4_9_strictly` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.10 Exercise, completeness of the base, p. 80 | `exercise_3_4_10` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.11 Theorem, universal coverings, p. 80 | `theorem_3_4_11_exists`, `theorem_3_4_11_unique` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.2, regular coverings, pp. 81–82 | `text_3_4_2_regular` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.12 Example, deck transformations of circle, torus and projective plane, p. 82 | `example_3_4_12_circle`, `example_3_4_12_torus`, `example_3_4_12_projective` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.2, deck transformations of the universal covering, p. 82 | `text_3_4_2_deck` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.2, deck transformations are isometries, p. 82 | `text_3_4_2_isometries` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.2, the fundamental group acts by isometries, p. 82 | `text_3_4_2_fundamentalGroup` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.13 Definition, free actions, p. 83 | `definition_3_4_13` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.14 Definition, totally discontinuous actions, p. 83 | `definition_3_4_14` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.2, deck transformations act freely, p. 83 | `text_3_4_2_deck_action` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.15 Proposition, regular coverings from group actions, p. 83 | `proposition_3_4_15` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| 3.4.16 Proposition, length metrics on the base and invariant metrics, p. 83 | `proposition_3_4_16` | [`Section4Coverings.lean`](MetricGeometry/Chapter3/Section4Coverings.lean) |
| Section 3.4.3, a local isometry that is not a covering, p. 84 | `text_3_4_3` | [`Section4CompleteSpaces.lean`](MetricGeometry/Chapter3/Section4CompleteSpaces.lean) |
| 3.4.17 Lemma, lifts of geodesics and shortest paths, p. 84 | `lemma_3_4_17`, `lemma_3_4_17_shortest`, `lemma_3_4_17_curves` | [`Section4CompleteSpaces.lean`](MetricGeometry/Chapter3/Section4CompleteSpaces.lean) |
| 3.4.18 Theorem, local isometries of complete spaces are coverings, p. 84 | `theorem_3_4_18`, `theorem_3_4_18_radial` | [`Section4CompleteSpaces.lean`](MetricGeometry/Chapter3/Section4CompleteSpaces.lean) |
| 3.5.1 Definition, arcwise isometries, p. 85 | `definition_3_5_1` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| Section 3.5, paths parametrized by arc length, p. 86 | `text_3_5_unitSpeed` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| Section 3.5.1, an arcwise isometry that is not an isometry, p. 86 | `text_3_5_1` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| Section 3.5.2, the pleat, p. 86 | `text_3_5_2` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| 3.5.2 Exercise, arcwise isometries and isometries, p. 85 | `exercise_3_5_2_1`, `exercise_3_5_2_1_continuous`, `exercise_3_5_2_1_example`, `exercise_3_5_2_2`, `exercise_3_5_2_3` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| 3.5.3 Example, an isometric embedding into a space of functions, p. 86 | `example_3_5_3` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| 3.5.4 Exercise, the supremum distance of distance functions, p. 86 | `exercise_3_5_4_i`, `exercise_3_5_4_ii` | [`Section5ArcwiseIsometries.lean`](MetricGeometry/Chapter3/Section5ArcwiseIsometries.lean) |
| 3.6.1 Proposition, products of length spaces, p. 88 | `proposition_3_6_1` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.2 Exercise, flat tori in products of spheres, p. 88 | `exercise_3_6_2_flat`, `exercise_3_6_2_tori` | [`Section6FlatTori.lean`](MetricGeometry/Chapter3/Section6FlatTori.lean) |
| 3.6.3 Remark, other metrics on the product, p. 89 | `remark_3_6_3_sum`, `remark_3_6_3_norm`, `remark_3_6_3_necessary` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.4 Lemma, shortest paths and geodesics in products, p. 89 | `lemma_3_6_4_shortest`, `lemma_3_6_4_geodesic`, `lemma_3_6_4_projections` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.5 Definition, convex sets, p. 89 | `definition_3_6_5`, `definition_3_6_5_iff` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.6 Definition, locally convex sets, p. 90 | `definition_3_6_6` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.7 Exercise, convex and open sets are locally convex, p. 90 | `exercise_3_6_7` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.8 Remark, totally geodesic submanifolds, p. 90 | `remark_3_6_8`, `remark_3_6_8_secondFundamentalForm`, `remark_3_6_8_principalCurvature`, `remark_3_6_8_acceleration` | [`Section6TotallyGeodesic.lean`](MetricGeometry/Chapter3/Section6TotallyGeodesic.lean) |
| 3.6.9 Lemma and 3.6.10 Exercise, isometric images are convex, p. 90 | `lemma_3_6_9` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.11 Proposition, products of shortest paths are flat rectangles, p. 90 | `proposition_3_6_11` | [`Section6Products.lean`](MetricGeometry/Chapter3/Section6Products.lean) |
| 3.6.12 Definition, the cone over a space of small diameter, p. 91 | `definition_3_6_12` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.13 Proposition, the triangle inequality in the cone, p. 91 | `proposition_3_6_13` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.14 Exercise, lengths of curves in the cone, p. 92 | `exercise_3_6_14` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.15 Lemma, shortest paths in cones, p. 92 | `lemma_3_6_15`, `lemma_3_6_15_projection`, `lemma_3_6_15_correspondence`, `lemma_3_6_15_ray`, `lemma_3_6_15_origin` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.16 Definition, the cone over an arbitrary metric space, p. 93 | `definition_3_6_16` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.17 Theorem, cones that are length spaces, p. 93 | `theorem_3_6_17` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.18 Exercise, examples for intrinsic cone metrics, p. 94 | `exercise_3_6_18`, `exercise_3_6_18_two_points` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.19 Exercise, the cone over a segment is a sector, p. 94 | `exercise_3_6_19` | [`Section6Cones.lean`](MetricGeometry/Chapter3/Section6Cones.lean) |
| 3.6.20 Proposition, links in two-dimensional polyhedral spaces, p. 94 | `proposition_3_6_20`, `proposition_3_6_20_of_finite` | [`Section6Links.lean`](MetricGeometry/Chapter3/Section6Links.lean) |
| 3.6.21 Exercise, small balls in polyhedral spaces are cones, p. 94 | `exercise_3_6_21` | [`Section6Links.lean`](MetricGeometry/Chapter3/Section6Links.lean) |
| Section 3.6.2, the link at an interior point of a face, p. 94 | `link_interior` | [`Section6Links.lean`](MetricGeometry/Chapter3/Section6Links.lean) |
| 3.6.22 Exercise, spherical suspensions, p. 95 | `exercise_3_6_22_1`, `exercise_3_6_22_2`, `exercise_3_6_22_3` | [`Section6Suspensions.lean`](MetricGeometry/Chapter3/Section6Suspensions.lean) |
| Section 3.6.4, the length structure of a warped product, p. 95 | `warped_product_length` | [`Section6WarpedProducts.lean`](MetricGeometry/Chapter3/Section6WarpedProducts.lean) |
| 3.6.23 Exercise, cones as warped products, p. 96 | `exercise_3_6_23`, `exercise_3_6_23_curvature` | [`Section6WarpedProducts.lean`](MetricGeometry/Chapter3/Section6WarpedProducts.lean) |
| 3.6.24 Exercise, suspensions as warped products, p. 96 | `exercise_3_6_24` | [`Section6WarpedProducts.lean`](MetricGeometry/Chapter3/Section6WarpedProducts.lean) |
| 3.6.25 Definition, comparison angles, p. 96 | `definition_3_6_25` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.26 Definition, the angle between two curves, p. 96 | `definition_3_6_26` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| Section 3.6.5, the angle of shortest paths, p. 97 | `hasAngle_iff_isLittleO` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.27 Proposition and 3.6.28 Exercise, angles and derivatives in the plane, p. 97 | `proposition_3_6_27_1`, `proposition_3_6_27_2`, `proposition_3_6_27_2_differentiable`, `proposition_3_6_27_2_counterexample` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |
| 3.6.29 Exercise, normed spaces with angles are Euclidean, p. 97 | `exercise_3_6_29` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |
| 3.6.30 Proposition, angles along a shortest path, p. 98 | `proposition_3_6_30_1`, `proposition_3_6_30_2` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.31 Remark, existence of angles under curvature bounds, p. 98 | `remark_3_6_31` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.32 Definition, the upper angle, p. 98 | `definition_3_6_32` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.33 Remark, curvature bounds with and without angles, p. 98 | `remark_3_6_33` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.34 Theorem, the triangle inequality for angles, p. 98 | `theorem_3_6_34` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.35 Remark, the triangle inequality for upper angles, p. 98 | `remark_3_6_35` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.37 Proposition and 3.6.36 Exercise, upper angles of three curves, p. 100 | `proposition_3_6_37_1`, `proposition_3_6_37_2`, `proposition_3_6_37_2_counterexample` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |
| 3.6.38 Exercise, the sum of adjacent angles, p. 100 | `exercise_3_6_38` | [`Section6DefinitionOfAngle.lean`](MetricGeometry/Chapter3/Section6DefinitionOfAngle.lean) |
| 3.6.39 Definition, the direction of a curve, p. 100 | `definition_3_6_39_hasDirection`, `definition_3_6_39_same_direction` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |
| 3.6.40 Exercise, curves without direction and directions of geodesics, p. 100 | `exercise_3_6_40_i`, `exercise_3_6_40_ii`, `exercise_3_6_40_iii` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |
| Section 3.6.6, the space of directions, p. 100 | `spaceOfDirections` | [`Section6Angles.lean`](MetricGeometry/Chapter3/Section6Angles.lean) |

### Chapter 4

Spaces of bounded curvature, 70 of 72 numbered items: the conditions on distances, triangles, angles and
monotonicity and their equivalence, for every curvature bound and in the large (4.3.5, 4.3.6, 4.6.3, 4.6.8),
with Alexandrov's lemma in all `k`-planes (4.3.4); examples, among them metric graphs, bouquets, notebooks and
the two-dimensional polyhedral spaces of bounded curvature (4.2.14); semi-continuity of angles;
one-dimensional distance functions; the first variation formula (4.5.6); and the curvature of cones (4.7.1).

**Not formalized:** the examples 4.3.9 and 4.3.10 of hinges whose angles do not converge.

| Book | Lean | File |
|---|---|---|
| 4.1.1 Definition, comparison functions, p. 103 | `definition_4_1_1` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.1.2 Definition, curvature bounds by distance functions, p. 103 | `definition_4_1_2` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.1.3 Example, three rays with a common point, p. 103 | `example_4_1_3`, `example_4_1_3_not_curvatureGE` | [`Section1ThreeRays.lean`](MetricGeometry/Chapter4/Section1ThreeRays.lean) |
| 4.1.4 Example, cones over circles, p. 103 | `example_4_1_4` | [`Section1Cones.lean`](MetricGeometry/Chapter4/Section1Cones.lean) |
| 4.1.5 Example, a normed plane without curvature bounds, p. 103 | `example_4_1_5` | [`Section1ModelExamples.lean`](MetricGeometry/Chapter4/Section1ModelExamples.lean) |
| 4.1.6 Remark, the length of the circle and the curvature, p. 105 | `remark_4_1_6` | [`Section1Cones.lean`](MetricGeometry/Chapter4/Section1Cones.lean) |
| 4.1.7 Exercise, cones over segments, pp. 105–106 | `exercise_4_1_7_1`, `exercise_4_1_7_2` | [`Section1Cones.lean`](MetricGeometry/Chapter4/Section1Cones.lean) |
| 4.1.8 Definition, comparison triangles, p. 107 | `definition_4_1_8` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.1.9 Definition, curvature bounds by triangles, p. 107 | `definition_4_1_9` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.1.10 Exercise, equivalence of the distance and triangle conditions, p. 107 | `exercise_4_1_10`, `exercise_4_1_10_nonneg` | [`Section1ModelExamples.lean`](MetricGeometry/Chapter4/Section1ModelExamples.lean) |
| 4.1.11 Exercise, midpoints suffice in the triangle condition, p. 107 | `exercise_4_1_11` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.1.12 Exercise, midpoints of two sides of a triangle, p. 107 | `exercise_4_1_12`, `exercise_4_1_12_converse` | [`Section1ModelExamples.lean`](MetricGeometry/Chapter4/Section1ModelExamples.lean) |
| 4.1.14 Exercise and 4.1.13 Example, direct products of spaces with curvature bounds, p. 107 | `exercise_4_1_14` | [`Section1ModelExamples.lean`](MetricGeometry/Chapter4/Section1ModelExamples.lean) |
| 4.1.15 Definition, curvature bounds by angles, p. 108 | `definition_4_1_15` | [`Section1Conditions.lean`](MetricGeometry/Chapter4/Section1Conditions.lean) |
| 4.2.1 Example, Euclidean spaces, p. 109 | `example_4_2_1` | [`Section2ConvexAndOpenSets.lean`](MetricGeometry/Chapter4/Section2ConvexAndOpenSets.lean) |
| 4.2.2 Example, convex subsets, p. 109 | `example_4_2_2` | [`Section2ConvexAndOpenSets.lean`](MetricGeometry/Chapter4/Section2ConvexAndOpenSets.lean) |
| 4.2.3 Example, open subsets, p. 109 | `example_4_2_3`, `example_4_2_3_metric` | [`Section2ConvexAndOpenSets.lean`](MetricGeometry/Chapter4/Section2ConvexAndOpenSets.lean) |
| 4.2.4 Example, fans and graphs, p. 109 | `example_4_2_4`, `example_4_2_4_graph` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.5 Example, a plane with a line, p. 110 | `example_4_2_5`, `example_4_2_5_metric` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.6 Example, planes with a common point, p. 110 | `example_4_2_6`, `example_4_2_6_homeomorph`, `example_4_2_6_warning` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.7 Definition, metric bouquets, p. 110 | `definition_4_2_7` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.8 Exercise, distances in a metric bouquet, p. 110 | `exercise_4_2_8` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.9 Proposition and 4.2.10 Exercise, curvature of metric bouquets, p. 111 | `proposition_4_2_9`, `proposition_4_2_9_family`, `proposition_4_2_9_global`, `proposition_4_2_9_counterexample` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.11 Example, the notebook, p. 111 | `example_4_2_11`, `example_4_2_11_three_pages` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.12 Remark, gluing a family of spaces along a set, p. 111 | `remark_4_2_12` | [`Section2Bouquets.lean`](MetricGeometry/Chapter4/Section2Bouquets.lean) |
| 4.2.13 Lemma, curvature of cones over circles, p. 111 | `lemma_4_2_13` | [`Section1Cones.lean`](MetricGeometry/Chapter4/Section1Cones.lean) |
| 4.2.14 Theorem, curvature of two-dimensional polyhedral spaces, p. 112 | `theorem_4_2_14_1`, `theorem_4_2_14_1_links`, `theorem_4_2_14_2` | [`Section2PolyhedralSpaces.lean`](MetricGeometry/Chapter4/Section2PolyhedralSpaces.lean) |
| 4.3.1 Definition, curvature bounds by monotonicity of angles, p. 114 | `definition_4_3_1` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.2 Proposition, monotonicity implies the existence of angles, p. 114 | `proposition_4_3_2` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.3 Lemma, Alexandrov's lemma, p. 115 | `lemma_4_3_3` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.4 Remark, Alexandrov's lemma in the `k`-plane, p. 116 | `remark_4_3_4` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.5 Theorem, equivalence of the definitions of curvature bounds, p. 116 | `theorem_4_3_5` | [`Section3NormalRegions.lean`](MetricGeometry/Chapter4/Section3NormalRegions.lean) |
| 4.3.6 Remark, equivalence of the conditions in one neighbourhood, p. 116 | `remark_4_3_6`, `remark_4_3_6_lower` | [`Section3NormalRegions.lean`](MetricGeometry/Chapter4/Section3NormalRegions.lean) |
| 4.3.7 Lemma, adjacent angles in nonnegative curvature, p. 117 | `lemma_4_3_7` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.8 Exercise, curvature bounds by the angle at one vertex, p. 117 | `exercise_4_3_8` | [`Section3Monotonicity.lean`](MetricGeometry/Chapter4/Section3Monotonicity.lean) |
| 4.3.11 Theorem, semi-continuity of angles, p. 119 | `theorem_4_3_11`, `theorem_4_3_11_lower`, `theorem_4_3_11_limit` | [`Section3AngleSemicontinuity.lean`](MetricGeometry/Chapter4/Section3AngleSemicontinuity.lean) |
| 4.4.1 Exercise, distance functions along shortest paths are nonexpanding, p. 120 | `exercise_4_4_1` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.2 Definition, convexity relative to a class of functions, p. 120 | `definition_4_4_2_convex`, `definition_4_4_2_concave` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.3 Example, the class of linear functions, p. 120 | `example_4_4_3` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.4 Example, the class of quadratic functions, p. 120 | `example_4_4_4`, `example_4_4_4_second_deriv` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.5 Remark, curvature bounds by one-dimensional distance functions, p. 120 | `remark_4_4_5_convex`, `remark_4_4_5_concave` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.6 Exercise, convexity relative to Euclidean distance functions, p. 121 | `exercise_4_4_6_convex`, `exercise_4_4_6_convex_nonneg`, `exercise_4_4_6_concave`, `exercise_4_4_6_counterexample` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.7 Exercise, a differential inequality for distance functions, p. 121 | `exercise_4_4_7_convex`, `exercise_4_4_7_concave` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.4.8 Exercise, one-sided derivatives of `E`-convex functions, p. 121 | `exercise_4_4_8_convex`, `exercise_4_4_8_concave`, `exercise_4_4_8_counterexample` | [`Section4DistanceFunctions.lean`](MetricGeometry/Chapter4/Section4DistanceFunctions.lean) |
| 4.5.1 Exercise, the derivative of the distance in Euclidean spaces, p. 122 | `exercise_4_5_1` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.2 Proposition, the first variation inequality, p. 122 | `proposition_4_5_2` | [`Section5FirstVariationInequality.lean`](MetricGeometry/Chapter4/Section5FirstVariationInequality.lean) |
| 4.5.3 Remark, an upper bound for the distance along a path, p. 122 | `remark_4_5_3` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.4 Remark, the first variation inequality with the smallest angle, p. 122 | `remark_4_5_4` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.5 Lemma, an estimate for thin triangles in the plane, p. 122 | `lemma_4_5_5` | [`Section5FirstVariationInequality.lean`](MetricGeometry/Chapter4/Section5FirstVariationInequality.lean) |
| 4.5.6 Theorem, the first variation theorem, p. 123 | `theorem_4_5_6` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.7 Corollary, the first variation formula with the smallest angle, p. 125 | `corollary_4_5_7` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.8 Remark, limits of shortest paths form the smallest angle, p. 126 | `remark_4_5_8` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.9 Exercise, first variation along curves with a direction, p. 126 | `exercise_4_5_9`, `exercise_4_5_9_speed` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.10 Exercise, first variation for two moving end points, p. 126 | `exercise_4_5_10` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.11 Exercise, first variation of the distance from a set, p. 126 | `exercise_4_5_11` | [`Section5FirstVariation.lean`](MetricGeometry/Chapter4/Section5FirstVariation.lean) |
| 4.5.12 Remark, the first variation theorem for every curvature bound, pp. 126–127 | `remark_4_5_12` | [`Section5FirstVariationInequality.lean`](MetricGeometry/Chapter4/Section5FirstVariationInequality.lean) |
| 4.6.1 Definition, the `k`-plane, p. 127 | `definition_4_6_1` | [`Section6ModelPlanes.lean`](MetricGeometry/Chapter4/Section6ModelPlanes.lean) |
| 4.6.2 Definition, curvature bounded by `k`, p. 128 | `definition_4_6_2` | [`Section6CurvatureDefinitions.lean`](MetricGeometry/Chapter4/Section6CurvatureDefinitions.lean) |
| 4.6.3 Exercise, equivalent conditions for curvature bounded by `k`, p. 128 | `exercise_4_6_3_le`, `exercise_4_6_3_ge` | [`Section6CurvatureDefinitions.lean`](MetricGeometry/Chapter4/Section6CurvatureDefinitions.lean) |
| 4.6.4 Exercise, monotonicity in the curvature bound, p. 129 | `exercise_4_6_4` | [`Section6CurvatureDefinitions.lean`](MetricGeometry/Chapter4/Section6CurvatureDefinitions.lean) |
| 4.6.5 Definition, curvature bounded above or below, p. 129 | `definition_4_6_5` | [`Section6ModelPlanes.lean`](MetricGeometry/Chapter4/Section6ModelPlanes.lean) |
| 4.6.6 Definition, curvature bounds in the large, p. 129 | `definition_4_6_6` | [`Section6CurvatureDefinitions.lean`](MetricGeometry/Chapter4/Section6CurvatureDefinitions.lean) |
| 4.6.7 Exercise, triangles of perimeter `2 R_k`, p. 130 | `exercise_4_6_7` | [`Section6ModelPlanes.lean`](MetricGeometry/Chapter4/Section6ModelPlanes.lean) |
| 4.6.8 Exercise, equivalent conditions in the large, p. 130 | `exercise_4_6_8_le`, `exercise_4_6_8_ge` | [`Section6CurvatureDefinitions.lean`](MetricGeometry/Chapter4/Section6CurvatureDefinitions.lean) |
| 4.6.9 Exercise, change of the bound in the large, p. 130 | `exercise_4_6_9_le`, `exercise_4_6_9_ge`, `exercise_4_6_9_ge_complete` | [`Section6Globalization.lean`](MetricGeometry/Chapter4/Section6Globalization.lean) |
| 4.7.1 Theorem, curvature of cones, p. 132 | `theorem_4_7_1_1_le`, `theorem_4_7_1_1_ge`, `theorem_4_7_1_2`, `theorem_4_7_1_3`, `theorem_4_7_1_3_finite` | [`Section7Cones.lean`](MetricGeometry/Chapter4/Section7Cones.lean) |
| 4.7.2 Remark, the condition on perimeters, p. 132 | `remark_4_7_2`, `remark_4_7_2_cone` | [`Section7Cones.lean`](MetricGeometry/Chapter4/Section7Cones.lean) |
| 4.7.3 Remark, cones with a curvature bound near the origin, p. 132 | `remark_4_7_3` | [`Section7Cones.lean`](MetricGeometry/Chapter4/Section7Cones.lean) |

### Chapter 5

Smooth length structures, 115 of 121 numbered items: Riemannian metrics in coordinates, geodesics, the
exponential map and the Gauss lemma; the hyperbolic plane with its motions, ideal boundary, horocycles and
Busemann functions, and the formula of Gauss and Bonnet for triangles and polygons (5.3.32, 5.3.33);
sub-Riemannian metrics with the theorem of Chow and Rashevsky (5.4.6, 5.4.9), the ball-box theorem (5.4.10)
and the Heisenberg group; Riemannian and Finsler volumes; the degree of maps, the inequality of Besikovitch
(5.6.9) and lower bounds for areas.

**Not formalized:** the remarks 5.1.7, 5.3.8 and 5.3.9; 5.5.13, the comparison of Finsler volumes with the
Hausdorff measure; 5.6.10, generalizations of the inequality of Besikovitch; 5.6.13, the theorem of Pu. Of
5.6.15 only the example is included, not the theorem of Loewner.

| Book | Lean | File |
|---|---|---|
| 5.1.1 Exercise, the length structure of a Finsler metric, p. 140 | `exercise_5_1_1` | [`Section1FinslerLength.lean`](MetricGeometry/Chapter5/Section1FinslerLength.lean) |
| 5.1.2 Exercise, shortest paths for the norm `\|v₁\| + \|v₂\|`, p. 140 | `exercise_5_1_2`, `exercise_5_1_2_brokenLine` | [`Section1FinslerSurfaces.lean`](MetricGeometry/Chapter5/Section1FinslerSurfaces.lean) |
| 5.1.3 Exercise, change of the metric coefficients, p. 142 | `exercise_5_1_3` | [`Section1Isometries.lean`](MetricGeometry/Chapter5/Section1Isometries.lean) |
| Section 5.1, formula (5.3), the length of curves in coordinates, p. 142 | `formula_5_3` | [`Section1Isometries.lean`](MetricGeometry/Chapter5/Section1Isometries.lean) |
| 5.1.4 Definition, isometric Riemannian regions, p. 142 | `definition_5_1_4`, `definition_5_1_4_coordinates` | [`Section1Isometries.lean`](MetricGeometry/Chapter5/Section1Isometries.lean) |
| 5.1.5 Remark, distance-preserving maps and Riemannian isometries, p. 142 | `remark_5_1_5`, `remark_5_1_5_isometric` | [`Section1Isometries.lean`](MetricGeometry/Chapter5/Section1Isometries.lean) |
| 5.1.6 Definition, Riemannian manifolds as length spaces, p. 143 | `definition_5_1_6` | [`Section1Isometries.lean`](MetricGeometry/Chapter5/Section1Isometries.lean) |
| 5.1.8 Exercise, embedded surfaces and their induced metric, p. 144 | `exercise_5_1_8_1`, `exercise_5_1_8_2`, `exercise_5_1_8_distance` | [`Section1EmbeddedSurfaces.lean`](MetricGeometry/Chapter5/Section1EmbeddedSurfaces.lean) |
| 5.1.9 Exercise, two surfaces with the same metric, p. 144 | `exercise_5_1_9` | [`Section1EmbeddedSurfaces.lean`](MetricGeometry/Chapter5/Section1EmbeddedSurfaces.lean) |
| 5.1.10 Exercise, the surface of tangents of a curve, p. 144 | `exercise_5_1_10` | [`Section1EmbeddedSurfaces.lean`](MetricGeometry/Chapter5/Section1EmbeddedSurfaces.lean) |
| 5.1.11 Exercise, the sphere is not locally flat, p. 145 | `exercise_5_1_11` | [`Section1EmbeddedSurfaces.lean`](MetricGeometry/Chapter5/Section1EmbeddedSurfaces.lean) |
| 5.1.12 Lemma, coordinates that are Euclidean at a point, p. 146 | `lemma_5_1_12` | [`Section1InfinitesimallyEuclidean.lean`](MetricGeometry/Chapter5/Section1InfinitesimallyEuclidean.lean) |
| 5.1.13 Lemma, Euclidean approximation of lengths and distances, p. 146 | `lemma_5_1_13_vectors`, `lemma_5_1_13_distances` | [`Section1InfinitesimallyEuclidean.lean`](MetricGeometry/Chapter5/Section1InfinitesimallyEuclidean.lean) |
| 5.1.14 Lemma and 5.1.15 Exercise, angles of curves in Riemannian surfaces, p. 146 | `lemma_5_1_14` | [`Section1InfinitesimallyEuclidean.lean`](MetricGeometry/Chapter5/Section1InfinitesimallyEuclidean.lean) |
| 5.1.16 Lemma, Euclidean approximation without normalized coordinates, p. 147 | `lemma_5_1_16` | [`Section1InfinitesimallyEuclidean.lean`](MetricGeometry/Chapter5/Section1InfinitesimallyEuclidean.lean) |
| 5.1.17 Exercise, Riemannian metrics and area in coordinates, p. 147 | `exercise_5_1_17_1`, `exercise_5_1_17_3`, `exercise_5_1_17_2` | [`Section1MetricCoefficients.lean`](MetricGeometry/Chapter5/Section1MetricCoefficients.lean), [`Section1RiemannianArea.lean`](MetricGeometry/Chapter5/Section1RiemannianArea.lean) |
| Section 5.1, formula (5.7), the Euclidean plane in polar coordinates, p. 149 | `formula_5_7` | [`Section1Examples.lean`](MetricGeometry/Chapter5/Section1Examples.lean) |
| Section 5.1, formula (5.8), the sphere in polar coordinates, p. 149 | `formula_5_8` | [`Section1Examples.lean`](MetricGeometry/Chapter5/Section1Examples.lean) |
| Section 5.1, formula (5.9), negative curvature in polar coordinates, p. 149 | `formula_5_9` | [`Section1Examples.lean`](MetricGeometry/Chapter5/Section1Examples.lean) |
| 5.1.18 Exercise, translations in polar coordinates, p. 149 | `exercise_5_1_18`, `exercise_5_1_18_representation` | [`Section1Examples.lean`](MetricGeometry/Chapter5/Section1Examples.lean) |
| 5.1.19 Exercise, circles in the sphere and the hyperbolic plane, p. 150 | `exercise_5_1_19_sphere`, `exercise_5_1_19_hyperbolic` | [`Section1Examples.lean`](MetricGeometry/Chapter5/Section1Examples.lean) |
| 5.2.1 Definition, the equations of geodesics, p. 150 | `definition_5_2_1` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| 5.2.2 Exercise, geodesics have constant speed, p. 150 | `exercise_5_2_2` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| 5.2.3 Exercise, geodesics under changes of coordinates, p. 151 | `exercise_5_2_3` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| 5.2.4 Definition, the exponential map, p. 151 | `definition_5_2_4`, `definition_5_2_4_smooth` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| 5.2.5 Definition, the injectivity radius, p. 152 | `definition_5_2_5` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| 5.2.6 Exercise, a lower bound for the injectivity radius, p. 152 | `exercise_5_2_6` | [`Section2ExponentialMap.lean`](MetricGeometry/Chapter5/Section2ExponentialMap.lean) |
| Section 5.2, normal coordinates, p. 152 | `definition_normalCoordinates` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.7 Lemma, a criterion for normal coordinates, p. 153 | `lemma_5_2_7` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.8 Lemma, the Gauss lemma, p. 153 | `lemma_5_2_8`, `lemma_5_2_8_dim` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.9 Lemma, short geodesics are shortest paths, p. 153 | `lemma_5_2_9` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.10 Exercise, shortest paths are smooth, p. 154 | `exercise_5_2_10` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.11 Lemma, unique shortest paths near a point, p. 154 | `lemma_5_2_11` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.2.12 Exercise, geodesics are locally shortest paths, p. 154 | `exercise_5_2_12` | [`Section2GaussLemma.lean`](MetricGeometry/Chapter5/Section2GaussLemma.lean) |
| 5.3.1 Definition, the hyperbolic plane in the upper half-plane, p. 159 | `definition_5_3_1_inner`, `definition_5_3_1_length`, `definition_5_3_1`, `definition_5_3_1_lines`, `definition_5_3_1_motions`, `definition_5_3_1_motions_complex`, `definition_5_3_1_motions_orientation`, `definition_5_3_1_dist`, `definition_5_3_1_angle`, `definition_5_3_1_area` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.2 Exercise, lines of the disc through a boundary point, p. 162 | `exercise_5_3_2` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.3 Exercise, the disc model, p. 162 | `exercise_5_3_3_length`, `exercise_5_3_3_distance`, `exercise_5_3_3_lines`, `exercise_5_3_3_motions`, `exercise_5_3_3_angle`, `exercise_5_3_3_area` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.4 Exercise, isometries of the disc model, p. 162 | `exercise_5_3_4` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.5 Exercise, the hyperbolic metric in polar coordinates, p. 162 | `exercise_5_3_5` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.6 Lemma, distance from the centre and hyperbolic polar coordinates, p. 162 | `lemma_5_3_6_dist`, `lemma_5_3_6`, `lemma_5_3_6_coordinates` | [`Section3PoincareModels.lean`](MetricGeometry/Chapter5/Section3PoincareModels.lean) |
| 5.3.7 Exercise, rescaled metrics of the plane, p. 163 | `exercise_5_3_7` | [`Section3Rescaling.lean`](MetricGeometry/Chapter5/Section3Rescaling.lean) |
| Section 5.3, rescaled spheres are not isometric, p. 163 | `sphere_not_isometric_rescaled` | [`Section3Rescaling.lean`](MetricGeometry/Chapter5/Section3Rescaling.lean) |
| 5.3.10 Exercise, fractional linear maps are isometries, p. 165 | `exercise_5_3_10` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.11 Exercise, the group of fractional linear maps, p. 165 | `exercise_5_3_11`, `exercise_5_3_11_group` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.12 Definition, isotropic spaces, p. 166 | `definition_5_3_12` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.13 Proposition, the hyperbolic plane is isotropic, p. 166 | `proposition_5_3_13`, `proposition_5_3_13_disc` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.14 Lemma, moving two points to a diameter, p. 166 | `lemma_5_3_14` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.15 Exercise, transitivity of the motions on rays, p. 166 | `exercise_5_3_15_1`, `exercise_5_3_15_2`, `exercise_5_3_15_3` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.16 Definition, fully homogeneous spaces, p. 166 | `definition_5_3_16` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.17 Exercise, a homogeneous plane that is not fully homogeneous, p. 167 | `exercise_5_3_17` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.18 Exercise, the hyperbolic plane is fully homogeneous, p. 167 | `exercise_5_3_18`, `exercise_5_3_18_triangle` | [`Section3Motions.lean`](MetricGeometry/Chapter5/Section3Motions.lean) |
| 5.3.19 Lemma, lines are shortest paths, p. 167 | `lemma_5_3_19`, `lemma_5_3_19_segment`, `lemma_5_3_19_line` | [`Section3Lines.lean`](MetricGeometry/Chapter5/Section3Lines.lean) |
| 5.3.20 Exercise, the parallel axiom does not hold, p. 167 | `exercise_5_3_20` | [`Section3Lines.lean`](MetricGeometry/Chapter5/Section3Lines.lean) |
| 5.3.21 Exercise, a perpendicular that does not meet a line, p. 168 | `exercise_5_3_21` | [`Section3Lines.lean`](MetricGeometry/Chapter5/Section3Lines.lean) |
| Section 5.3, asymptotic lines form an equivalence relation, p. 169 | `statement_asymptotic_equivalence` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| Section 5.3, the hyperbolic plane with its ideal boundary, pp. 168–169 | `statement_ideal_boundary_disc` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| Section 5.3, the ideal boundary in the upper half-plane, p. 169 | `statement_ideal_boundary_halfPlane` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| Section 5.3, angles at points that tend to infinity, p. 169 | `statement_angle_tendsto_zero` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| 5.3.22 Exercise, asymptotic lines, p. 169 | `exercise_5_3_22_1`, `exercise_5_3_22_1_halfPlane`, `exercise_5_3_22_2`, `exercise_5_3_22_3`, `exercise_5_3_22_3_neg` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| 5.3.23 Exercise, convergence to points at infinity, p. 169 | `exercise_5_3_23` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| Section 5.3, the asymptotic line through a point, p. 170 | `statement_existsUnique_asymptotic_line` | [`Section3IdealBoundary.lean`](MetricGeometry/Chapter5/Section3IdealBoundary.lean) |
| 5.3.24 Definition, horocycles, p. 170 | `IsHorocycle`, `isHorocycle_iff` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.25 Exercise, horocycles in the two models, p. 170 | `exercise_5_3_25_halfPlane`, `exercise_5_3_25_disc` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.26 Exercise, Busemann functions, p. 170 | `exercise_5_3_26` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| Section 5.3, circles that converge to a horocycle, p. 170 | `statement_level_curves` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.27 Exercise, level sets of Busemann functions are horocycles, p. 170 | `exercise_5_3_27`, `exercise_5_3_27_formula` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.28 Exercise, horoballs as unions of balls, p. 170 | `exercise_5_3_28`, `exercise_5_3_28_closedBall` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.29 Exercise, Busemann functions of Euclidean spaces, p. 170 | `exercise_5_3_29` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| 5.3.30 Exercise, horocyclic coordinates, p. 171 | `exercise_5_3_30` | [`Section3Horocycles.lean`](MetricGeometry/Chapter5/Section3Horocycles.lean) |
| Section 5.3, normalized distance functions, p. 171 | `statement_normalizedDist`, `statement_isometric_embedding`, `statement_uniform_limit` | [`Section3BusemannCompactification.lean`](MetricGeometry/Chapter5/Section3BusemannCompactification.lean) |
| Section 5.3, the Busemann compactification, pp. 171–172 | `statement_busemann_compactification` | [`Section3BusemannCompactification.lean`](MetricGeometry/Chapter5/Section3BusemannCompactification.lean) |
| Section 5.3, the ray boundary, p. 172 | `statement_ray_boundary` | [`Section3BusemannCompactification.lean`](MetricGeometry/Chapter5/Section3BusemannCompactification.lean) |
| 5.3.31 Exercise, the Busemann compactification of several spaces, p. 172 | `exercise_5_3_31_1_euclidean`, `exercise_5_3_31_1_freeGroup`, `exercise_5_3_31_2`, `exercise_5_3_31_3`, `exercise_5_3_31_4` | [`Section3BusemannCompactification.lean`](MetricGeometry/Chapter5/Section3BusemannCompactification.lean) |
| 5.3.32 Theorem, the formula of Gauss and Bonnet, p. 172 | `theorem_5_3_32_hyperbolic`, `theorem_5_3_32_ideal`, `theorem_5_3_32_spherical`, `theorem_5_3_32_angle_hyperbolic`, `theorem_5_3_32_angle_spherical` | [`Section3GaussBonnet.lean`](MetricGeometry/Chapter5/Section3GaussBonnet.lean) |
| 5.3.33 Exercise, the area of convex polygons, p. 173 | `exercise_5_3_33_hyperbolic`, `exercise_5_3_33_spherical` | [`Section3GaussBonnet.lean`](MetricGeometry/Chapter5/Section3GaussBonnet.lean) |
| 5.3.34 Exercise, the area of hyperbolic triangles is at most `π`, p. 174 | `exercise_5_3_34`, `exercise_5_3_34_triangle` | [`Section3GaussBonnet.lean`](MetricGeometry/Chapter5/Section3GaussBonnet.lean) |
| 5.3.35 Remark, a principle on analytic dependence on the curvature, p. 174 | `remark_5_3_35_coefficient`, `remark_5_3_35` | [`Section3GaussBonnet.lean`](MetricGeometry/Chapter5/Section3GaussBonnet.lean) |
| Section 5.3, triangles with equal angles are congruent, p. 175 | `section_5_3_5_congruence` | [`Section3GaussBonnet.lean`](MetricGeometry/Chapter5/Section3GaussBonnet.lean) |
| Section 5.3, curves of geodesic curvature zero, p. 176 | `section_5_3_5_curvature_zero` | [`Section3ConstantCurvature.lean`](MetricGeometry/Chapter5/Section3ConstantCurvature.lean) |
| Section 5.4, the Carnot–Carathéodory metric, p. 179 | `carnotCaratheodory_distance_lt_iff` | [`Section4Distance.lean`](MetricGeometry/Chapter5/Section4Distance.lean) |
| 5.4.1 Exercise, the distance as a limit of Riemannian distances, p. 179 | `exercise_5_4_1`, `exercise_5_4_1_euclidean` | [`Section4Distance.lean`](MetricGeometry/Chapter5/Section4Distance.lean) |
| 5.4.2 Exercise, admissible paths with `z' = x y'`, p. 180 | `exercise_5_4_2` | [`Section4Examples.lean`](MetricGeometry/Chapter5/Section4Examples.lean) |
| 5.4.3 Definition, the Lie bracket, p. 182 | `definition_5_4_3`, `remark_5_4_3` | [`Section4LieBracket.lean`](MetricGeometry/Chapter5/Section4LieBracket.lean) |
| 5.4.4 Definition, the bracket by a quadrilateral of flows, p. 182 | `definition_5_4_4`, `definition_5_4_4_flow` | [`Section4BallBox.lean`](MetricGeometry/Chapter5/Section4BallBox.lean) |
| 5.4.5 Definition, the Lie bracket as a Lie derivative, p. 182 | `definition_5_4_5` | [`Section4LieBracket.lean`](MetricGeometry/Chapter5/Section4LieBracket.lean) |
| 5.4.6 Theorem, Chow and Rashevsky in dimension three, p. 183 | `theorem_5_4_6` | [`Section4ChowRashevsky.lean`](MetricGeometry/Chapter5/Section4ChowRashevsky.lean) |
| 5.4.7 Exercise, smooth admissible paths, p. 184 | `exercise_5_4_7` | [`Section4ChowRashevsky.lean`](MetricGeometry/Chapter5/Section4ChowRashevsky.lean) |
| 5.4.8 Exercise, examples for the theorem of Chow and Rashevsky, p. 184 | `exercise_5_4_8_1`, `exercise_5_4_8_2`, `exercise_5_4_8_3`, `exercise_5_4_8_3_circle`, `exercise_5_4_8_3_bicycle`, `exercise_5_4_8_4` | [`Section4Examples.lean`](MetricGeometry/Chapter5/Section4Examples.lean), [`Section4Rotations.lean`](MetricGeometry/Chapter5/Section4Rotations.lean) |
| 5.4.9 Exercise, the general theorem of Chow and Rashevsky, p. 184 | `exercise_5_4_9`, `exercise_5_4_9_distribution`, `exercise_5_4_9_distance` | [`Section4ChowRashevsky.lean`](MetricGeometry/Chapter5/Section4ChowRashevsky.lean) |
| 5.4.10 Theorem, the ball-box theorem, p. 185 | `theorem_5_4_10`, `example_5_4_10` | [`Section4BallBox.lean`](MetricGeometry/Chapter5/Section4BallBox.lean) |
| 5.4.11 Exercise, Hausdorff dimension of sub-Riemannian metrics, p. 187 | `exercise_5_4_11`, `example_5_4_11` | [`Section4BallBox.lean`](MetricGeometry/Chapter5/Section4BallBox.lean) |
| Section 5.4, the distance of the Heisenberg group, p. 188 | `heisenberg_dist_lt_iff` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| 5.4.12 Exercise, lifts of paths define diffeomorphisms of the fibre, p. 189 | `exercise_5_4_12` | [`Section4HeisenbergHolonomy.lean`](MetricGeometry/Chapter5/Section4HeisenbergHolonomy.lean) |
| 5.4.13 Exercise, the holonomy group, p. 189 | `exercise_5_4_13`, `exercise_5_4_13_concatenation` | [`Section4HeisenbergHolonomy.lean`](MetricGeometry/Chapter5/Section4HeisenbergHolonomy.lean) |
| 5.4.14 Exercise, holonomy by translations in the example, p. 189 | `exercise_5_4_14` | [`Section4HeisenbergHolonomy.lean`](MetricGeometry/Chapter5/Section4HeisenbergHolonomy.lean) |
| 5.4.15 Exercise, the curvature form, p. 190 | `exercise_5_4_15` | [`Section4HeisenbergHolonomy.lean`](MetricGeometry/Chapter5/Section4HeisenbergHolonomy.lean) |
| 5.4.16 Exercise, holonomy of closed curves by the curvature, p. 190 | `exercise_5_4_16`, `exercise_5_4_16_example` | [`Section4HeisenbergHolonomy.lean`](MetricGeometry/Chapter5/Section4HeisenbergHolonomy.lean) |
| 5.4.17 Exercise, shortest paths of the Heisenberg group, p. 191 | `exercise_5_4_17`, `exercise_5_4_17_projection`, `exercise_5_4_17_splitting` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| 5.4.18 Exercise, the distance formula of the Heisenberg group, p. 191 | `exercise_5_4_18`, `exercise_5_4_18_ball_box` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| 5.4.19 Exercise, comparison with the left invariant Riemannian distance, p. 192 | `exercise_5_4_19`, `exercise_5_4_19_bounded` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| 5.4.20 Exercise, dilations of the Heisenberg group, p. 193 | `exercise_5_4_20`, `exercise_5_4_20_length` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| Section 5.4, the asymptotic cone of the Heisenberg group, p. 193 | `heisenberg_asymptoticCone_riemannian` | [`Section4Heisenberg.lean`](MetricGeometry/Chapter5/Section4Heisenberg.lean) |
| 5.5.1 Definition, Riemannian volume, p. 193 | `definition_5_5_1` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.2 Definition, the Jacobian, p. 194 | `definition_5_5_2` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.3 Remark, the Jacobian as a determinant, p. 194 | `remark_5_5_3` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.4 Theorem, the change of variables formula, p. 195 | `theorem_5_5_4` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.5 Theorem, the volume in coordinates, p. 196 | `theorem_5_5_5` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.6 Theorem, characterization of the Riemannian volume, p. 196 | `theorem_5_5_6`, `theorem_5_5_6_locality` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.7 Theorem, differentiability of Lipschitz maps, p. 196 | `theorem_5_5_7` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.8 Theorem, the area formula for Lipschitz maps, p. 197 | `theorem_5_5_8` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.9 Corollary, the volume of Lipschitz images, p. 197 | `corollary_5_5_9` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.10 Proposition, the Jacobian and Lipschitz constants of the coordinates, p. 197 | `proposition_5_5_10` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.5.11 Proposition, the Hausdorff measure of a Finsler metric, p. 198 | `proposition_5_5_11` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.12 Proposition, Finsler volumes and volumes of normed spaces, p. 199 | `proposition_5_5_12` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.14 Example, the comass, p. 200 | `example_5_5_14` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.15 Example, inscribed and circumscribed Riemannian volumes, p. 200 | `example_5_5_15`, `example_5_5_15_euclideanNorms`, `example_5_5_15_manifolds`, `example_5_5_15_circumscribed` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.16 Example, the Holmes–Thompson volume, p. 200 | `example_5_5_16`, `example_5_5_16_symplectic` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.17 Exercise, the Finsler volumes are different, p. 201 | `exercise_5_5_17`, `exercise_5_5_17_dimension_one` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.18 Theorem, two Finsler volumes differ by a bounded factor, p. 201 | `theorem_5_5_18`, `theorem_5_5_18_sharp` | [`Section5FinslerVolumes.lean`](MetricGeometry/Chapter5/Section5FinslerVolumes.lean) |
| 5.5.19 Lemma, affine cubes and the unit ball of a norm, p. 201 | `lemma_5_5_19` | [`Section5RiemannianVolume.lean`](MetricGeometry/Chapter5/Section5RiemannianVolume.lean) |
| 5.6.1 Definition, regular points and regular values, p. 202 | `definition_5_6_1_point`, `definition_5_6_1`, `remark_5_6_1_dense`, `remark_5_6_1_finite` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.3 Proposition, the parity of the fibres, p. 203 | `proposition_5_6_3` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.4 Definition and 5.6.2 Definition, the degree modulo 2, p. 203 | `definition_5_6_4`, `definition_5_6_4_exists` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.5 Proposition, homotopy invariance of the degree modulo 2, p. 203 | `proposition_5_6_5`, `remark_5_6_5` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.6 Proposition, the degree for manifolds with boundary, p. 203 | `proposition_5_6_6`, `proposition_5_6_6_homotopy` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.7 Proposition, maps of nonzero degree are surjective, p. 204 | `proposition_5_6_7` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.8 Remark, the integer valued degree, p. 204 | `remark_5_6_8`, `remark_5_6_8_homotopic`, `remark_5_6_8_surjective`, `remark_5_6_8_mod_two` | [`Section6Degree.lean`](MetricGeometry/Chapter5/Section6Degree.lean) |
| 5.6.9 Theorem, the inequality of Besikovitch, p. 205 | `theorem_5_6_9`, `theorem_5_6_9_metric` | [`Section6Besikovitch.lean`](MetricGeometry/Chapter5/Section6Besikovitch.lean) |
| 5.6.11 Exercise, the area of a sphere with four points, p. 206 | `exercise_5_6_11` | [`Section6Surfaces.lean`](MetricGeometry/Chapter5/Section6Surfaces.lean) |
| 5.6.12 Exercise, the area of projective planes, p. 206 | `exercise_5_6_12_quarter`, `exercise_5_6_12` | [`Section6Surfaces.lean`](MetricGeometry/Chapter5/Section6Surfaces.lean) |
| 5.6.14 Exercise, the area of tori, p. 206 | `exercise_5_6_14` | [`Section6Surfaces.lean`](MetricGeometry/Chapter5/Section6Surfaces.lean) |
| 5.6.15 Remark, the flat torus of the hexagonal lattice, p. 206 | `example_5_6_15` | [`Section6HexagonalTorus.lean`](MetricGeometry/Chapter5/Section6HexagonalTorus.lean) |
| 5.6.16 Exercise, metrics on the cube with large volume, p. 207 | `exercise_5_6_16` | [`Section6Besikovitch.lean`](MetricGeometry/Chapter5/Section6Besikovitch.lean) |

### Chapter 6

Curvature of Riemannian metrics, 42 of 44 numbered items: geodesics of conformal metrics; covariant
derivatives; geodesics and the first variation of length; the curvature operator and the sectional curvature,
with the curvature of products (6.3.16); Jacobi fields, equidistant curves and the evolution of their geodesic
curvature (6.4.7); the distortion of the exponential map; surfaces of constant curvature; the comparison
theorem of Rauch for surfaces (6.5.1); and the comparison of small triangles in every dimension (6.5.6). The
library has the theorem of Rauch for manifolds of every dimension.

**Not formalized:** 6.3.15, the curvature as the Gaussian curvature of a surface section; 6.3.17, the integral
formula of Gauss and Bonnet.

| Book | Lean | File |
|---|---|---|
| 6.1.1 Exercise, geodesics of conformal metrics, p. 213 | `exercise_6_1_1` | [`Section1Conformal.lean`](MetricGeometry/Chapter6/Section1Conformal.lean) |
| 6.2.1 Exercise, commuting fields as differential operators, p. 216 | `exercise_6_2_1` | [`Section2CovariantDerivative.lean`](MetricGeometry/Chapter6/Section2CovariantDerivative.lean) |
| 6.2.2 Exercise, commuting vector fields in the plane, p. 216 | `exercise_6_2_2` | [`Section2CovariantDerivative.lean`](MetricGeometry/Chapter6/Section2CovariantDerivative.lean) |
| 6.2.3 Exercise, derivatives of commuting vector fields, p. 216 | `exercise_6_2_3` | [`Section2CovariantDerivative.lean`](MetricGeometry/Chapter6/Section2CovariantDerivative.lean) |
| 6.2.4 Lemma, existence and uniqueness of the covariant derivative, p. 216 | `lemma_6_2_4` | [`Section2CovariantDerivative.lean`](MetricGeometry/Chapter6/Section2CovariantDerivative.lean) |
| 6.2.5 Exercise, covariant derivatives in polar coordinates, p. 217 | `exercise_6_2_5_sphere`, `exercise_6_2_5_hyperbolic`, `exercise_6_2_5_plane`, `exercise_6_2_5_polar` | [`Section2CovariantDerivative.lean`](MetricGeometry/Chapter6/Section2CovariantDerivative.lean) |
| Section 6.3, the first variation formula (6.7), p. 221 | `first_variation_formula` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.1 Definition, geodesics by the covariant derivative, p. 222 | `definition_6_3_1` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.2 Exercise, equivalence of the definitions of geodesics, p. 222 | `exercise_6_3_2` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.3 Exercise, speed, existence and the Gauss lemma for geodesics, p. 222 | `exercise_6_3_3_speed`, `exercise_6_3_3_existence`, `exercise_6_3_3_gauss` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.4 Exercise, shortest paths to a curve are orthogonal, p. 223 | `exercise_6_3_4` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| Section 6.3, the derivative of the distance to a moving point, p. 223 | `derivative_distance` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.5 Exercise, curvature vector and first variation of length, p. 223 | `exercise_6_3_5_1`, `exercise_6_3_5_2` | [`Section3Geodesics.lean`](MetricGeometry/Chapter6/Section3Geodesics.lean) |
| 6.3.6 Exercise, curves in Euclidean spaces, p. 224 | `exercise_6_3_6_curvature_vector`, `exercise_6_3_6_curvature`, `exercise_6_3_6_first_variation`, `exercise_6_3_6_plane`, `exercise_6_3_6_signed_curvature`, `exercise_6_3_6_closed`, `exercise_6_3_6_simple_closed` | [`Section3PlaneCurves.lean`](MetricGeometry/Chapter6/Section3PlaneCurves.lean) |
| Section 6.3, the curvature operator, p. 224 | `definition_curvatureOperator` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.7 Exercise, commutators of covariant derivatives, p. 224 | `exercise_6_3_7_1`, `exercise_6_3_7_2`, `exercise_6_3_7_2_curvatureOperator` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.8 Exercise, symmetries of the curvature operator, p. 224 | `exercise_6_3_8_1`, `exercise_6_3_8_2` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.9 Exercise, the curvature operator is a tensor, p. 224 | `exercise_6_3_9_1`, `exercise_6_3_9_2` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| Section 6.3, the sectional curvature, pp. 224–225 | `definition_sectionalCurvature` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.10 Exercise, sectional curvature in dimension two, p. 224 | `exercise_6_3_10` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.11 Exercise, curvature of a rescaled metric, p. 225 | `exercise_6_3_11` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.12 Exercise, curvature of the sphere and the hyperbolic plane, p. 225 | `exercise_6_3_12_sphere`, `exercise_6_3_12_hyperbolic`, `exercise_6_3_12` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.13 Exercise, the curvature operator and rotations, p. 225 | `exercise_6_3_13`, `exercise_6_3_13_general` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.14 Exercise, sectional curvature depends only on the plane, p. 225 | `exercise_6_3_14` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.3.16 Exercise, the curvature of products, p. 225 | `exercise_6_3_16`, `exercise_6_3_16_models` | [`Section3Curvature.lean`](MetricGeometry/Chapter6/Section3Curvature.lean) |
| 6.4.1 Definition, Jacobi fields, p. 228 | `definition_6_4_1` | [`Section4JacobiFields.lean`](MetricGeometry/Chapter6/Section4JacobiFields.lean) |
| 6.4.2 Exercise, Jacobi fields from families of geodesics, p. 228 | `exercise_6_4_2` | [`Section4JacobiFields.lean`](MetricGeometry/Chapter6/Section4JacobiFields.lean) |
| 6.4.3 Lemma, derivatives of unit vector fields, p. 228 | `lemma_6_4_3`, `lemma_6_4_3_alongCurve` | [`Section4JacobiFields.lean`](MetricGeometry/Chapter6/Section4JacobiFields.lean) |
| 6.4.4 Exercise, equidistant curves, p. 231 | `exercise_6_4_4`, `exercise_6_4_4_closed`, `exercise_6_4_4_local` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.5 Exercise, first variation for normal variations, p. 231 | `exercise_6_4_5` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.6 Lemma, derivatives of an equidistant variation, p. 231 | `lemma_6_4_6_i`, `lemma_6_4_6_ii`, `lemma_6_4_6_iii`, `lemma_6_4_6_iv` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.7 Lemma, the evolution of the geodesic curvature, p. 233 | `lemma_6_4_7`, `lemma_6_4_7_normal_component` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.8 Exercise, equidistant curves of a plane circle, p. 233 | `exercise_6_4_8` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.9 Exercise, circles in curvature `1` and `-1`, p. 233 | `exercise_6_4_9_hyperbolic`, `exercise_6_4_9_sphere` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.10 Exercise, comparison of the curvatures of equidistant curves, p. 233 | `exercise_6_4_10` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| 6.4.11 Exercise, focal points of plane curves, p. 233 | `exercise_6_4_11` | [`Section4EquidistantCurves.lean`](MetricGeometry/Chapter6/Section4EquidistantCurves.lean) |
| Section 6.4, formula (6.17), the metric near a point, p. 235 | `equation_6_17` | [`Section4JacobiFields.lean`](MetricGeometry/Chapter6/Section4JacobiFields.lean) |
| 6.4.12 Lemma, the distortion of the exponential map, p. 235 | `lemma_6_4_12`, `lemma_6_4_12_order` | [`Section4ConstantCurvature.lean`](MetricGeometry/Chapter6/Section4ConstantCurvature.lean) |
| 6.4.13 Lemma, metrics of equal constant curvature are locally isometric, p. 236 | `lemma_6_4_13`, `lemma_6_4_13_manifolds` | [`Section4ConstantCurvature.lean`](MetricGeometry/Chapter6/Section4ConstantCurvature.lean) |
| 6.4.14 Exercise, local models of surfaces of constant curvature, p. 236 | `exercise_6_4_14` | [`Section4ConstantCurvature.lean`](MetricGeometry/Chapter6/Section4ConstantCurvature.lean) |
| 6.5.1 Theorem, the comparison theorem of Rauch, p. 237 | `theorem_6_5_1` | [`Section5Rauch.lean`](MetricGeometry/Chapter6/Section5Rauch.lean) |
| 6.5.2 Exercise, comparison of two exponential maps, p. 238 | `exercise_6_5_2` | [`Section5Rauch.lean`](MetricGeometry/Chapter6/Section5Rauch.lean) |
| 6.5.3 Exercise, the length of small circles, p. 239 | `exercise_6_5_3` | [`Section5Rauch.lean`](MetricGeometry/Chapter6/Section5Rauch.lean) |
| 6.5.4 Theorem, comparison with a surface of constant curvature, p. 239 | `theorem_6_5_4`, `theorem_6_5_4_radius` | [`Section5SmallTriangles.lean`](MetricGeometry/Chapter6/Section5SmallTriangles.lean) |
| 6.5.5 Exercise, comparison of circles by geodesic curvature, p. 239 | `exercise_6_5_5` | [`Section5EquidistantCircles.lean`](MetricGeometry/Chapter6/Section5EquidistantCircles.lean) |
| 6.5.6 Theorem, comparison of small triangles, p. 240 | `theorem_6_5_6_le`, `theorem_6_5_6_ge` | [`Section5SmallTriangles.lean`](MetricGeometry/Chapter6/Section5SmallTriangles.lean) |
| 6.5.7 Exercise, angles and angle sums of small triangles, p. 240 | `exercise_6_5_7_i`, `exercise_6_5_7_ii` | [`Section5SmallTriangles.lean`](MetricGeometry/Chapter6/Section5SmallTriangles.lean) |

### Chapter 7

Space of metric spaces, 69 of 81 numbered items: uniform convergence; the Lipschitz distance (7.2.4); the
Hausdorff distance with the theorem of Blaschke (7.3.8); the Gromov–Hausdorff distance by isometric copies in
a common space and by correspondences (7.3.25); convergence, with Gromov's compactness theorem and its
converse (7.4.15); limits of length spaces and of finite graphs; continuous approximations and fundamental
groups of limits.

**Not formalized:** 7.1.2 and 7.1.3; 7.5.3 and 7.5.4, on surfaces that converge to a segment, a disc or a
sphere; 7.5.6, finite graphs embedded in the space; 7.5.12–7.5.18, on limits of discs, spheres and balls. Of
7.1.1 only the statement on the length is included, not the one on curvature, and of 7.2.3 not the remark on
families that are only continuous.

| Book | Lean | File |
|---|---|---|
| 7.1.1 Remark, semi-continuity of the length, p. 246 | `remark_7_1_1` | [`Section1Convergence.lean`](MetricGeometry/Chapter7/Section1Convergence.lean) |
| 7.1.4 Definition, the distortion of a map, p. 249 | `definition_7_1_4` | [`Section1Convergence.lean`](MetricGeometry/Chapter7/Section1Convergence.lean) |
| 7.1.5 Definition, uniform convergence of metric spaces, p. 249 | `definition_7_1_5` | [`Section1Convergence.lean`](MetricGeometry/Chapter7/Section1Convergence.lean) |
| 7.1.6 Exercise, uniform convergence by metrics on one space, p. 249 | `exercise_7_1_6`, `exercise_7_1_6_topology` | [`Section1Convergence.lean`](MetricGeometry/Chapter7/Section1Convergence.lean) |
| 7.1.7 Exercise, a distance for uniform convergence, p. 249 | `exercise_7_1_7` | [`Section1Convergence.lean`](MetricGeometry/Chapter7/Section1Convergence.lean) |
| 7.2.1 Definition, the Lipschitz distance, p. 250 | `definition_7_2_1` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.2 Example, convergence of Finsler structures, p. 250 | `example_7_2_2` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.3 Example, convergence of families of surfaces, p. 250 | `example_7_2_3` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.4 Theorem, properties of the Lipschitz distance, p. 250 | `theorem_7_2_4_one_le`, `theorem_7_2_4`, `theorem_7_2_4_compact` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.5 Remark, the number of isometry classes of compact spaces, p. 251 | `remark_7_2_5`, `remark_7_2_5_card` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.6 Exercise, Lipschitz convergence implies uniform convergence, p. 251 | `exercise_7_2_6` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.7 Exercise, convergence of finite metric spaces, p. 251 | `exercise_7_2_7` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.2.8 Remark, uniform convergence without Lipschitz convergence, p. 251 | `remark_7_2_8` | [`Section2LipschitzDistance.lean`](MetricGeometry/Chapter7/Section2LipschitzDistance.lean) |
| 7.3.1 Definition, the Hausdorff distance, p. 252 | `definition_7_3_1` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.2 Exercise, equivalent forms of the Hausdorff distance, p. 252 | `exercise_7_3_2_1`, `exercise_7_3_2_2`, `exercise_7_3_2_3` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.3 Proposition, the Hausdorff distance is a semi-metric, p. 252 | `proposition_7_3_3` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.4 Exercise, Hausdorff limits as sets of limit points, p. 253 | `exercise_7_3_4` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.5 Exercise, monotone sequences of closed sets, p. 253 | `exercise_7_3_5` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.6 Exercise, Hausdorff limits of convex sets, p. 253 | `exercise_7_3_6` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.7 Proposition, completeness of the space of closed subsets, p. 253 | `proposition_7_3_7` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.8 Theorem, Blaschke's theorem, p. 253 | `theorem_7_3_8` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.9 Remark, compactness for convex subsets of a ball, p. 254 | `remark_7_3_9` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.10 Definition, the Gromov–Hausdorff distance, p. 254 | `definition_7_3_10` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.11 Example, the distance from a net, p. 255 | `example_7_3_11` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.12 Remark, semi-metrics on the disjoint union, p. 255 | `remark_7_3_12` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.13 Exercise, bounded spaces have finite distance, p. 255 | `exercise_7_3_13` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.14 Exercise, the distance and the diameters, p. 255 | `exercise_7_3_14`, `exercise_7_3_14_ediam` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.15 Exercise, the distance from a point, p. 255 | `exercise_7_3_15` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.16 Proposition, the triangle inequality, p. 255 | `proposition_7_3_16` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.17 Definition, correspondences, p. 256 | `definition_7_3_17` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.18 Example, the correspondence of a surjective map, p. 256 | `example_7_3_18` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.19 Example, correspondences from two surjective maps, p. 257 | `example_7_3_19` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.20 Exercise, all correspondences come from two maps, p. 257 | `exercise_7_3_20` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.21 Definition, the distortion of a correspondence, p. 257 | `definition_7_3_21` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.22 Exercise, the distortion of the correspondence of a map, p. 257 | `exercise_7_3_22` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.23 Exercise, the distortion for two maps, p. 257 | `exercise_7_3_23` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.24 Exercise, correspondences without distortion are isometries, p. 257 | `exercise_7_3_24` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.25 Theorem, the Gromov–Hausdorff distance by correspondences, p. 257 | `theorem_7_3_25`, `theorem_7_3_25_iff` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.26 Exercise, composition of correspondences, p. 258 | `exercise_7_3_26` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.27 Definition, `ε`-isometries, p. 258 | `definition_7_3_27` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.28 Corollary, the distance and `ε`-isometries, p. 258 | `corollary_7_3_28_1`, `corollary_7_3_28_2` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.29 Remark, `ε`-isometries need not be continuous, p. 259 | `remark_7_3_29` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.30 Theorem, a metric on isometry classes of compact spaces, p. 259 | `theorem_7_3_30` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.3.31 Exercise, spaces at distance zero, p. 260 | `exercise_7_3_31` | [`Section3GromovHausdorffDistance.lean`](MetricGeometry/Chapter7/Section3GromovHausdorffDistance.lean) |
| 7.4.1 Example, Hausdorff and Gromov–Hausdorff convergence, p. 260 | `example_7_4_1`, `example_7_4_1_converse` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.2 Example, uniform convergence implies Gromov–Hausdorff convergence, p. 260 | `example_7_4_2` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.3 Example, Lipschitz convergence implies Gromov–Hausdorff convergence, p. 260 | `example_7_4_3` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.4 Example, uniform limits of metrics on a set, p. 260 | `example_7_4_4`, `example_7_4_4_finite` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.5 Exercise, limits of spaces with `N` points, p. 261 | `exercise_7_4_5`, `exercise_7_4_5_card` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.6 Exercise, convergence to a point, p. 261 | `exercise_7_4_6` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.7 Exercise, convergence to a finite space, p. 261 | `exercise_7_4_7_1`, `exercise_7_4_7_2` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.8 Exercise, three notions of convergence for finite spaces, p. 261 | `exercise_7_4_8` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.9 Example, compact spaces as limits of finite spaces, p. 261 | `example_7_4_9` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.10 Definition, `(ε, δ)`-approximations, p. 262 | `definition_7_4_10` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.11 Proposition, the distance and `(ε, δ)`-approximations, p. 262 | `proposition_7_4_11_1`, `proposition_7_4_11_2` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.12 Proposition, convergence by finite nets, p. 262 | `proposition_7_4_12`, `proposition_7_4_12_card` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.13 Definition, uniformly totally bounded families, p. 263 | `definition_7_4_13` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.14 Exercise, bounds of the diameters for length spaces, p. 264 | `exercise_7_4_14` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.15 Theorem, Gromov's compactness theorem, p. 264 | `theorem_7_4_15`, `theorem_7_4_15_iff` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.4.16 Exercise, small nets in Riemannian manifolds, p. 265 | `exercise_7_4_16` | [`Section4RiemannianNets.lean`](MetricGeometry/Chapter7/Section4RiemannianNets.lean) |
| 7.4.17 Exercise, flat tori without a convergent subsequence, p. 265 | `exercise_7_4_17` | [`Section4Convergence.lean`](MetricGeometry/Chapter7/Section4Convergence.lean) |
| 7.5.1 Theorem, limits of length spaces, p. 265 | `theorem_7_5_1`, `theorem_7_5_1_isClosed` | [`Section5LengthSpaces.lean`](MetricGeometry/Chapter7/Section5LengthSpaces.lean) |
| 7.5.2 Exercise, spheres without a small ball, p. 266 | `exercise_7_5_2_metric`, `exercise_7_5_2_1`, `exercise_7_5_2_2` | [`Section5LengthSpaces.lean`](MetricGeometry/Chapter7/Section5LengthSpaces.lean) |
| 7.5.5 Proposition, length spaces as limits of finite graphs, pp. 266–267 | `proposition_7_5_5` | [`Section5LengthSpaces.lean`](MetricGeometry/Chapter7/Section5LengthSpaces.lean) |
| 7.5.7 Exercise, limits of graphs with bounded size, p. 268 | `exercise_7_5_7_1`, `exercise_7_5_7_2` | [`Section5LengthSpaces.lean`](MetricGeometry/Chapter7/Section5LengthSpaces.lean) |
| 7.5.8 Exercise, continuous approximations and limits of simple spaces, p. 268 | `exercise_7_5_8_g`, `exercise_7_5_8_f`, `exercise_7_5_8_e_ball`, `exercise_7_5_8_e_sphere`, `exercise_7_5_8_e_torus`, `exercise_7_5_8_a`, `exercise_7_5_8_b`, `exercise_7_5_8_c`, `exercise_7_5_8_d` | [`Section5Topology.lean`](MetricGeometry/Chapter7/Section5Topology.lean) |
| 7.5.9 Exercise, spaces near the circle are not simply connected, p. 268 | `exercise_7_5_9` | [`Section5Topology.lean`](MetricGeometry/Chapter7/Section5Topology.lean) |
| 7.5.10 Remark, simply connected spaces that converge to a circle, p. 269 | `remark_7_5_10` | [`Section5Topology.lean`](MetricGeometry/Chapter7/Section5Topology.lean) |
| 7.5.11 Exercise, fundamental groups of limits, p. 269 | `exercise_7_5_11`, `exercise_7_5_11_simplyConnected` | [`Section5Topology.lean`](MetricGeometry/Chapter7/Section5Topology.lean) |

### Chapter 8

Large-scale geometry, 95 of 100 numbered items: pointed convergence with the compactness theorem (8.1.10);
tangent cones and asymptotic cones; quasi-isometries, word metrics and the lemma of Švarc and Milnor (8.3.19);
Gromov hyperbolic spaces with the Morse lemma (8.4.20), hyperbolic groups and the linear isoperimetric
inequality; periodic metrics, among them the theorem of D. Burago that a periodic length metric has bounded
difference from its stable norm (8.5.9), and the asymptotic volume (8.5.18, 8.5.20).

**Not formalized:** 8.4.21, hyperbolicity by the stability of quasi-geodesics; 8.4.29, an isoperimetric
inequality for Riemannian manifolds; 8.5.15, 8.5.16 and 8.5.19, on Riemannian periodic metrics. Of 8.3.20 the
first statement is included, and of 8.4.27 and 8.4.31 one implication: hyperbolic groups have these
properties.

| Book | Lean | File |
|---|---|---|
| 8.1.1 Definition, convergence of pointed spaces, p. 272 | `definition_8_1_1` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.2 Exercise, pointed convergence of compact spaces, p. 272 | `exercise_8_1_2_1`, `exercise_8_1_2_1_of_isLengthSpace`, `exercise_8_1_2_1_unbounded`, `exercise_8_1_2_2` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.3 Exercise, convergence of balls, p. 273 | `exercise_8_1_3` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.4 Exercise, balls that do not converge, p. 273 | `exercise_8_1_4` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.5 Exercise, balls that do not determine a point, p. 273 | `exercise_8_1_5`, `exercise_8_1_5_consequence` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.6 Definition, isometries of pointed spaces, p. 273 | `definition_8_1_6` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.7 Theorem, uniqueness of pointed limits, p. 273 | `theorem_8_1_7` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.8 Exercise, limits of boundedly compact spaces, p. 274 | `exercise_8_1_8` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.9 Theorem, pointed limits of length spaces, p. 274 | `theorem_8_1_9` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.1.10 Theorem, the compactness theorem for pointed spaces, p. 274 | `theorem_8_1_10` | [`Section1PointedConvergence.lean`](MetricGeometry/Chapter8/Section1PointedConvergence.lean) |
| 8.2.1 Definition, cones as scale invariant spaces, p. 275 | `definition_8_2_1` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.2 Definition, the Gromov–Hausdorff tangent cone, p. 275 | `definition_8_2_2` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.3 Exercise, limits of rescaled spaces, p. 275 | `exercise_8_2_3` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.4 Exercise, tangent cones of Riemannian manifolds, p. 275 | `exercise_8_2_4` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.5 Exercise, tangent cones of convex sets, p. 276 | `exercise_8_2_5` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.6 Remark, tangent cones and spaces of directions, p. 276 | `remark_8_2_6`, `remark_8_2_6_information`, `remark_8_2_6_alexandrov` | [`Section2SpaceOfDirections.lean`](MetricGeometry/Chapter8/Section2SpaceOfDirections.lean), [`Section2SpaceOfDirectionsBelow.lean`](MetricGeometry/Chapter8/Section2SpaceOfDirectionsBelow.lean) |
| 8.2.7 Definition, the asymptotic cone, p. 276 | `definition_8_2_7`, `definition_8_2_7_isScaleInvariant` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.8 Proposition, independence of the reference point, p. 276 | `proposition_8_2_8` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.9 Exercise, asymptotic cones of convex sets, p. 276 | `exercise_8_2_9` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.10 Exercise, asymptotic cones and finite distance, p. 276 | `exercise_8_2_10`, `exercise_8_2_10_cone` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.11 Exercise, the asymptotic cone of the grid, p. 276 | `exercise_8_2_11` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.12 Exercise, asymptotic cones of word metrics on `ℤⁿ`, p. 276 | `exercise_8_2_12`, `exercise_8_2_12_norm` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.2.13 Exercise, the hyperbolic plane has no asymptotic cone, p. 277 | `exercise_8_2_13` | [`Section2Cones.lean`](MetricGeometry/Chapter8/Section2Cones.lean) |
| 8.3.1 Definition, quasi-isometric spaces, p. 277 | `definition_8_3_1` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.2 Definition, nets and separated nets, p. 278 | `definition_8_3_2`, `definition_8_3_2_separated`, `definition_8_3_2_exists` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.3 Definition, quasi-isometries, p. 278 | `definition_8_3_3` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.4 Proposition, quasi-isometric spaces and nets, p. 279 | `proposition_8_3_4` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.5 Corollary, an equivalence relation, p. 279 | `corollary_8_3_5` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.6 Example, Euclidean spaces of different dimensions, p. 279 | `example_8_3_6_net`, `example_8_3_6`, `example_8_3_6_hyperbolicSpace` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.7 Exercise, hyperbolic spaces of different dimensions, p. 279 | `exercise_8_3_7` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.8 Exercise, orbits as nets and co-bounded actions, p. 280 | `exercise_8_3_8` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.9 Exercise, orbit metrics of two points, p. 281 | `exercise_8_3_9` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.10 Exercise, orbits of co-compact actions, p. 281 | `exercise_8_3_10` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.11 Example, word metrics as orbit metrics, p. 281 | `example_8_3_11_cayleyGraph`, `example_8_3_11` | [`Section3CayleyGraphs.lean`](MetricGeometry/Chapter8/Section3CayleyGraphs.lean), [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.12 Definition, the metric on the fundamental group, p. 281 | `definition_8_3_12`, `definition_8_3_12_metricSpace` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.13 Exercise, the fundamental group as an orbit, p. 281 | `exercise_8_3_13`, `exercise_8_3_13_metricSpace` | [`Section3OrbitMetrics.lean`](MetricGeometry/Chapter8/Section3OrbitMetrics.lean) |
| 8.3.14 Remark, metrics on groups of deck transformations, p. 282 | `remark_8_3_14_isRegular`, `remark_8_3_14` | [`Section3RegularCoverings.lean`](MetricGeometry/Chapter8/Section3RegularCoverings.lean) |
| 8.3.15 Example, free groups with two and three generators, p. 282 | `example_8_3_15`, `example_8_3_15_int` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.16 Exercise, a quasi-isometry of free groups, p. 282 | `exercise_8_3_16` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.17 Exercise, free groups are quasi-isometric, p. 282 | `exercise_8_3_17`, `exercise_8_3_17_one` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.18 Proposition, word metrics are bi-Lipschitz equivalent, p. 283 | `proposition_8_3_18` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.19 Theorem, word metrics and orbit metrics (Švarc–Milnor), p. 283 | `theorem_8_3_19`, `theorem_8_3_19_orbit` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.20 Corollary, spaces with co-compact actions of one group, p. 283 | `corollary_8_3_20_wordDist`, `corollary_8_3_20` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.21 Remark, actions with finite stabilizers, p. 284 | `remark_8_3_21` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.3.22 Exercise, left-invariant metrics on finitely generated groups, p. 284 | `exercise_8_3_22` | [`Section3QuasiIsometries.lean`](MetricGeometry/Chapter8/Section3QuasiIsometries.lean) |
| 8.4.1 Definition, hyperbolicity by triangles, p. 285 | `definition_8_4_1` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.2 Lemma, a neighbourhood of a side, p. 285 | `lemma_8_4_2` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.3 Lemma and 8.4.4 Exercise, two sides of a triangle near their vertex, p. 286 | `lemma_8_4_3` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.5 Exercise, a criterion for hyperbolicity, p. 287 | `exercise_8_4_5` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.6 Definition, hyperbolicity by Gromov products, p. 287 | `definition_8_4_6`, `definition_8_4_6_iff` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.7 Exercise, the hyperbolic plane, p. 287 | `exercise_8_4_7` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.8 Exercise, spaces of negative curvature are hyperbolic, p. 287 | `exercise_8_4_8`, `exercise_8_4_8_better` | [`Section4NegativeCurvature.lean`](MetricGeometry/Chapter8/Section4NegativeCurvature.lean) |
| 8.4.9 Exercise, the Euclidean plane is not hyperbolic, p. 287 | `exercise_8_4_9` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.10 Lemma, four points of a `0`-hyperbolic space, p. 287 | `lemma_8_4_10` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.11 Lemma, four points of a `δ`-hyperbolic space, p. 288 | `lemma_8_4_11` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.12 Exercise, `0`-hyperbolic length spaces are trees, p. 288 | `exercise_8_4_12` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.13 Definition, subcones at infinity, p. 288 | `definition_8_4_13` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.14 Lemma, subcones at infinity of hyperbolic spaces, p. 288 | `lemma_8_4_14_finite`, `lemma_8_4_14`, `lemma_8_4_14_disconnected`, `lemma_8_4_14_asymptoticCone` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.15 Lemma, approximation of finite subsets by trees, p. 288 | `lemma_8_4_15` | [`Section4GromovHyperbolicity.lean`](MetricGeometry/Chapter8/Section4GromovHyperbolicity.lean) |
| 8.4.16 Theorem, hyperbolicity under bi-Lipschitz equivalence, p. 289 | `theorem_8_4_16` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.17 Corollary, hyperbolicity under quasi-isometries, p. 289 | `corollary_8_4_17`, `corollary_8_4_17_absGraph` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.18 Definition, quasi-geodesics, p. 290 | `definition_8_4_18`, `definition_8_4_18_one` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.19 Definition, quasi-geodesic stability, p. 290 | `definition_8_4_19` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.20 Theorem, the Morse lemma, p. 290 | `theorem_8_4_20`, `theorem_8_4_20_constant` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.22 Lemma, the length of paths outside a ball, p. 291 | `lemma_8_4_22`, `lemma_8_4_22_quasiGeodesic` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.23 Exercise, two hyperbolic rays that diverge, pp. 291–292 | `exercise_8_4_23` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.24 Lemma, projections to a segment, p. 292 | `lemma_8_4_24`, `lemma_8_4_24_strict` | [`Section4MorseLemma.lean`](MetricGeometry/Chapter8/Section4MorseLemma.lean) |
| 8.4.25 Definition, hyperbolic groups, p. 294 | `definition_8_4_25_distance`, `definition_8_4_25_cayleyGraph`, `definition_8_4_25`, `definition_8_4_25_independent` | [`Section3CayleyGraphs.lean`](MetricGeometry/Chapter8/Section3CayleyGraphs.lean), [`Section4HyperbolicGroups.lean`](MetricGeometry/Chapter8/Section4HyperbolicGroups.lean) |
| 8.4.26 Exercise, trees and free groups are hyperbolic, p. 294 | `exercise_8_4_26_tree`, `exercise_8_4_26_freeGroup` | [`Section4HyperbolicGroups.lean`](MetricGeometry/Chapter8/Section4HyperbolicGroups.lean) |
| 8.4.27 Definition, subcones at infinity of hyperbolic groups, p. 294 | `definition_8_4_27` | [`Section4HyperbolicGroups.lean`](MetricGeometry/Chapter8/Section4HyperbolicGroups.lean) |
| 8.4.28 Theorem, fundamental groups of negatively curved spaces, p. 295 | `theorem_8_4_28` | [`Section4NegativeCurvature.lean`](MetricGeometry/Chapter8/Section4NegativeCurvature.lean) |
| Section 8.4, simple modifications of words, p. 296 | `simpleModification_iff` | [`Section4IsoperimetricInequality.lean`](MetricGeometry/Chapter8/Section4IsoperimetricInequality.lean) |
| 8.4.30 Definition, linear isoperimetric inequality for groups, p. 296 | `definition_8_4_30` | [`Section4IsoperimetricInequality.lean`](MetricGeometry/Chapter8/Section4IsoperimetricInequality.lean) |
| 8.4.31 Definition, hyperbolic groups satisfy a linear isoperimetric inequality, p. 297 | `definition_8_4_31` | [`Section4IsoperimetricInequality.lean`](MetricGeometry/Chapter8/Section4IsoperimetricInequality.lean) |
| 8.4.32 Exercise, a hyperbolic group with six generators, p. 298 | `exercise_8_4_32` | [`Section4HyperbolicGroups.lean`](MetricGeometry/Chapter8/Section4HyperbolicGroups.lean) |
| 8.4.33 Exercise, isoperimetric inequality in negative curvature, p. 298 | `exercise_8_4_33` | [`Section4IsoperimetricInequality.lean`](MetricGeometry/Chapter8/Section4IsoperimetricInequality.lean) |
| 8.5.1 Proposition, the limit of `d(0, n v) / n`, p. 299 | `proposition_8_5_1` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.2 Lemma, subadditive sequences, p. 299 | `lemma_8_5_2` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.3 Proposition, the stable norm, p. 299 | `proposition_8_5_3` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.4 Theorem, the stable norm at large distances, p. 300 | `theorem_8_5_4_periodic`, `theorem_8_5_4_1`, `theorem_8_5_4_2` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean), [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.5 Remark, stable norms of orbits, pp. 300–301 | `remark_8_5_5_1`, `remark_8_5_5_2` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.6 Remark, the rate of convergence to the stable norm, p. 301 | `remark_8_5_6`, `remark_8_5_6_quotient`, `remark_8_5_6_cone` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.7 Exercise, the stable norm of a word metric, p. 301 | `exercise_8_5_7` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.8 Exercise, word metrics are close to their stable norm, p. 301 | `exercise_8_5_8` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.9 Remark, periodic metrics are close to their stable norm, p. 301 | `remark_8_5_9_word`, `remark_8_5_9` | [`Section5StableNorm.lean`](MetricGeometry/Chapter8/Section5StableNorm.lean) |
| 8.5.10 Theorem, minimal lengths of multiples in the plane, p. 302 | `theorem_8_5_10` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean) |
| 8.5.11 Remark, minimal closed curves in the torus, p. 302 | `remark_8_5_11`, `remark_8_5_11_exists` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean) |
| 8.5.12 Corollary, the stable norm by minimal lengths, p. 303 | `corollary_8_5_12` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean) |
| 8.5.13 Corollary, the bounded difference from the stable norm, p. 303 | `corollary_8_5_13_of_any_dimension`, `corollary_8_5_13` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean) |
| 8.5.14 Lemma, loops in the torus with multiple rotation vector, p. 303 | `lemma_8_5_14` | [`Section5PlanarMetrics.lean`](MetricGeometry/Chapter8/Section5PlanarMetrics.lean) |
| 8.5.17 Definition, the asymptotic volume, p. 304 | `definition_8_5_17` | [`Section5AsymptoticVolume.lean`](MetricGeometry/Chapter8/Section5AsymptoticVolume.lean) |
| 8.5.18 Proposition, existence of the asymptotic volume, p. 305 | `proposition_8_5_18`, `proposition_8_5_18_of_invariant_measure` | [`Section5AsymptoticVolume.lean`](MetricGeometry/Chapter8/Section5AsymptoticVolume.lean) |
| 8.5.20 Theorem, a lower bound for the asymptotic volume, p. 305 | `theorem_8_5_20` | [`Section5VolumeGrowth.lean`](MetricGeometry/Chapter8/Section5VolumeGrowth.lean) |
| 8.5.21 Exercise, a bound by the stable norm, p. 306 | `exercise_8_5_21` | [`Section5VolumeGrowth.lean`](MetricGeometry/Chapter8/Section5VolumeGrowth.lean) |
| 8.5.22 Exercise, metrics with large asymptotic volume, p. 306 | `exercise_8_5_22` | [`Section5VolumeGrowth.lean`](MetricGeometry/Chapter8/Section5VolumeGrowth.lean) |

### Chapter 9

Spaces of curvature bounded above, 75 of 90 numbered items: normal balls and the extension of geodesics;
Riemannian manifolds (9.1.10); Reshetnyak's gluing theorem (9.1.21); tangent cones and spaces of directions;
Hadamard spaces with the theorem of Cartan and Hadamard (9.2.2), convex functions, barycenters and the ideal
boundary, without local compactness; the flat strip theorem (9.2.29) and the splitting theorem (9.2.31);
fundamental groups with the theorem of Preissmann (9.3.3) and flat tori (9.3.5); and semi-dispersing billiards
in Euclidean spaces.

**Not formalized:** 9.1.6, planar sets; 9.1.8, the complement of a ball has curvature at most `1`;
9.1.11–9.1.13, metrics on surfaces; 9.1.14, warped products over concave functions; 9.1.23, Reshetnyak's
majorization theorem; the examples and remarks 9.1.31, 9.1.33, 9.1.34, 9.1.37, 9.1.41 and 9.1.47; 9.4.2;
9.4.5, a bound for the number of all collisions. The remark 9.1.42 is included without its sentence on lower
curvature bounds, and 9.1.22 without infinite chains of spaces. The bound 9.4.4 is included for two walls, and
of 9.4.6 the example of three balls with four collisions without the upper bound. Billiards in curved
manifolds are not included.

| Book | Lean | File |
|---|---|---|
| 9.1.1 Definition, spaces of curvature at most `k`, p. 308 | `definition_9_1_1` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean) |
| 9.1.2 Definition, curvature bounds by approximate midpoints, p. 309 | `definition_9_1_2` | [`Section1ApproximateMidpoints.lean`](MetricGeometry/Chapter9/Section1ApproximateMidpoints.lean) |
| 9.1.3 Proposition, equivalence of the two definitions, p. 309 | `proposition_9_1_3`, `proposition_9_1_3_complete`, `proposition_9_1_3_of_curvatureLE` | [`Section1ApproximateMidpoints.lean`](MetricGeometry/Chapter9/Section1ApproximateMidpoints.lean) |
| 9.1.4 Example, open subsets and Euclidean spaces, p. 310 | `example_9_1_4`, `example_9_1_4_euclidean`, `example_9_1_4_discs` | [`Section1Examples.lean`](MetricGeometry/Chapter9/Section1Examples.lean) |
| 9.1.5 Example, direct products, p. 310 | `example_9_1_5`, `example_9_1_5_negative` | [`Section1Examples.lean`](MetricGeometry/Chapter9/Section1Examples.lean) |
| 9.1.7 Example, the complement of a ball in `ℝ³`, p. 311 | `example_9_1_7` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean) |
| 9.1.9 Example, circular cones in space, p. 311 | `example_9_1_9`, `example_9_1_9_completion` | [`Section1Cones.lean`](MetricGeometry/Chapter9/Section1Cones.lean) |
| 9.1.10 Example, Riemannian manifolds and sectional curvature, p. 311 | `example_9_1_10`, `example_9_1_10_ge`, `example_9_1_10_surface` | [`Section1RiemannianManifolds.lean`](MetricGeometry/Chapter9/Section1RiemannianManifolds.lean) |
| 9.1.15 Definition, normal balls and the convexity radius, p. 312 | `definition_9_1_15`, `definition_9_1_15_radius`, `definition_9_1_15_compact`, `riemannianManifold_normalBalls` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean), [`Section1RiemannianManifolds.lean`](MetricGeometry/Chapter9/Section1RiemannianManifolds.lean) |
| 9.1.16 Proposition, normal balls are convex, p. 312 | `proposition_9_1_16` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean) |
| 9.1.17 Proposition, shortest paths in normal balls, p. 313 | `proposition_9_1_17_1`, `proposition_9_1_17_2`, `proposition_9_1_17_3`, `proposition_9_1_17_4`, `proposition_9_1_17_5` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean) |
| 9.1.18 Remark, contractibility of normal balls, p. 313 | `remark_9_1_18`, `remark_9_1_18_universalCovering` | [`Section1NormalBalls.lean`](MetricGeometry/Chapter9/Section1NormalBalls.lean) |
| 9.1.19 Proposition, the case of equality in the triangle comparison, p. 314 | `proposition_9_1_19`, `proposition_9_1_19_model`, `proposition_9_1_19_flat`, `definition_vertexAngle` | [`Section1Rigidity.lean`](MetricGeometry/Chapter9/Section1Rigidity.lean) |
| 9.1.20 Exercise, inequalities for triangles in nonpositive curvature, p. 315 | `exercise_9_1_20`, `exercise_9_1_20_equality` | [`Section1Rigidity.lean`](MetricGeometry/Chapter9/Section1Rigidity.lean) |
| 9.1.21 Theorem, Reshetnyak's gluing theorem, p. 316 | `theorem_9_1_21_metric`, `theorem_9_1_21`, `theorem_9_1_21_locallyConvex` | [`Section1Gluing.lean`](MetricGeometry/Chapter9/Section1Gluing.lean) |
| 9.1.22 Remark, gluing several spaces, p. 316 | `remark_9_1_22`, `remark_9_1_22_finite`, `remark_9_1_22_family` | [`Section1Gluing.lean`](MetricGeometry/Chapter9/Section1Gluing.lean) |
| 9.1.24 Definition, geodesics that can be extended, p. 317 | `definition_9_1_24` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.25 Proposition, punctured balls at the end of a geodesic, p. 317 | `proposition_9_1_25` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.26 Example, the cone over the line, p. 317 | `example_9_1_26` | [`Section1Cones.lean`](MetricGeometry/Chapter9/Section1Cones.lean) |
| 9.1.27 Exercise, boundary points and extension of geodesics, p. 317 | `exercise_9_1_27_1`, `exercise_9_1_27_2` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.28 Proposition, extension of geodesics in complete spaces, p. 317 | `proposition_9_1_28` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.29 Definition, geodesically complete spaces, p. 318 | `definition_9_1_29` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.30 Corollary, a uniform length of extended shortest paths, p. 318 | `corollary_9_1_30` | [`Section1Extension.lean`](MetricGeometry/Chapter9/Section1Extension.lean) |
| 9.1.32 Example, the bouquet of the segments `[0, 1/i]`, p. 318 | `example_9_1_32`, `example_9_1_32_ends`, `example_9_1_32_origin`, `example_9_1_32_short_geodesics`, `example_9_1_32_not_corollary_9_1_30` | [`Section1BouquetOfSegments.lean`](MetricGeometry/Chapter9/Section1BouquetOfSegments.lean) |
| 9.1.35 Exercise, compactness of the space of directions, p. 319 | `exercise_9_1_35` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.36 Example, directions of the bouquet of segments, p. 319 | `example_9_1_36`, `example_9_1_36_not_compact` | [`Section1BouquetOfSegments.lean`](MetricGeometry/Chapter9/Section1BouquetOfSegments.lean) |
| 9.1.38 Definition, locally intrinsic metrics, p. 319 | `definition_9_1_38` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.39 Lemma, the angle metric on directions is locally intrinsic, p. 320 | `lemma_9_1_39`, `lemma_9_1_39_balls` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.40 Remark, compact directions and the tangent cone, p. 321 | `remark_9_1_40` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.42 Remark, small neighbourhoods and the tangent cone, p. 321 | `remark_9_1_42` | [`Section1CombTree.lean`](MetricGeometry/Chapter9/Section1CombTree.lean) |
| 9.1.43 Remark, the exponential map for curvature bounded below, p. 322 | `remark_9_1_43` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.44 Theorem, tangent cones have nonpositive curvature, p. 322 | `theorem_9_1_44`, `theorem_9_1_44_global` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.45 Corollary, spaces of directions have curvature at most `1`, p. 323 | `corollary_9_1_45`, `corollary_9_1_45_global`, `corollary_9_1_45_intrinsic` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.46 Proposition, completeness of the set of directions, p. 323 | `proposition_9_1_46`, `proposition_9_1_46_surjective` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.1.48 Theorem, tangent cones as Gromov–Hausdorff limits, p. 323 | `theorem_9_1_48`, `theorem_9_1_48_unique` | [`Section1TangentCones.lean`](MetricGeometry/Chapter9/Section1TangentCones.lean) |
| 9.2.1 Definition, Hadamard spaces, p. 324 | `definition_9_2_1`, `definition_9_2_1_universalCover` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.2 Theorem, the theorem of Cartan and Hadamard, p. 325 | `theorem_9_2_2`, `theorem_9_2_2_shortest` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.3 Lemma, convexity of the distance of two geodesics, p. 326 | `lemma_9_2_3` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.4 Lemma, geodesics near a given geodesic, p. 326 | `lemma_9_2_4` | [`Section2NearbyGeodesics.lean`](MetricGeometry/Chapter9/Section2NearbyGeodesics.lean) |
| 9.2.5 Remark, continuous dependence on the end point, p. 326 | `remark_9_2_5` | [`Section2NearbyGeodesics.lean`](MetricGeometry/Chapter9/Section2NearbyGeodesics.lean) |
| 9.2.6 Remark, a construction of nearby geodesics, p. 328 | `remark_9_2_6_exists`, `remark_9_2_6` | [`Section2NearbyGeodesics.lean`](MetricGeometry/Chapter9/Section2NearbyGeodesics.lean) |
| 9.2.7 Remark, geodesics with a common starting point, p. 328 | `remark_9_2_7`, `remark_9_2_7_example` | [`Section2NearbyGeodesics.lean`](MetricGeometry/Chapter9/Section2NearbyGeodesics.lean) |
| 9.2.8 Corollary, unique geodesic loops in homotopy classes, p. 329 | `corollary_9_2_8`, `corollary_9_2_8_shortest` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.9 Theorem, the globalization theorem for Hadamard spaces, p. 329 | `theorem_9_2_9` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.10 Remark, globalization with unique shortest paths, p. 330 | `remark_9_2_10` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.11 Remark, nonpositive curvature in the large, p. 331 | `remark_9_2_11` | [`Section2HadamardSpaces.lean`](MetricGeometry/Chapter9/Section2HadamardSpaces.lean) |
| 9.2.12 Definition, convex functions, p. 331 | `definition_9_2_12`, `definition_9_2_12_midpoint` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.13 Proposition, the distance of two geodesics is convex, p. 331 | `proposition_9_2_13` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.14 Corollary, the distance from a point is convex, p. 331 | `corollary_9_2_14` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.15 Corollary, the distance from a convex set is convex, p. 331 | `corollary_9_2_15` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.16 Corollary, displacement functions are convex, p. 332 | `corollary_9_2_16` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.17 Definition, `l`-convex functions, p. 332 | `definition_9_2_17` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.18 Proposition, the midpoint criterion for `l`-convex functions, p. 332 | `proposition_9_2_18` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.19 Theorem, Hadamard spaces by squares of distances, p. 333 | `theorem_9_2_19_1`, `theorem_9_2_19_2` | [`Section2ConvexFunctions.lean`](MetricGeometry/Chapter9/Section2ConvexFunctions.lean) |
| 9.2.20 Proposition, minimum points of `l`-convex functions, p. 333 | `proposition_9_2_20` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| 9.2.21 Definition, barycenters, p. 334 | `definition_9_2_21` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| 9.2.22 Exercise, continuity of the barycenter, p. 334 | `exercise_9_2_22_continuous`, `exercise_9_2_22_lipschitz` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| 9.2.23 Definition, circumcenters, p. 334 | `definition_9_2_23` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| 9.2.24 Proposition, existence and uniqueness of the circumcenter, p. 334 | `proposition_9_2_24` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| 9.2.25 Exercise, continuity of the circumcenter, p. 334 | `exercise_9_2_25`, `exercise_9_2_25_estimate` | [`Section2MinimumPoints.lean`](MetricGeometry/Chapter9/Section2MinimumPoints.lean) |
| Section 9.2, lines and rays as isometric embeddings, p. 335 | `definition_line`, `definition_ray` | [`Section2ParallelRays.lean`](MetricGeometry/Chapter9/Section2ParallelRays.lean) |
| 9.2.26 Definition, parallel rays and lines, p. 335 | `definition_9_2_26`, `definition_9_2_26_equivalence` | [`Section2ParallelRays.lean`](MetricGeometry/Chapter9/Section2ParallelRays.lean) |
| 9.2.27 Exercise, parallel curves and the Hausdorff distance, p. 335 | `exercise_9_2_27_rays`, `exercise_9_2_27_lines`, `exercise_9_2_27_orientation` | [`Section2ParallelRays.lean`](MetricGeometry/Chapter9/Section2ParallelRays.lean) |
| 9.2.28 Proposition, the parallel ray through a point, p. 335 | `proposition_9_2_28` | [`Section2ParallelRays.lean`](MetricGeometry/Chapter9/Section2ParallelRays.lean) |
| Section 9.2, the ideal boundary, pp. 335–336 | `definition_ideal_boundary`, `statement_ideal_boundary` | [`Section2ParallelRays.lean`](MetricGeometry/Chapter9/Section2ParallelRays.lean) |
| 9.2.29 Theorem, the flat strip theorem, p. 336 | `theorem_9_2_29_1`, `theorem_9_2_29_2`, `statement_9_2_29_rectangle` | [`Section2FlatStrips.lean`](MetricGeometry/Chapter9/Section2FlatStrips.lean), [`Section2FlatQuadrangles.lean`](MetricGeometry/Chapter9/Section2FlatQuadrangles.lean) |
| 9.2.30 Lemma, quadrangles with angle sum `2π`, p. 336 | `lemma_9_2_30`, `lemma_9_2_30_sum_le` | [`Section2FlatQuadrangles.lean`](MetricGeometry/Chapter9/Section2FlatQuadrangles.lean) |
| 9.2.31 Theorem, splitting of Hadamard spaces, p. 337 | `theorem_9_2_31_parallel_set`, `theorem_9_2_31_1`, `theorem_9_2_31_2` | [`Section2FlatQuadrangles.lean`](MetricGeometry/Chapter9/Section2FlatQuadrangles.lean), [`Section2FlatStrips.lean`](MetricGeometry/Chapter9/Section2FlatStrips.lean) |
| 9.3.1 Theorem, fixed points of finite groups, p. 339 | `theorem_9_3_1` | [`Section3FundamentalGroups.lean`](MetricGeometry/Chapter9/Section3FundamentalGroups.lean) |
| 9.3.2 Corollary, the fundamental group is torsion free, p. 339 | `corollary_9_3_2`, `corollary_9_3_2_infinite` | [`Section3FundamentalGroups.lean`](MetricGeometry/Chapter9/Section3FundamentalGroups.lean) |
| 9.3.3 Theorem, the theorem of Preissmann, p. 339 | `theorem_9_3_3_closed_geodesic`, `theorem_9_3_3` | [`Section3FundamentalGroups.lean`](MetricGeometry/Chapter9/Section3FundamentalGroups.lean) |
| 9.3.4 Corollary, abelian subgroups in negative curvature, p. 340 | `corollary_9_3_4` | [`Section3FundamentalGroups.lean`](MetricGeometry/Chapter9/Section3FundamentalGroups.lean) |
| 9.3.5 Theorem, flat tori and abelian subgroups, p. 340 | `theorem_9_3_5_rank`, `theorem_9_3_5`, `theorem_9_3_5_commute` | [`Section3FlatTori.lean`](MetricGeometry/Chapter9/Section3FlatTori.lean) |
| Section 9.4, systems of balls as billiards, p. 342 | `text_9_4_balls` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| Section 9.4, the elastic collision of two balls, p. 342 | `text_9_4_collision` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| 9.4.1 Definition, semi-dispersing billiards and trajectories, p. 343 | `definition_9_4_1`, `definition_9_4_1_smooth`, `definition_9_4_1_piecewise`, `definition_9_4_1_length` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| Section 9.4, the development of a trajectory, p. 345 | `text_9_4_development` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| 9.4.3 Exercise, the nondegeneracy condition for systems of balls, p. 347 | `exercise_9_4_3` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| 9.4.4 Theorem, a uniform bound for the number of collisions, p. 347 | `theorem_9_4_4`, `theorem_9_4_4_explicit` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| Section 9.4, the length of a trajectory, p. 348 | `text_9_4_length` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |
| 9.4.6 Exercise, collisions of two and three balls, p. 347 | `exercise_9_4_6_le`, `exercise_9_4_6_exists`, `exercise_9_4_6_three` | [`Section4Billiards.lean`](MetricGeometry/Chapter9/Section4Billiards.lean) |

### Chapter 10

Spaces of curvature bounded below, 77 of 106 numbered items: Alexandrov spaces and the quadruple condition;
quotients, cones and suspensions; Toponogov's theorem without local compactness (10.3.1); the splitting
theorem (10.5.1); the inequalities of Gromov and Bishop (10.6.6, 10.6.8); limits and Gromov's compactness
theorem (10.7.2); strainers, by which the Hausdorff dimension is an integer or infinite (10.8.2) and a
finite-dimensional space contains an open dense manifold (10.8.3); tangent cones and spaces of directions
(10.9.3, 10.9.6); and regular points (10.8.4, 10.9.16).

**Not formalized:** 10.2.6 and 10.2.7, on convex surfaces; 10.4.4, the theorem of Berger; the remarks 10.5.2,
10.5.7 and 10.5.8; 10.6.7, a comparison of spheres; 10.6.12–10.6.15, on equality, Ricci curvature and rough
dimension; 10.7.5; 10.8.7, 10.8.8, 10.9.8 and 10.9.9; and the 13 items of Section 10.10, a survey of further
results. The remark 10.9.18 is included without the convexity of the set of `ε`-regular points.

| Book | Lean | File |
|---|---|---|
| Section 10.1, Alexandrov spaces and equivalent definitions, pp. 351–352 | `definition_alexandrov_space`, `definition_alexandrov_space_local`, `definition_alexandrov_space_tfae` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean), [`Section4Diameter.lean`](MetricGeometry/Chapter10/Section4Diameter.lean) |
| 10.1.1 Proposition, the quadruple condition, p. 353 | `proposition_10_1_1` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean) |
| 10.1.2 Exercise, geodesics do not branch, p. 353 | `exercise_10_1_2` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean) |
| 10.1.3 Exercise, the sum of three angles, p. 353 | `exercise_10_1_3`, `exercise_10_1_3_curvature` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean) |
| 10.1.4 Exercise, shortest paths that form the angle zero, p. 354 | `exercise_10_1_4` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean) |
| 10.1.5 Exercise, shortest paths with two common points, p. 354 | `exercise_10_1_5` | [`Section1QuadrupleCondition.lean`](MetricGeometry/Chapter10/Section1QuadrupleCondition.lean) |
| 10.2.1 Example, direct products, p. 354 | `example_10_2_1`, `example_10_2_1_positive` | [`Section2Products.lean`](MetricGeometry/Chapter10/Section2Products.lean) |
| 10.2.2 Example, the `k`-cone, p. 354 | `example_10_2_2`, `example_10_2_2_poles`, `example_10_2_2_formulas`, `example_10_2_2_spheres`, `example_10_2_2_directions` | [`Section2Cones.lean`](MetricGeometry/Chapter10/Section2Cones.lean) |
| 10.2.3 Theorem, curvature of the `k`-cone, p. 355 | `theorem_10_2_3_1`, `theorem_10_2_3_2`, `theorem_10_2_3_2_of_dist_le`, `theorem_10_2_3` | [`Section2ConeCurvature.lean`](MetricGeometry/Chapter10/Section2ConeCurvature.lean) |
| Section 10.2, formula (10.2), the distance of two orbits, p. 356 | `formula_10_2` | [`Section2Quotients.lean`](MetricGeometry/Chapter10/Section2Quotients.lean) |
| 10.2.4 Proposition, quotients by groups of isometries, p. 356 | `proposition_10_2_4`, `proposition_10_2_4_quadruple`, `proposition_10_2_4_alexandrov` | [`Section2Quotients.lean`](MetricGeometry/Chapter10/Section2Quotients.lean) |
| Section 10.2, quotients of spheres, p. 356 | `statement_sphere_quotient` | [`Section2Quotients.lean`](MetricGeometry/Chapter10/Section2Quotients.lean) |
| Section 10.2, the antipodal quotient has nonnegative curvature, p. 356 | `statement_antipodal_quotient` | [`Section2Quotients.lean`](MetricGeometry/Chapter10/Section2Quotients.lean) |
| 10.2.5 Exercise, the quotient of `ℝ³` by the antipodal map, p. 356 | `exercise_10_2_5_not_manifold`, `exercise_10_2_5_cone`, `exercise_10_2_5_projective_plane` | [`Section2Quotients.lean`](MetricGeometry/Chapter10/Section2Quotients.lean) |
| 10.3.1 Theorem, Toponogov's theorem, p. 360 | `theorem_10_3_1`, `theorem_10_3_1_geodesic`, `theorem_10_3_1_locallyCompact`, `theorem_10_3_1_quadruple` | [`Section3Globalization.lean`](MetricGeometry/Chapter10/Section3Globalization.lean) |
| 10.3.2 Remark, perimeters of triangles in positive curvature, p. 360 | `remark_10_3_2`, `remark_10_3_2_perimeter_eq` | [`Section3Globalization.lean`](MetricGeometry/Chapter10/Section3Globalization.lean) |
| 10.4.1 Theorem, the bound for the diameter, p. 364 | `theorem_10_4_1` | [`Section4Diameter.lean`](MetricGeometry/Chapter10/Section4Diameter.lean) |
| 10.4.2 Corollary, the bound for the perimeters of triangles, p. 365 | `corollary_10_4_2` | [`Section4Diameter.lean`](MetricGeometry/Chapter10/Section4Diameter.lean) |
| 10.4.3 Exercise, spaces of diameter `π` are suspensions, p. 365 | `exercise_10_4_3`, `exercise_10_4_3_of_not_circle`, `exercise_10_4_3_circle`, `exercise_10_4_3_iff` | [`Section4Suspensions.lean`](MetricGeometry/Chapter10/Section4Suspensions.lean) |
| 10.4.5 Exercise, spaces of radius `π` are spheres, p. 366 | `exercise_10_4_5_radius`, `exercise_10_4_5_1`, `exercise_10_4_5_2` | [`Section4Radius.lean`](MetricGeometry/Chapter10/Section4Radius.lean) |
| 10.5.1 Theorem, the splitting theorem, p. 366 | `theorem_10_5_1` | [`Section5Splitting.lean`](MetricGeometry/Chapter10/Section5Splitting.lean) |
| 10.5.3 Definition, parallel lines, p. 366 | `definition_10_5_3` | [`Section5Splitting.lean`](MetricGeometry/Chapter10/Section5Splitting.lean) |
| 10.5.4 Lemma, angles with a line are comparison angles, p. 367 | `lemma_10_5_4` | [`Section5Splitting.lean`](MetricGeometry/Chapter10/Section5Splitting.lean) |
| 10.5.5 Corollary, triangles with a side on a line, p. 367 | `corollary_10_5_5_1`, `corollary_10_5_5_2` | [`Section5Splitting.lean`](MetricGeometry/Chapter10/Section5Splitting.lean) |
| 10.5.6 Lemma, uniqueness and transitivity of parallel lines, p. 367 | `lemma_10_5_6_1`, `lemma_10_5_6_2` | [`Section5Splitting.lean`](MetricGeometry/Chapter10/Section5Splitting.lean) |
| 10.6.1 Theorem, homogeneity of the dimension, p. 369 | `theorem_10_6_1` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.2 Lemma, homotheties and distances, p. 370 | `lemma_10_6_2_one`, `lemma_10_6_2_two`, `lemma_10_6_2_exists` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.3 Exercise, dimension in connected spaces with a local bound, p. 371 | `exercise_10_6_3` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.4 Remark, homogeneity without local compactness, p. 371 | `remark_10_6_4` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.5 Corollary, open sets have the same dimension, p. 371 | `corollary_10_6_5` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.6 Theorem, the inequality of Gromov and Bishop, p. 371 | `theorem_10_6_6`, `theorem_10_6_6_closedBall`, `theorem_10_6_6_zero` | [`Section6DimensionVolume.lean`](MetricGeometry/Chapter10/Section6DimensionVolume.lean) |
| 10.6.8 Theorem, Bishop's inequality, p. 374 | `theorem_10_6_8`, `theorem_10_6_8_local` | [`Section6BishopInequality.lean`](MetricGeometry/Chapter10/Section6BishopInequality.lean) |
| 10.6.9 Corollary, the volume in positive curvature, p. 374 | `corollary_10_6_9` | [`Section6BishopInequality.lean`](MetricGeometry/Chapter10/Section6BishopInequality.lean) |
| 10.6.10 Proposition, volume ratios of concentric balls, p. 374 | `proposition_10_6_10`, `proposition_10_6_10_space_forms` | [`Section6BishopInequality.lean`](MetricGeometry/Chapter10/Section6BishopInequality.lean) |
| 10.6.11 Lemma, the logarithmic map does not decrease distances, p. 375 | `lemma_10_6_11`, `lemma_10_6_11_exists` | [`Section6BishopInequality.lean`](MetricGeometry/Chapter10/Section6BishopInequality.lean) |
| 10.7.1 Proposition, limits of Alexandrov spaces, p. 376 | `proposition_10_7_1`, `proposition_10_7_1_compact`, `proposition_10_7_1_local`, `proposition_10_7_1_quadruple`, `proposition_10_7_1_pointed`, `proposition_10_7_1_pointed_quadruple`, `proposition_10_7_1_isClosed` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| Section 10.7, classes of Alexandrov spaces, p. 376 | `definition_alexandrov_classes` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| 10.7.2 Theorem, Gromov's compactness theorem for Alexandrov spaces, p. 376 | `theorem_10_7_2`, `theorem_10_7_2_pos`, `theorem_10_7_2_boundedly_compact`, `theorem_10_7_2_sequences` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| 10.7.3 Proposition, precompactness for dimension `n`, p. 377 | `proposition_10_7_3` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| Section 10.7, the volume of balls is positive and finite, p. 377 | `volume_ball_pos_and_finite` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.7.4 Remark, volumes and numbers of disjoint balls, p. 377 | `remark_10_7_4_volume`, `remark_10_7_4`, `remark_10_7_4_balls` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| 10.7.6 Remark, collapsing sequences, p. 377 | `remark_10_7_6`, `remark_10_7_6_tori` | [`Section7GromovHausdorffLimits.lean`](MetricGeometry/Chapter10/Section7GromovHausdorffLimits.lean) |
| 10.8.2 Theorem, the Hausdorff dimension is an integer or infinite, p. 378 | `theorem_10_8_2` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.3 Theorem, an open dense manifold, p. 378 | `theorem_10_8_3` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.4 Theorem, characterizations of regular points, p. 378 | `theorem_10_8_4` | [`Section8RegularPoints.lean`](MetricGeometry/Chapter10/Section8RegularPoints.lean) |
| 10.8.5 Theorem, regular points are dense, p. 379 | `theorem_10_8_5` | [`Section8RegularPoints.lean`](MetricGeometry/Chapter10/Section8RegularPoints.lean) |
| 10.8.6 Theorem, spaces of directions are Alexandrov spaces, p. 379 | `theorem_10_8_6` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.8.9 Definition, strainers and strained points, p. 381 | `definition_10_8_9` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| Section 10.8, strained points without a parameter, p. 381 | `definition_strained_point` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.10 Remark, mixed comparison angles of a strainer, p. 381 | `remark_10_8_10` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.11 Definition, the strainer number, p. 381 | `definition_10_8_11` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.12 Proposition, properties of strainers, p. 381 | `proposition_10_8_12_one`, `proposition_10_8_12_one_small`, `proposition_10_8_12_two`, `proposition_10_8_12_three` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.13 Lemma, comparison angles near a strained point, p. 382 | `lemma_10_8_13`, `lemma_10_8_13_angle`, `lemma_10_8_13_locally` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.14 Lemma, angles for two strainers, p. 383 | `lemma_10_8_14`, `lemma_10_8_14_locally` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| Section 10.8, formula (10.7), an inequality for plane triangles, p. 384 | `formula_10_7` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.15 Proposition, distance coordinates are open maps, p. 385 | `proposition_10_8_15` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.16 Corollary, strainer number and Hausdorff dimension, p. 386 | `corollary_10_8_16` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.17 Proposition, improving a strainer, p. 387 | `proposition_10_8_17` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.18 Theorem, distance coordinates are bi-Lipschitz charts, p. 387 | `theorem_10_8_18`, `theorem_10_8_18_constant` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.19 Remark, almost isometric coordinates, p. 388 | `remark_10_8_19` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.20 Corollary and 10.8.1 Theorem, finite-dimensional spaces are proper, p. 388 | `corollary_10_8_20` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.21 Corollary and 10.8.22 Exercise, the dimension is the strainer number, p. 389 | `corollary_10_8_21` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.23 Corollary, strained points form a manifold, p. 389 | `corollary_10_8_23` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.24 Corollary, density of `(n, ε)`-strained points, p. 390 | `corollary_10_8_24` | [`Section8Strainers.lean`](MetricGeometry/Chapter10/Section8Strainers.lean) |
| 10.8.25 Corollary, the dimension of limits, p. 390 | `corollary_10_8_25`, `corollary_10_8_25_pointed` | [`Section8Limits.lean`](MetricGeometry/Chapter10/Section8Limits.lean) |
| 10.9.1 Proposition, compactness of the space of directions, p. 390 | `proposition_10_9_1` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.2 Lemma, the number of separated points in a ball, p. 390 | `lemma_10_9_2`, `lemma_10_9_2_explicit` | [`Section9Packing.lean`](MetricGeometry/Chapter10/Section9Packing.lean) |
| 10.9.3 Theorem, the tangent cone, p. 391 | `theorem_10_9_3` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.4 Remark, logarithmic map and angles, p. 392 | `remark_10_9_4_logarithm`, `remark_10_9_4` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.5 Corollary, curvature and dimension of the tangent cone, p. 392 | `corollary_10_9_5` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.6 Corollary, curvature and dimension of the space of directions, p. 393 | `corollary_10_9_6`, `corollary_10_9_6_one` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.7 Definition, regular points, p. 393 | `definition_10_9_7`, `definition_10_9_7_cone`, `definition_10_9_7_dimension` | [`Section9SpacesOfDirections.lean`](MetricGeometry/Chapter10/Section9SpacesOfDirections.lean) |
| 10.9.10 Lemma, orthogonal collections and spheres, p. 393 | `lemma_10_9_10`, `lemma_10_9_10_pair` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.11 Exercise, collections with nonzero determinant, p. 394 | `exercise_10_9_11` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.12 Corollary, regular points by strainers, p. 394 | `corollary_10_9_12` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.13 Corollary, regular points as an intersection of open sets, p. 394 | `corollary_10_9_13` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.14 Lemma, almost orthogonal collections and spheres, p. 395 | `lemma_10_9_14` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.15 Exercise, stability for tangent cones, spheres and radius, pp. 395–396 | `exercise_10_9_15_1`, `exercise_10_9_15_2`, `exercise_10_9_15_3` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.16 Theorem, strained points and regions in `ℝⁿ`, p. 396 | `theorem_10_9_16`, `theorem_10_9_16_explicit` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.17 Corollary, directions close to a sphere, p. 397 | `corollary_10_9_17` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.18 Remark, `ε`-regular points, p. 397 | `remark_10_9_18_strained`, `remark_10_9_18_euclidean`, `remark_10_9_18_dense` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.19 Corollary, neighbourhoods of regular points, p. 397 | `corollary_10_9_19` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |
| 10.9.20 Exercise, balls of almost maximal volume, p. 397 | `exercise_10_9_20` | [`Section9RegularPoints.lean`](MetricGeometry/Chapter10/Section9RegularPoints.lean) |

## Differences from the book

### Chapter 1

**Chapter 1.** *Encoding*: A metric with infinite distances allowed is `EMetricSpace`, a finite metric is
`MetricSpace`, a semi-metric is `PseudoEMetricSpace`.

**1.2.2 Example.** *Correction*: `log |x - y|` is negative for close points, so it is not a metric on the
line; the statement is for `log (1 + |x - y|)`. `example_1_2_2_not_metric` records the first fact.

**1.2.7 Example.** *Correction*: The metric of the dilated space `λX` is `λ` times the metric of `X`; the
factor is missing in the printed formula.

**1.3.2 Exercise.** *Encoding*, part (b): The condition is `|x₁x₂| + r₂ ≤ r₁` with `r₁` finite, instead of a
difference that is not defined for infinite distances.

**1.3.3–1.3.6.** *Encoding* (`exercise_1_3_3`, `exercise_1_3_4`, `definition_1_3_5`, `proposition_1_3_6_1`):
Several metrics on one set are compared by the predicate `IsOpenFor d`, the open sets of the distance function
`d`.

**1.4.1, 1.4.4.** *Encoding* (`definition_1_4_1`, `definition_1_4_4`): `dil f` and `dilAt f x` have values in
`[0, ∞]` and are defined for infinite distances; for finite metrics `dil` is the dilatation of the library.

**1.4.11 Theorem.** *More general*: Seminorms; for definite seminorms these are the statements of the book.

**1.5.4 Exercise.** *Reading*: The sets are nonempty, and the diameters tend to `0`.

**1.5.8 Exercise.** *Reading*: The space is nonempty and has a finite metric. For infinite distances one point
with a finite distance to its image is needed (`exercise_1_5_8_infinite`, with an example).

**1.5.10 Theorem.** *Encoding*: The completion of a space with infinite distances is constructed in the
package, because that of Mathlib is a metric space for finite distances only.

**1.6.2 Exercise.** *Correction by the authors*: The nets are finite.

**1.6.6, 1.6.9, 1.6.10.** *Reading*, for 1.6.6 (3), (7) and 1.6.9 (2) (`proposition_1_6_6_3`,
`proposition_1_6_6_7`, `exercise_1_6_9_2`, `exercise_1_6_10_1`): The sets are nonempty.

**1.6.13 Exercise.** *Correction*: The target has a finite metric. For infinite distances the statement does
not hold, see `exercise_1_6_13_example`.

**1.7.7 Definition.** *Encoding*: Mathlib's `μH[d]` has the constant `1` in the place of `C(d)`. For integers
`n` the measure `μHE[n]` has the constant `C(n)` of the book: the unit cube of `ℝⁿ` has measure `1`
(`theorem_1_7_12_normalized`). Statements that do not depend on the constant are for `μH[d]`.

**1.7.8 Proposition.** *Reading*, part (5): The constant of the homothety is positive.

**1.7.11 Exercise.** *Reading*: The case of the constant `C = 0` with infinite measure, which leads to
`0 · ∞`, is excluded.

**1.7.14 Theorem.** *More general*: The set need not be bounded. The balls have positive radii.

**1.7.21 Exercise.** *Reading*: The space is compact, nonempty and the disjoint union of the pieces; the
dilations are maps of the space into itself. The dimension is finite if there are at least two pieces.
`exercise_1_7_21_warning`: the equation fails without compactness.

### Chapter 2

**Chapter 2, Sections 1–3.** *Encoding*, length structures: A path is a map `γ : ℝ → X` read on an interval
`[a, b]`. The constant paths are admissible and have length `0`; the book uses this for `d(x, x) = 0`.
Condition (4) on the length is the hypothesis `IsCompatible` of the results that use it.

**2.1.6, 2.1.10.** *Reading* (`definition_2_1_6`, `definition_2_1_10`): A shortest path is required for points
at finite distance.

**2.1.7, 2.1.8.** *More general* (`exercise_2_1_7_1`, `exercise_2_1_8`): The length spaces may have infinite
distances.

**2.2.1 Example.** *Reading*: An admissible path is a concatenation of finitely many continuous pieces, each
in a line parallel to an axis.

**2.2.2, 2.2.4, 2.2.5.** *Reading* (`example_2_2_2`, `example_2_2_4`, `example_2_2_5`): Piecewise smooth means
piecewise continuously differentiable.

**2.2.2 Example.** *More general*: Convex subsets of any normed space. The questions on the balls and on
shortest paths of a region are not treated.

**2.2.4, 2.2.5.** *More general* (`example_2_2_4`, `example_2_2_5`): Any normed space, or any
finite-dimensional normed space. In 2.2.5 the function is continuous and positive for `v ≠ 0`, which gives
condition (4).

**2.2.4 Example.** *Restricted*: The factor is continuous and positive. The library definition
`LengthStructure.conformal` allows every factor with values in `[0, ∞]`; condition (4) holds if the factor is
bounded from below by a positive number near each point.

**2.2.6 Remark.** *Reading*: A nonsymmetric length structure has the conditions of 2.1 without the invariance
under the reversal of paths. The remark on walking uphill is an example on the line with the distances
`(1 + c)(y - x)` and `(1 - c)(x - y)`.

**2.2.7 Example.** *Reading*: The space is a metric graph or a metric quotient, and the length of a path is
the one for its metric; the example says that this length is the sum of the lengths of the pieces. The
notebook contains the additional term asked for in the book: the integral over the common line of the number
of the parameters. (addition) One statement for any closed subset of any metric space. The graph has countably
many vertices.

**2.3.3 Exercise.** *Encoding*: The integral has values in `[0, ∞]`, because the norm of a derivative need not
have a finite integral.

**2.3.4 Proposition.** *More general*, part (iv): The paths need not be rectifiable or continuous.

**2.3.6 Exercise.** *Addition*: There is a second statement for the unit sphere of every inner product space
of dimension at least `2`.

**2.3.7 Exercise.** *Addition*: The space is isometric to the disjoint union of real lines, one for each `y`.

**2.3.8, 2.3.9.** *More general* (`exercise_2_3_8`, `exercise_2_3_9`): The common lemmas are for the union of
the segments from `(0, 1)` to any totally disconnected set on the line.

**2.3.11 Exercise.** *More general*: Any real inner product space instead of the plane. In (iii) the bouquet
is the metric quotient, and the map is an isometry; the quotient topology on the union of infinitely many rays
is not metrizable.

**2.3.12 Proposition.** *More general*, part (1): The equality of the two lengths holds for all curves that
are continuous for `d`.

**Chapter 2, Section 4.** *Reading*, 2.4.8–2.4.17: The two points have finite distance.

**2.4.3 Theorem.** *More general*: The equality holds also for admissible paths of infinite length.

**2.4.4 Example.** *Correction*: The values of the function are `f(1, 0) = f(0, 1) = 1/10` and `f(1, 1) = 1`;
the segment has length `1` and the broken lines have length `1/5`. The statement holds for every function with
these values and `f(k v) = |k| f(v)`; one such function is given.

**2.4.5, 2.4.6.** *Reading* (`exercise_2_4_5`, `exercise_2_4_6`): The function `f(x, v)` is continuous on
`Ω × E`, positive for `v ≠ 0`, with `f(x, k v) = |k| f(x, v)`. Admissible paths are piecewise continuously
differentiable.

**2.4.5, 2.4.6.** *More general* (`exercise_2_4_5`, `exercise_2_4_6`): Open subsets of any finite-dimensional
normed space.

**2.4.11, 2.4.13.** *Reading* (`exercise_2_4_11`, `exercise_2_4_13`): The radii of the open balls are
positive.

**2.4.14 Exercise.** *Reading*: `C > 0` if the length space has infinite distances. A function that is
constant on each component, with different values, is locally Lipschitz with `C = 0`. For finite distances
`C = 0` is allowed.

**2.4.18 Exercise.** *Encoding*: A completion is a complete space with an isometric embedding of `X` onto a
dense subset.

**2.4.19 Exercise.** *More general*: The metrics may have infinite values; there is a second statement for
finite metrics.

**2.5.1 Definition.** *Encoding*: A path is a map `ℝ → X` that is read on a nonempty interval, which may be
unbounded or not closed. A curve is an element of the quotient by the generated equivalence relation.

**2.5.6 Exercise.** *Reading*: The paths are defined on compact intervals.

**2.5.7, 2.5.8.** *Correction by the authors* (`definition_2_5_7`, `remark_2_5_8`): The length of the piece on
`[t, t']` is `t' - t`, for `t ≤ t'`.

**2.5.9 Proposition.** *Addition*: There is a second statement for paths on any interval with finite length on
compact pieces.

**2.5.12 Exercise.** *Encoding*: The distance of the length space may have infinite values; the conclusion
excludes them.

**2.5.14 Theorem.** *Reading*: The curves have parametrizations on compact intervals. The limit satisfies the
same bound of the length.

**2.5.15 Definition.** *Correction*: Pieces of a shortest path are shortest paths if its length is finite.

**2.5.17 Proposition.** *More general*: The paths converge pointwise to a continuous path.

**2.5.18 Exercise.** *Addition*: The convergence is uniform. The space is a subset of `ℝ³` with the maximum
metric.

**2.5.19, 2.5.20, 2.5.25.** *Encoding* (`proposition_2_5_19`, `corollary_2_5_20`, `exercise_2_5_25`): The
shortest path is parametrized on `[0, 1]`. In 2.5.19 and 2.5.25 distances may be infinite.

**2.5.22, 2.5.23.** *Encoding* (`proposition_2_5_22`, `theorem_2_5_23`): Distances may be infinite, and the
balls have finite radius.

**2.5.24 Exercise.** *Addition*: The example is the graph with two vertices and edges of length
`1 + 1 / (n + 1)`, `n ∈ ℕ`, between them.

**2.5.26 Exercise.** *Reading*: The answer is no; the example is a comb.

**2.5.27 Definition.** *More general*: The definition is used in every metric space.

**2.5.27 Definition.** *Correction*, natural parametrization: In a length space a geodesic without constant
pieces has a natural parametrization that is a geodesic. For geodesics with constant pieces this need not
hold: a path in the line can stop and then return. This path is a geodesic for the definition, and an example
shows that its natural parametrization is not one.

**2.5.28 Theorem.** *Reading*: The space is nonempty and has finite distances, geodesics and shortest paths
are parametrized by arc length, and a path extends to `a` if it has a limit at `a`.

**2.5.29 Remark.** *Reading*: As in 2.5.28: distances are finite, geodesics and shortest paths on `[0, a)` are
parametrized by arc length.

**2.6.1 Lemma.** *Addition*: There is a second statement for connected subsets.

**2.6.2, 2.6.4.** *Encoding* (`theorem_2_6_2`, `exercise_2_6_4`): Lengths and measures have values in
`[0, ∞]`; the length may be infinite.

**2.6.3 Remark.** *More general*: The path need not be continuous.

**2.7.1 Definition.** *Encoding*: The speed is a relation `HasSpeed γ I t v`: the limit exists and is `v`.

**2.7.2 Exercise.** *More general*: It suffices that the path is differentiable at the parameter `t`, relative
to its interval.

**2.7.4, 2.7.5.** *More general* (`theorem_2_7_4`, `corollary_2_7_5`): In the first case the limit exists and
is `0`, not only the lower limit. The numbers `ε`, `ε'` may be `0`, but not both.

**2.7.4 Theorem.** *Addition*: The speed exists almost everywhere for every curve of finite length, not only
for Lipschitz curves.

**2.7.8 Exercise.** *Reading*: The dilatation is for the restriction to `[t - ε, t + ε] ∩ I`. In (1) the
parameter is an accumulation point of `I`. In (3) the example has dilatation `1` at all parameters and length
less than `1`.

### Chapter 3

**Chapter 3, Section 1.** *Encoding*, also for Section 3.3: Distances have values in `[0, ∞]`. A semi-metric
is a `PseudoEMetricSpace`. Gluing is defined for every relation; a relation and the equivalence relation that
it generates give the same distance.

**3.1.1 Lemma.** *Encoding*: A length structure is unique as a class of admissible paths with their lengths.
The condition on the topology is a separate conclusion, for regular spaces `X`.

**3.1.4 Exercise.** *Addition*: The example is the real line with `|x - y|` and `min (|x - y|, 1)`.

**3.1.5 Proposition.** *Addition*: Distances that are finite stay finite.

**3.1.6 Example.** *More general*: A formula for all distances, for a shift by any real number.

**3.1.8 Exercise.** *Correction*: The point `(x, 0)` is glued to `(x + 1, e^{-(x+1)})`; the print has the
second coordinate `e^{x+1}`, which is outside of the region.

**3.1.8 Exercise.** *Reading*, distances: The region has its intrinsic distance. The diameter is at most `4`.

**3.1.9 Remark.** *Reading*: The gluing is the strip `0 ≤ Re z ≤ 1`, `Im z ≥ 1` of the hyperbolic plane with
the sides glued by the isometry `z ↦ e z + 1`.

**3.1.10, 3.1.11.** *Reading* (`example_3_1_10`, `exercise_3_1_11`): The path of length less than `ε` is a
sequence of finitely many segments; the end of each is glued to the start of the next one.

**3.1.14 Exercise.** *Reading*: The weaker topology means that the bijection from the topological to the
metric quotient is continuous.

**3.1.15 Definition.** *More general*, text: For a bijection between subsets that preserves distances the
pieces are embedded isometrically, with a formula for the other distances.

**3.1.17 Example.** *Correction*: For infinitely many segments the metric quotient is not homeomorphic to the
topological quotient, also if all lengths are `1`: the topological quotient is not first countable at the
common point. The bouquet is compact if and only if the lengths tend to `0`.

**3.1.21 Example.** *More general*: Any group that acts on the plane by isometries.

**3.1.22 Exercise.** *Correction by the authors*, text: The group of rotations is the group of rotations
around a fixed point: the unit circle acts on `ℂ` by multiplication.

**3.1.24 Corollary.** *More general*: The sets need not cover `X`.

**3.1.25 Exercise.** *Correction by the authors*: The semi-metrics on the open sets need not agree on the
intersections or be consistent with the topology.

**3.1.26 Exercise.** *Correction*: The closed balls are compact. For complete spaces the statement does not
hold: `exercise_3_1_26_complete` gives a complete space with two points at distance `1` for all `d_ε` that no
curve of finite length joins.

**3.1.27 Theorem.** *More general*: `X` may be a semi-metric space.

**3.2.2 Exercise.** *Addition*: The torus is glued from nine squares with sides of length `1 / 3`. The library
has the torus of any dimension with `3ⁿ` cubes.

**3.2.4 Definition.** *Correction by the authors*: `P` is a set without a given topology, and the intersection
of two polyhedra is empty or a face of both.

**3.2.4 Definition.** *Encoding*: The polyhedra are listed by types, and each has an injective map from the
polyhedron of its type to `P`. `definition_3_2_4` obtains these data from subsets of `P` with metrics. The
distances have values in `[0, ∞]`.

**3.2.4 Definition.** *More general*: The polyhedra may lie in spheres or hyperbolic spaces; in spheres of
curvature `κ` their points have distances less than `π / √κ`.

**3.2.4 Definition.** *Addition*, properties of the metric: For finitely many isometry types of polyhedra the
glued semi-metric is a metric, the space is complete, and points at finite distance are joined by shortest
paths.

**3.2.4 Definition.** *Reading*, edge lengths, p. 69: The scheme is an abstract simplicial complex, and each
face has the edge lengths of a Euclidean simplex.

**3.2.8 Exercise.** *Encoding*: The simplices have edges of length `√2`, so that the simplex consists of the
families of nonnegative numbers with sum `1` and finite support, for any infinite set of vertices.

**3.2.9 Definition.** *Reading*, dimension one, p. 70: One-dimensional polyhedral spaces with finitely many
isometry types of polyhedra are metric graphs.

**3.2.9 Definition.** *Encoding*: A graph is given by the two ends of each edge and the lengths. Distances
have values in `[0, ∞]`, and edges of length `0` are allowed. The gluing along any relation on the points and
ends of segments is a graph of this form (`definition_3_2_9`).

**3.2.10 Exercise.** *Reading*: The smallest length is attained for finite graphs with positive lengths; for
infinite graphs the distance is the infimum, which need not be attained. For points of edges there are
formulas with the ends of the edge.

**3.2.12 Exercise.** *Correction by the authors*: The topologies agree in the first case, that is, for locally
finite graphs. If all lengths are at least some `ε > 0`, they agree if and only if the graph is locally finite
(`exercise_3_2_12_topology_iff`).

**3.2.15 Exercise.** *Reading*: The interiors of the curves do not meet `V`. Distances may be infinite.

**3.2.16 Exercise.** *Addition*: The example is a compact convex subset of the plane, covered by curves with
common ends.

**3.2.17 Example.** *Reading*: There are edges for the pairs of different points only.

**3.2.18–3.2.23.** *More general* (`remark_3_2_18`, `exercise_3_2_19_int`, `definition_3_2_20`,
`exercise_3_2_21`, `exercise_3_2_22_int`, `exercise_3_2_23`): The set `S` of generators need not be finite or
symmetric, except in 3.2.23, where it is symmetric.

**3.2.19 Exercise.** *Encoding*: There is an edge for each pair of `g ∈ G` and `s ∈ S`, so there are two edges
with the same ends if `s` and `s⁻¹` lie in `S`, and loops if `1 ∈ S`. The library has the edges from `g` to
`g s`; `cayleyGraph_inv` is the isometry `g ↦ g⁻¹` from the graph with the edges from `g` to `s g`.

**3.2.19 Exercise.** *Reading*, part (2): The regular `m`-gon is the circle of length `m`, for all `m ≥ 1`.

**3.2.19 Exercise.** *Reading*, parts (3), (4): The grids have the intrinsic metrics that are induced from the
plane.

**3.2.19 Exercise.** *Addition*, part (5): Any two points are the ends of exactly one arc.

**3.2.20, 3.2.23.** *Reading* (`definition_3_2_20`, `exercise_3_2_23`): For the edges from `g` to `s g` the
distance of `g` and `h` is the length of `g h⁻¹`, for the edges from `g` to `g s` it is the length of `g⁻¹ h`.
Both forms are there.

**3.3.3 Example.** *Reading*: Spheres, cylinder, cone and paraboloid have the intrinsic metrics that are
induced from the Euclidean space.

**3.3.4 Definition.** *More general*: The definition does not ask that the model space is homogeneous. The
cone `x² + y² = c z²`, `z ≥ 0`, is not flat for every `c > 0`.

**3.3.6 Lemma.** *Correction by the authors*: The two functions are semi-metrics. Two points have the same
image in the quotient if and only if one lies in the closure of the orbit of the other, and the points of the
quotient are the orbits if the orbits are closed. Finite distances and intrinsic metrics are not needed.

**3.3.7 Exercise.** *Addition*: The case of the hint: shortest paths in the quotient, if distances of orbits
are attained.

**3.3.9 Example.** *Addition*: The coefficient is `c = 1/3`. For the group of `k ≥ 2` rotations it is
`c = 1 / (k² - 1)`.

**Chapter 3, Sections 4–5.** *More general*, 3.4.1, 3.4.2, 3.4.4–3.4.10, 3.4.16, 3.5.1, 3.5.2: Distances may
be infinite.

**3.4.4 Example.** *Reading*: The space `X` is Hausdorff. The metric induces the given topology of `X`.

**3.4.6 Exercise.** *Correction by the authors*: For "only if" the action is faithful, the space is connected,
and the projection is a local isometry at every point.

**3.4.6 Exercise.** *Addition*: At one point `x` the projection is a local isometry if and only if the
elements that fix `x` fix a neighbourhood of `x`. For "if" only the orbit of `x` is discrete.

**3.4.7–3.4.10, 3.4.16.** *Reading* (`exercise_3_4_7`, `exercise_3_4_8`, `exercise_3_4_9`, `exercise_3_4_10`,
`proposition_3_4_16`): A covering of length spaces is a covering map that is a local isometry.

**3.4.9, 3.4.10.** *Reading* (`exercise_3_4_9`, `exercise_3_4_10`): Mathlib's covering maps may have empty
fibres. In 3.4.9 the point `y₂` lies in the image, and in 3.4.10 the map is surjective. For a strictly
intrinsic metric 3.4.9 has a lift of `y₂` for every `y₂` at finite distance.

**3.4.11 Theorem.** *Reading*: The uniqueness also gives an equivalence that takes a given point to a given
point of the same fibre.

**Section 3.4.2, the fundamental group.** *Encoding*, p. 82: A group is isomorphic to its opposite group, so
that the order in which paths are composed does not matter for the isomorphism with the group of deck
transformations.

**3.4.14 Definition.** *Correction by the authors*: Groups act on topological spaces by homeomorphisms.

**3.4.15 Proposition.** *Reading*: For the statement on the group of deck transformations the space is
connected and nonempty.

**3.4.16 Proposition.** *Reading*: The covering space is connected. Each length metric induces the given
topology.

**3.4.17 Lemma.** *More general*: For geodesics the space `X` is complete, and its metric need not be
intrinsic. Curves of finite length have lifts as well.

**3.4.17 Lemma.** *Addition*: In a complete length space `X` the lift of a shortest path is a shortest path,
because `f` does not increase distances and preserves lengths. The authors' list restricts the lemma to
geodesics.

**3.4.18 Theorem.** *Reading*: The target `Y` is a length space.

**3.4.18 Theorem.** *Correction by the authors*: Each point has a neighbourhood in which every geodesic is a
shortest path, the only one between its end points. The map need not be surjective, and the neighbourhood need
not contain a shortest path between any two of its points.

**3.4.18 Theorem.** *Addition*: `theorem_3_4_18_radial` has only geodesics that start at the point, and
shortest paths in `X` instead of local compactness.

**3.5.2 Exercise.** *Correction by the authors*, part (1): The inverse map is continuous, or it is an arcwise
isometry, or `X` is compact. The projection of `[0, 1)` to a circle is a bijective arcwise isometry and not an
isometry.

**3.5.4 Exercise.** *Restricted*: The first part is a formula for the distance of Mathlib's metric space
`C(X, ℝ)`, with `X` nonempty.

**3.6.1 Proposition.** *Encoding*: Strictly intrinsic metrics with finite distances are the geodesic spaces.

**3.6.2 Exercise.** *Correction by the authors*: The flat tori are in `S² × S²` only.

**3.6.2 Exercise.** *Restricted*: Only the tori: products of two great circles, isometrically embedded and
through every point. The shortest curves and the isometries of the three spaces are not described.

**3.6.3 Remark.** *Correction by the authors*: The norm is monotone on the nonnegative vectors, in each
variable. `remark_3_6_3_necessary` shows that this is necessary, and `TopComb.MetricCones.exists_not_triangle`
gives a norm that does not define a metric on a product.

**3.6.4 Lemma.** *Reading*: Shortest paths and geodesics are parametrized with constant speed, and the speed
may be `0`: the projection of a geodesic to a factor can be constant. The intervals are arbitrary, and the
metrics need not be intrinsic.

**3.6.7, 3.6.9.** *More general* (`exercise_3_6_7`, `lemma_3_6_9`): Distances may be infinite. In 3.6.7 the
surrounding space is strictly intrinsic for the statement on open sets.

**3.6.8 Remark.** *Restricted*: Riemannian manifolds and embeddings that preserve the lengths of tangent
vectors. Locally convex is the notion of Definition 3.6.5 for the Riemannian distances.

**3.6.8 Remark.** *Addition*, the acceleration: The second fundamental form at `u`, `u` is the acceleration of
the geodesic with the velocity `u`. Principal curvatures are defined for every normal vector.

**3.6.11 Proposition.** *Encoding*: The shortest paths are parametrized by arc length on closed intervals; the
rectangle may be degenerate.

**3.6.12–3.6.19, 10.2.2.** *Encoding* (`definition_3_6_12`, `proposition_3_6_13`, `definition_3_6_16`,
`theorem_3_6_17`, `example_10_2_2`): The cone `KCone k X` is defined for all real `k` and for spaces with
possibly infinite distances; the angle of two rays is `min (d(x, y)) π`. `Con(X)` is the case `k = 0`, the
suspension is the case `k = 1`. The formulas of the book are theorems.

**3.6.12 Definition.** *Reading*, topology: The metric cone has the quotient topology if the base is compact.

**3.6.14 Exercise.** *More general*: The projected curve and the radius need not be continuous; the case
`L(γ) ≥ π` is included.

**3.6.15 Lemma.** *Correction by the authors*: The cone is the Euclidean cone, not the suspension. The space
need not have diameter at most `π`.

**3.6.15 Lemma.** *Reading*, text after the lemma: Two points are joined by a shortest path through the origin
if and only if `d(x₁, x₂) ≥ π`; for diameter at most `π` this is `d(x₁, x₂) = π`.

**3.6.16 Definition.** *Correction by the authors*: The two cases are `d(x, y) ≤ π` and `d(x, y) ≥ π`.

**3.6.17 Theorem.** *Reading*: The base is nonempty. "Intrinsic at distances less than `π`" means that points
at distance less than `π` are joined by curves with length arbitrarily close to the distance, or equal to it
in the strictly intrinsic case.

**3.6.18 Exercise.** *Correction*: The space has more than two points. For two points at distance `π` the cone
is a line, which is a length space, and there are no three points: `exercise_3_6_18_two_points`.

**3.6.18 Exercise.** *More general*: The distances are at most `π`; the diameter need not be attained.

**3.6.20 Proposition.** *Restricted*: There are finitely many isometry types of polyhedra, or the point
belongs to finitely many polyhedra (`proposition_3_6_20_of_finite`).

**3.6.21 Exercise.** *More general*: `exercise_3_6_21` has the ball in the cone over the link in any
dimension.

**3.6.22 Exercise.** *Reading*, part (2): The geodesic is a shortest path of length at most `π`, as in Lemma
3.6.15. The suspension over it is convex in `Σ(X)` and isometric to a convex subset of the unit sphere, not
only locally isometric.

**3.6.22 Exercise.** *More general*, part (3): An equivalence, with the condition of 3.6.17, and also for
strictly intrinsic metrics.

**Section 3.6.4.** *More general*: The function is any continuous function; it can have zeros and negative
values, and only its absolute value enters. The factors need not be complete; this is assumed for the
completeness of the warped product.

**Section 3.6.4.** *Reading*: The factors have finite distances. The admissible paths are the Lipschitz paths
on closed intervals, and the speeds are the metric derivatives, which exist at almost all parameters.

**Section 3.6.4.** *Encoding*, functions with zeros: Points at distance `0` are identified in the definition.
They are the points of a common fibre over a zero (`warped_product_zeros`).

**Section 3.6.4.** *Addition*: The length of a Lipschitz path for the metric is the integral. The distance
depends on the fibre only through distances. The projection of a shortest path to the fibre is a shortest path
up to the parametrization, and its projection to the base does not depend on the fibre, if the function has no
zeros on the path.

**3.6.23 Exercise.** *More general*: The diameter of `X` is arbitrary, since distances are truncated at `π` in
the cone. The space is nonempty. The same holds for the cones of any curvature.

**3.6.24 Exercise.** *Reading*: The space is nonempty, and the distances are truncated at `π`.

**3.6.26, 3.6.32.** *Reading* (`definition_3_6_26`, `definition_3_6_32`): The two curves are different from
their starting point at small positive parameters.

**3.6.27 Proposition.** *Restricted*, part (1): The one-sided derivatives at `0` are not zero. A path
parametrized by arc length can have the derivative zero.

**3.6.27 Proposition.** *More general*, part (1): The parameter need not be arc length, and the Euclidean
space has any dimension.

**3.6.27 Proposition.** *Correction*, part (2): The angle exists if and only if the unit vectors from the
starting point to the points of each path converge. For paths with `|α t - α 0| / t → 1` this is
differentiability at `0`. A path with unit speed on one ray that moves back and forth forms the angle zero
with itself and has no derivative at `0`.

**3.6.27 Proposition.** *Restricted*, part (2): The paths do not return to their starting point for small
parameters.

**3.6.29 Exercise.** *More general*: The dimension of the normed space is arbitrary.

**3.6.33 Remark.** *Reading*: The condition on angles for curvature at most `κ` in the large is equivalent to
a condition on the distances of four points.

**3.6.34, 3.6.35.** *Reading* (`theorem_3_6_34`, `remark_3_6_35`): The curves are continuous near `0`, and
`γ₃` is not constant near `0`.

**3.6.37 Proposition.** *Reading*, part (1): The curve in the middle is continuous near `0` and does not stay
at its starting point. The other curves are continuous at `0`.

**3.6.37 Proposition.** *Correction*, part (2): If the angle between `γ₂` and `γ₃` is zero, then both have the
same upper angle with `γ₁`. The angle between `γ₁` and `γ₂` need not exist: an example with three shortest
paths in the plane with the maximum norm is included.

**3.6.39 Definition.** *Reading*: A curve with a direction is continuous near its starting point and does not
return to it.

**Section 3.6.6, the space of directions.** *Encoding*, p. 100: Directions are classes of curves with upper
angle zero, and the space of directions is the completion of the space of the directions of shortest paths. It
is defined for every metric space, with the upper angle as distance.

### Chapter 4

**4.1.1, 4.1.2, 4.1.9, 4.1.15, 4.3.1.** *Reading* (`definition_4_1_1`, `definition_4_1_2`, `definition_4_1_9`,
`definition_4_1_15`, `definition_4_3_1`): Metrics are strictly intrinsic. The statements say that the printed
condition is equivalent to the curvature bound of the library.

**4.1.3 Example.** *Addition*: The comparison holds for all triangles, not only locally, and the curvature is
not bounded below by any number.

**4.1.4, 4.1.6, 4.1.7, 4.2.13.** *Encoding* (`example_4_1_4`, `remark_4_1_6`, `exercise_4_1_7_1`,
`lemma_4_2_13`): The circle of length `L > 0` is `AddCircle L`, the segment of length `L ≥ 0` is
`Set.Icc 0 L`.

**4.1.5 Example.** *More general*: The normed plane has no upper and no lower curvature bound, for any number
`κ`.

**4.1.10, 4.3.6.** *Encoding* (`exercise_4_1_10`, `remark_4_3_6`): The space has a strictly intrinsic metric
with finite distances (`IsGeodesicSpace`). Shortest paths are geodesic segments on `[0, 1]`.

**4.1.10 Exercise.** *Correction by the authors*: The inequalities of Definition 4.1.2 and the position of the
point `d` in Definition 4.1.9 are those of the authors' list of corrections.

**4.1.10 Exercise.** *Addition*: Both conditions are also equivalent to the library form of the curvature
bound, `CurvatureLE 0 X` and `CurvatureGE 0 X`.

**4.1.12 Exercise.** *Reading*: The property is stated for triangles near a point. The example for the second
part is a strictly convex norm on a plane that does not come from an inner product; there `2|de| = |ac|` for
all triangles.

**4.2.2, 4.2.3.** *More general* (`example_4_2_2`, `example_4_2_3`): The curvature bound is any real number.

**4.2.3 Example.** *Encoding*: The induced length metric has finite distances on a connected open set. The
space is given by a metric space `Y` with a bijection `Y ≃ A` that carries the distance to the infimum of the
lengths.

**4.2.4 Example.** *More general*: The fan has any number of segments, and fans and graphs have curvature at
most `κ` for every real number `κ`.

**4.2.4 Example.** *Reading*, graphs: The edges have positive lengths.

**4.2.5, 4.2.6.** *Encoding* (`example_4_2_5`, `example_4_2_6`): A set with its induced length metric is a
metric space `Y` with a bijection `e` to the set such that `edist y y' = intrinsicEDist (e y) (e y')`. For
4.2.5 the existence of `Y` is `example_4_2_5_metric`.

**4.2.6 Example.** *More general*: The number of planes is arbitrary, and the space is a CAT(0) space.

**4.2.6 Example.** *Reading*, the warning: "Not an Alexandrov space" says that the cone is neither
nonpositively nor nonnegatively curved.

**4.2.9 Proposition.** *Correction*: For infinite families the condition is added that there is a radius `r`
such that the comparison of triangles holds in the ball of radius `r` about each marked point
(`proposition_4_2_9_family`). For finite families this is no condition. The bouquet of the circles of length
`1 / (n + 1)` shows that it cannot be omitted (`proposition_4_2_9_counterexample`).

**4.2.9 Proposition.** *More general*, curvature: The bound is any real number `κ`.

**4.2.11 Example.** *More general*: The number of half-planes is arbitrary, and the notebook is a CAT(0)
space.

**4.2.11 Example.** *Addition*, three pages: With at least three pages the curvature is not bounded below.

**4.2.12 Remark.** *Addition*: The gluing theorem for families of CAT(κ) spaces with a common complete convex
subset.

**4.2.14 Theorem.** *Reading*: The polyhedral spaces are locally finite. A vertex is a point that is an
extreme point of a cell.

**4.2.14 Theorem.** *Reading*, part (1), dimension: Two-dimensional means that all cells have dimension at
most two and that every point belongs to a two-dimensional cell.

**4.2.14 Theorem.** *Reading*, part (1), angles: No two-dimensional cell occurs twice in the list of the
cells, so that each angle is counted once.

**4.2.14 Theorem.** *More general*, part (2): The cells have dimension at most two.

**4.3.3 Lemma.** *More general*: The position of `a` and `c` relative to the line `bd` is not used.

**4.3.4 Remark.** *Reading*: The triangle `a'b'c'` has a perimeter less than `2π / √k`.

**4.3.5, 4.3.6.** *More general* (`theorem_4_3_5`, `remark_4_3_6`): Stated for every curvature bound `κ` with
triangles of perimeter less than `2π / √κ`. The angle condition contains that the angles exist and, for lower
bounds, that adjacent angles add up to `π`.

**4.3.11 Theorem.** *More general*: The curvature bound is any real number, and the paths converge pointwise
along a filter.

**4.3.11, 4.5.3–4.5.11.** *Encoding* (`theorem_4_3_11`, `remark_4_5_3`, `remark_4_5_4`, `theorem_4_5_6`,
`exercise_4_5_9`, `exercise_4_5_11`): Angles are written as upper angles. Under a curvature bound these are
the angles.

**4.4.2 Definition.** *More general*: The functions are defined on a set of real numbers and need not be
continuous.

**4.4.4 Example.** *Correction*: For functions with second derivative the condition is `g'' ≥ 2 λ`, for the
parabolas `λ t² + a t + b`.

**4.4.5 Remark.** *More general*: The curvature bound is any real number `κ`; the comparison functions are the
distance functions along lines in the plane of curvature `κ`. For `κ > 0` only triangles with perimeter less
than `2π / √κ` are used.

**4.4.5 Remark.** *Addition*: The convexity or concavity of the distance functions is equivalent to the
curvature bound, for the local condition and for the condition for all triangles.

**4.4.6 Exercise.** *Correction*: For convex functions with zeros the condition `|x - y| ≤ g x + g y` is
added; it holds for distance functions. The function `0` satisfies the other conditions and has no such
function `f`. For positive functions the statement holds as printed.

**4.4.6–4.4.8.** *More general* (`exercise_4_4_6_convex`, `exercise_4_4_7_convex`, `exercise_4_4_8_convex`):
The functions are defined on an open interval.

**4.4.7 Exercise.** *Reading*: The function is positive.

**4.4.8 Exercise.** *Correction*: For concave functions parts (2)–(4) are stated at the points where the
function is positive. At the zero of `|t|` the left derivative is less than the right one.

**4.5.4 Remark.** *Reading*: There is a shortest path from `γ 0` to `p`.

**4.5.6–4.5.11.** *More general* (`theorem_4_5_6`, `corollary_4_5_7`, `remark_4_5_8`, `exercise_4_5_9`,
`exercise_4_5_10`, `exercise_4_5_11`): The curvature is at most `κ` or at least `κ`, for any real number `κ`;
this contains Remark 4.5.12.

**4.5.9 Exercise.** *Reading*: The difference quotients are taken with respect to the distance from the
starting point. For curves with a speed `v` at `0` the limit is `-v cos α`.

**4.5.10 Exercise.** *Reading*: `α₁` and `α₂` are the angles, not their cosines, and the angle at the end
point of `σ₀` is taken with the reversed path.

**4.5.10 Exercise.** *More general*: The curves have directions and speeds at `0` and need not be geodesics.

**4.5.11 Exercise.** *Reading*: The set is not empty, and the space is complete and locally compact as in
Corollary 4.5.7.

**4.5.12 Remark.** *Reading*: The statement is for a fixed curvature bound `κ` of any sign.

**4.6.1 Definition.** *Encoding*: The `k`-plane is the cone with curvature `k` over the unit circle, one
definition for all `k`; `definition_4_6_1` gives the isometries to the three spaces of the book.

**4.6.1 Definition.** *Reading*: For a triangle with the sides `a`, `b`, `c` the triangle inequalities are
assumed, in addition to `a + b + c < 2 R_k`.

**4.6.3, 4.6.8.** *Encoding* (`exercise_4_6_3_le`, `exercise_4_6_8_le`): The four conditions are those of
`Chapter4/Section3NormalRegions.lean`, near every point or for the whole space.

**4.6.6 Definition.** *Reading*: A triangle has a well-defined comparison triangle if its sides are less than
`R_k` and its perimeter is at most `2 R_k`.

**4.6.7 Exercise.** *Reading*: The space has a strictly intrinsic metric at distances less than `R_k`. The
conclusion is for sides less than `R_k` and perimeter at most `2 R_k`.

**4.6.9 Exercise.** *Reading*: Curvature bounds in the large are `IsCATSpace κ X` and `IsCBBSpace κ X`; they
contain the existence of shortest paths between points at a distance less than `π / √κ`. For the second part
the space is complete, or any two points are joined by a shortest path; the smaller bound requires shortest
paths between points at larger distances.

**4.7.1 Theorem.** *Encoding*: The base has distances in `[0, ∞]`. A curvature bound for a space with several
components is the bound for each component of finite distance, which in a length space is a connected
component.

**4.7.1 Theorem.** *More general*: Shortest paths in the base need not exist. Part (2) holds for every space
with distances in `[0, ∞]`.

**4.7.1 Theorem.** *Reading*, part (1): The cone without its origin has its own length metric, for which it
can have several components. The statement for the metric of the cone is included.

**4.7.1 Theorem.** *Reading*, part (3): Curvature at least `1` in the large is the comparison for triangles
with perimeter less than `2π`, with shortest paths between points at distance less than `π`. "Connected"
includes the empty space.

**4.7.2 Remark.** *Reading*: The spaces are complete length spaces. The one-dimensional exceptions are the
line, the half-line, the segments longer than `π` and the circles longer than `2π`; in all of them the
condition on the perimeters fails.

**4.7.3 Remark.** *Addition*: The comparison in one neighbourhood of the origin implies the comparison in the
large (`remark_4_7_3`). The theorem is proved in the library for cones of every curvature `κ`.

### Chapter 5

**Chapters 5 and 6.** *Encoding, more general*, Sections 5.1, 5.2, 6.2 and 6.3: A region with a Riemannian
metric is a smooth manifold without boundary with a smooth Riemannian metric; its distance is the infimum of
the lengths of curves. The dimension is two only where the coordinates `(x, y)` or the coefficients `E, F, G`
occur. Completeness is not assumed.

**5.1.1 Exercise.** *More general*: Open subsets of finite-dimensional normed spaces of every dimension.

**5.1.2 Exercise.** *Reading*: The metric space is the plane with the distance `|x| + |y|`, and a shortest
path is a curve whose length is the distance of its endpoints. These are the curves with two monotone
coordinates. The broken lines are given for `0 ≤ x, y ≤ 1`.

**5.1.4 Definition.** *Addition*: The equivalence with equal metric coefficients is stated for two coordinate
systems with the same domain that cover the two surfaces.

**5.1.6 Definition.** *Reading*: The statement is that a manifold with a Riemannian metric has the properties
of the definition: it is a length space, and near every point its distance is the distance of the metric of a
region. The converse belongs to 5.1.7.

**5.1.8 Exercise.** *Reading*, part (1): The map `r` is an embedding near `p`, and `ρ(p, q)` is the length of
the part of the normal section between the two points.

**5.1.8 Exercise.** *Correction*, part (2): The length of the smooth curve is at most `L + ε`, as in the hint;
the text has `L - ε`. The curve is of class `C¹`.

**5.1.9 Exercise.** *More general*: The coefficients agree at all points of the plane.

**5.1.10, 5.1.11.** *Reading* (`exercise_5_1_10`, `exercise_5_1_11`): An isometry to a planar region is a
smooth map to the plane that preserves the scalar products of tangent vectors. In 5.1.11 the map to the plane
need not be injective (more general).

**5.1.12 Lemma.** *More general*: The statement holds on every surface; `(x₀, y₀) = (0, 0)`.

**5.1.13, 5.1.16.** *Reading* (`lemma_5_1_13_vectors`, `lemma_5_1_16`): The limits for vectors are uniform in
the vector. The metric is given by a coordinate map whose coordinate vectors are linearly independent at the
point.

**5.1.14 Lemma.** *More general*: The curves have one-sided derivatives at the common initial point.

**5.1.14 Lemma.** *Encoding*, for 5.1.15: This exercise asks for the proofs of 5.1.13 and 5.1.14, which are
the proofs of `lemma_5_1_13_vectors`, `lemma_5_1_13_distances` and `lemma_5_1_14`.

**5.1.17 Exercise.** *More general*: The first part is stated for continuous families of scalar products on
any finite-dimensional space.

**5.1.18 Exercise.** *Reading*: Every differentiable representation of the translation in polar coordinates
preserves the metric; the representation by the principal value of the argument is given explicitly.

**5.1.19 Exercise.** *Reading*: For the sphere `0 ≤ r ≤ πR`.

**5.2.1 Definition.** *Correction by the authors*: The equations (5.10) and (5.11) have the signs of the list
of corrections. The coordinates are nondegenerate at the points of the curve.

**5.2.5 Definition.** *Reading*: The injectivity radius is the supremum of the radii `r` for which the ball of
radius `r` lies in the domain of `exp_p` and `exp_p` is a diffeomorphism from it to its image; it has values
in `[0, ∞]`.

**5.2.7 Lemma.** *Reading*: The coordinates are nondegenerate where geodesics are characterized.

**5.2.8 Lemma.** *Reading*: The domain contains the segment from `(0, y)` to `(x, y)`.

**5.2.9 Lemma.** *Reading*: The geodesic has unit speed.

**5.2.11 Lemma.** *Addition*: The uniqueness of the shortest path in the neighbourhood is part of the
statement.

**Chapter 5, Section 3.** *Addition*: Isotropy of the disc model, the case of equality in 5.3.34 (all three
vertices ideal), classification of all curves of constant geodesic curvature.

**5.3.1 Definition.** *Encoding*: The hyperbolic plane is Mathlib's `ℍ` with its distance; `definition_5_3_1`
proves that this is the distance of the lengths (5.13).

**5.3.1 Definition.** *Correction by the authors*: The formula `(az + b)/(cz + d)`, `ad - bc = 1`, describes
the orientation-preserving motions; the others are `(az̄ + b)/(cz̄ + d)` with `ad - bc = -1`.

**5.3.3 Exercise.** *Reading*: The area density of the disc is `4/(1 - x² - y²)²`, and the disc is the open
disc `x² + y² < 1`.

**5.3.3–5.3.6.** *Encoding* (`exercise_5_3_3_length`, `exercise_5_3_4`, `exercise_5_3_5`, `lemma_5_3_6`): The
disc model is `ScaledSpace 2 PoincareDisc`, the disc of TauCeti with doubled distances.

**5.3.6 Lemma.** *Correction by the authors*: The distance to the centre is `ln((1 + r)/(1 - r))`.

**5.3.7 Exercise.** *Encoding*: The rescaled plane is the plane with all distances multiplied by `c`. The
statement about spheres in the text after the exercise is `sphere_not_isometric_rescaled`; the sphere has the
angular metric.

**5.3.11 Exercise.** *Correction by the authors*: The group is that of the orientation-preserving motions.

**5.3.11 Exercise.** *Correction*: The group is `PSL(2, ℝ)`, the matrices modulo `±1`, since `A` and `-A` give
the same motion.

**5.3.12 Definition.** *Reading*: A geodesic ray is parametrized by arc length, and the motion maps the ray to
the ray with its parameter.

**5.3.16 Definition.** *Encoding*: `A` and `B` are arbitrary subsets.

**5.3.19 Lemma.** *More general*: The segment is the only one among all continuous curves whose length is at
most the distance.

**5.3.21 Exercise.** *Reading*: The two intersecting lines are distinct.

**5.3.22 Exercise.** *Correction*, part 3: The factor is `e^t` and the two lines are different. With the
factor `e^{-t}` the limit is always `0`; this is `exercise_5_3_22_3_neg`.

**5.3.23 Exercise.** *Encoding*: The points are those of the upper half-plane, and the limit is taken in the
closed unit disc through the isometry of the two models. The statement holds for families along any filter.

**5.3.24 Definition.** *Reading*: A horocycle is a differentiable curve that meets every line asymptotic to
the given one and is orthogonal to it at each common point. The center is fixed in the definition.

**5.3.25 Exercise.** *Reading*: Horizontal lines are included in the half-plane model. The point of tangency
does not belong to the horocycle.

**5.3.26 Exercise.** *More general*: The limit exists and is monotone in every metric space.

**5.3.28 Exercise.** *Correction*: The open horoball is the union of open balls, and the closed horoball is
the closure of this union. The union of the closed balls consists of the open horoball and one point of the
horocycle; this is `exercise_5_3_28_closedBall`. The value of the Busemann function at `γ(τ)` is `-τ`, so the
balls with radii `t - τ` belong to the level `-τ`.

**5.3.29 Exercise.** *More general*: The statement holds in every real inner product space.

**5.3.30 Exercise.** *Encoding*: The metric is given by the squared hyperbolic speed of differentiable curves
in the coordinates `(x, y₁)`.

**5.3.31 Exercise.** *Reading*, the compactification: The closure is taken in the topology of uniform
convergence on compact sets. For the supremum distance a complete space adds no points; this is
`statement_uniform_limit`.

**5.3.31 Exercise.** *Reading*, normalized distance functions: The map `x ↦ d_x` is not claimed to be
isometric; the supremum distance of `d_x` and `d_x'` lies between `d(x, x')` and `2 d(x, x')`.

**5.3.31 Exercise.** *More general*, part 1: Euclidean spaces of every finite dimension; free groups with any
finite number of generators. The free group is the metric space of its elements with the word metric.

**5.3.31 Exercise.** *More general*, part 2, and the ray boundary: Part 2 holds in complete locally compact
length spaces; the ray boundary agrees with the Busemann boundary in every locally compact Hadamard space.

**5.3.31 Exercise.** *Addition*, part 4: The example is the strip `ℝ × [0, 1]` with the distance
`|x - x'| + |s - s'|`. It has two classes of asymptotic rays and an uncountable Busemann boundary.

**5.3.32 Theorem.** *Reading*: The vertices do not lie on one line or great circle, and `k ≠ 0` is written
`±1/c²`. Area is the two-dimensional Hausdorff measure. Ideal vertices are admitted in the hyperbolic case,
with the angle `0`. A spherical triangle has sides less than `π`.

**5.3.33 Exercise.** *Reading*: The polygons are convex; hyperbolic polygons may have ideal vertices.

**5.3.35 Remark.** *Reading*: The metric coefficient is `(sin(√k r)/√k)²`, with the factor `1/√k`; the
principle is stated for analytic functions of the curvature on the real line.

**Chapter 5, Section 4.** *Encoding*, the distances: Distances have values in `[0, ∞]`, and `∞` means that
there is no admissible path. Piecewise smooth means piecewise continuously differentiable. The velocity of an
admissible path is in the distribution at almost all times.

**5.4.1 Exercise.** *Reading*: The closed balls of finite radius of the metric `g` on `Ω` are compact. For the
Euclidean metric this holds if `Ω` is the whole space (`exercise_5_4_1_euclidean`, without a further
hypothesis).

**5.4.1 Exercise.** *More general*: Any finite dimension, any continuous Riemannian metric `g`, distributions
of class `C²` of any rank, and continuous quadratic forms. No condition on the brackets is assumed; the limit
is `∞` for points that are not joined by an admissible path.

**5.4.3 Definition.** *Encoding*: The fields are maps on an open subset of a finite-dimensional space. The
bracket is that of Mathlib, and the statement is that it is the only field with the property of the
definition.

**5.4.4 Definition.** *Correction*: With the sign of Definition 5.4.3 the bracket `V, W` belongs to the
order `ψᵗ φᵗ ψ⁻ᵗ φ⁻ᵗ(p)`, where `φ` is the flow of `V` and `ψ` the flow of `W`: the quadrilateral starts with
the integral curve of `V`. For `V = (1, 0, 0)`, `W = (0, 1, x)` and `p = 0` the end point is `(0, 0, t²)`, and
with the two flows exchanged it is `(0, 0, -t²)`.

**5.4.4 Definition.** *More general*: The fields are of class `C¹` near a point of a normed space, and `φ`,
`ψ` are any local flows (`IsFlowNear`). The derivative from the right with `√t` and the limit with `t⁻²` are
both stated; the limit is for `t → 0` from both sides.

**5.4.5 Definition.** *More general*: The field `W` is differentiable at `p` only, and `φ` is any local flow
of class `C²` near `p`.

**5.4.6, 5.4.7.** *Addition* (`theorem_5_4_6`, `exercise_5_4_7`): The coefficients of the fields are smooth
functions on `ℝ`.

**5.4.8 Exercise.** *Encoding*, part (3): The angle is a real number; `exercise_5_4_8_3_circle` is the
statement on `ℝ² × S¹`.

**5.4.8 Exercise.** *Reading*, part (3): For the angle `α` between the bicycle and the `x`-axis, as on p. 180,
the plane of the velocities is spanned by `(0, 0, 1)` and `(cos α, sin α, 0)`. The field `(sin α, - cos α, 0)`
belongs to the angle `α - π/2`. Both cases are stated.

**5.4.8 Exercise.** *Correction by the authors*, part (3): The condition on p. 180 is `x' sin α = y' cos α`,
and the plane is orthogonal to `(- sin α, cos α, 0)`. This is the form of `exercise_5_4_8_3_bicycle`.

**5.4.8 Exercise.** *Encoding*, part (4): `SO(3)` is a set of matrices, the left invariant fields are
`g ↦ g A` with `A` skew-symmetric, and derivatives are derivatives of the entries.

**5.4.9 Exercise.** *More general*: The family of the fields may be infinite, the path is smooth, and the
distance of a finite family induces the topology of the manifold. The manifold has finite dimension and no
boundary; it is a Hausdorff space for the statement on the distance.

**5.4.9 Exercise.** *Reading*: The hypothesis for a distribution is that the values of the iterated brackets
span the tangent space at each point.

**5.4.9 Exercise.** *Restricted*: The remark that `n = dim Ω` iterations are enough is not stated. Brackets of
some order span; there is no bound by `n`.

**5.4.10 Theorem.** *Reading*: The assumption of the theorem of Chow is the one of Theorem 5.4.6: `V₁`, `V₂`,
`[V₁, V₂]` form a basis. It is assumed at the origin only. If several brackets are needed, then the first
inclusion does not hold: `example_5_4_10` treats `(1, 0, 0)` and `(0, 1, x²)`.

**5.4.10 Theorem.** *More general*: The fields are of class `C²`, on any neighborhood `Ω` of the origin, and
the paths are paths in `Ω`. The first inclusion is stated for the open ball and the second one for the closed
ball. The lengths of paths are Euclidean.

**5.4.10, 5.4.11.** *Addition* (`theorem_5_4_10`, `exercise_5_4_11`): The library has the statements in any
dimension, for finitely many fields whose values and first brackets span:
`TopComb.BallBox.exists_flagBox_subset_controlDistance` and `TopComb.BallBox.dimH_horizontalStructure`.

**5.4.11 Exercise.** *Reading*: Near each point the distribution is spanned by fields as in Theorem 5.4.6. If
several brackets are needed, then the dimension can be larger: `example_5_4_11` shows that it is at least `5`
for `(1, 0, 0)` and `(0, 1, x⁴)`.

**5.4.11 Exercise.** *More general*: The distribution has local frames of class `C²` on a nonempty connected
open subset of `ℝ³`; no global frame is assumed.

**5.4.12, 5.4.13, 5.4.16.** *Encoding*, paths in Subsection 5.4.3 (`exercise_5_4_12`, `exercise_5_4_13`,
`exercise_5_4_16`): Piecewise smooth means piecewise continuously differentiable, and an admissible path is
tangent to the distribution at almost all times. A smooth path has a smooth lift (`smooth_lift`).

**5.4.12–5.4.14.** *More general* (`exercise_5_4_12`, `exercise_5_4_13`, `exercise_5_4_14`): The base is any
normed space, the fibre is `ℝ`, and the horizontal vectors at `(x, z)` are `(v, α x v)` for a continuous form
`α`. The example has the base `ℂ` and `α = x dy` (`mem_span_iff_horizontal`). Every `G_γ` is a translation by
the integral of `α`.

**5.4.13 Exercise.** *Encoding*: Loops are paths on `[0, 1]`. The composition is that of maps: the
concatenation of `γ` and `σ` gives `G_σ ∘ G_γ`.

**5.4.15 Exercise.** *More general*: The form `α` and the fields on the base are differentiable, on any normed
base. The form `ω` is `dα`.

**5.4.15 Exercise.** *Correction by the authors*, p. 190: The vertical part of `X` is `X_V`; here it is the
number `s - α x v` for `X = (v, s)`.

**5.4.16 Exercise.** *Reading*: The loop is a simple closed piecewise continuously differentiable curve in the
plane; "agrees with the orientation" is the condition that the Jordan sign of `γ` is `1`.

**5.4.17 Exercise.** *Reading*: Segments are circular arcs of infinite radius: they are the case `k = 0`. An
arc is a shortest path if and only if it is at most one full circle.

**5.4.18 Exercise.** *Encoding*: The formula contains the solution `φ` of
`4 |h| sin² φ = w² (φ - sin φ cos φ)` in `(0, π)`, which is shown to be unique.

**5.4.18 Exercise.** *Correction*, p. 192: The distance of `(0, 0, 0)` and `(0, 0, z)` is `2 √(π |z|)`, the
length of a circle that bounds the area `|z|`; the printed number `√(|z| / π)` is the radius of this circle.

**5.4.19 Exercise.** *Reading*: The limit is the limit along all pairs `(p, q)` with `d(p, q) → ∞`. The bound
for `|d - d_H|` is `4 π`.

**5.4.19 Exercise.** *Correction by the authors*, p. 191: The differential of the left translation is
`(x, y, z) ↦ (x, y, z + x₀ y)`.

**5.4.20 Exercise.** *More general*: The dilations are stated for all real `t`, with the factor `|t|`; for the
length of paths `t ≠ 0`.

**Section 5.4, the asymptotic cone of the Heisenberg group.** *Addition*, the Hausdorff dimension:
`heisenberg_dimH`: the dimension is `4`, and balls have positive finite measure of dimension `4`.

**Chapter 5, Sections 5–6.** *More general*, for Section 5.5: Riemannian metrics are continuous, not
necessarily smooth. Manifolds may have boundary and corners, except in 5.5.6 and 5.5.10.

**5.5.1 Definition.** *Encoding*: The volume is defined by the density `√det g`; `definition_5_5_1` identifies
it with the Hausdorff measure of the distance, normalized so that it is Lebesgue measure on `ℝⁿ`.

**5.5.4 Theorem.** *More general*: Continuously differentiable diffeomorphisms.

**5.5.6 Theorem.** *Reading*: The volume functional is local: the measure of a subset of an open submanifold
`U` of `M` is the same in `U` and in `M`. Monotonicity compares only diffeomorphic manifolds, and without
locality there are other functionals (`theorem_5_5_6_locality`).

**5.5.6 Theorem.** *Encoding*: The dimension is fixed; the manifolds are smooth, without boundary, and second
countable.

**5.5.10 Proposition.** *Reading*: The product is over the `n` coordinate functions.

**5.5.11, 5.5.18.** *Reading*, Section 5.5.4 (`proposition_5_5_11`, `theorem_5_5_18`): A Finsler volume
functional is also local: the volume of a subset of an open set `U` is the same in `U` and in the manifold.
This is the reading of 5.5.6. The formula of 5.5.11 and the comparison 5.5.18 use it.

**5.5.11, 5.5.12, 5.5.18.** *Encoding*, Section 5.5.4 (`proposition_5_5_11`, `proposition_5_5_12`,
`theorem_5_5_18`): Finsler manifolds are Hausdorff Lindelöf manifolds of class `C^∞` without boundary with a
continuous Finsler structure. A norm on `ℝⁿ` is a definite seminorm.

**5.5.12 Proposition.** *Encoding*: The affine invariance and the monotonicity are one condition: a linear
isomorphism that does not increase norms does not increase the measure.

**5.5.12 Proposition.** *More general*: It is not assumed that the measures are finite and positive on bounded
open sets, since this follows.

**5.5.12 Proposition.** *Addition*: With locality the extension is unique.

**5.5.14 Example.** *Addition*: There is exactly one functional with this property.

**5.5.15 Example.** *Reading*: Ellipsoids are images of the Euclidean unit ball under linear maps, so their
centre is `0`. Riemannian metrics are continuous.

**5.5.15 Example.** *Addition*: The second variant is stated as a theorem: the circumscribed Riemannian volume
is the largest Riemannian volume below the Finsler structure, and the largest value is attained.

**5.5.16 Example.** *Reading*: The symplectic volume is the measure `dx dξ` in the coordinates of the
cotangent bundle that belong to a local parametrization.

**5.5.17 Exercise.** *Reading*: The functionals are different in every dimension `n ≥ 2`. In dimension `n ≤ 1`
there is only one functional (`exercise_5_5_17_dimension_one`). The two variants of 5.5.15 are counted as two
functionals.

**5.5.18 Theorem.** *More general*: The inequality holds for all subsets, also with the factor `n^{n/2}`,
which is sharp (`theorem_5_5_18_sharp`).

**5.6.3–5.6.7.** *Reading* (`proposition_5_6_3`, `definition_5_6_4`, `proposition_5_6_5`, `proposition_5_6_6`,
`proposition_5_6_7`): The target is connected.

**5.6.5, 5.6.6.** *More general* (`proposition_5_6_5`, `proposition_5_6_6`): The homotopy is only continuous.
The target need not be compact.

**5.6.6, 5.6.7.** *Reading* (`proposition_5_6_6`, `proposition_5_6_7`): Regular values are taken in the
interior of the target.

**5.6.7 Proposition.** *Encoding*: The degree of a continuous map is the degree of a smooth map that is joined
to it by a homotopy of maps that preserve the boundary; this smooth map is given. For manifolds without
boundary it exists (`remark_5_6_5`).

**5.6.8 Remark.** *Restricted*: Closed manifolds; surjectivity for smooth maps.

**5.6.9 Theorem.** *More general*: Continuous metrics.

**5.6.9 Theorem.** *Addition*: The inequality for continuous images of the cube in metric spaces, with the
Hausdorff measure `μH[n]` (`theorem_5_6_9_metric`).

**5.6.11, 5.6.12, 5.6.14, 8.5.20, 8.5.21.** *More general* (`exercise_5_6_11`, `exercise_5_6_12`,
`exercise_5_6_14`, `theorem_8_5_20`, `exercise_8_5_21`): Riemannian metrics are continuous, not necessarily
smooth.

**5.6.11, 5.6.12, 5.6.14.** *Encoding* (`exercise_5_6_11`, `exercise_5_6_12`, `exercise_5_6_14`): Compactness
of the surface, which follows from the homeomorphism, is an assumption.

**5.6.12, 5.6.14.** *Encoding* (`exercise_5_6_12`, `exercise_5_6_14`): Loops are continuous, and their length
is the variation, which can be infinite. The projective plane is the quotient of the sphere by the antipodal
map, and the torus is `Circle × Circle`.

**5.6.12 Exercise.** *Addition*: `exercise_5_6_12_quarter` gives the bound `1/4` in place of `1/16`.

**5.6.15 Remark.** *Restricted*: Only the example is formalized: the flat torus of the hexagonal lattice has
systole `1` and area `√3/2`. The inequality with the constant `√3/2` for all Riemannian metrics on the torus
is open.

**5.6.15 Remark.** *Addition*: The area is computed for the Riemannian volume and for the two-dimensional
Hausdorff measure, and a homeomorphism to `S¹ × S¹` is constructed.

### Chapter 6

**6.1.1 Exercise.** *Correction*: The formula is `k = ⟪N, ∇λ⟫ / λ` with the unit normal `N = (-y', x')`, where
the curvature is defined by `T' = k N`; the text has the tangent vector `T` in place of `N`. The gradient of
`λ` is as in the corrections of the authors.

**6.2.1–6.2.3.** *Reading* (`exercise_6_2_1`, `exercise_6_2_2`, `exercise_6_2_3`): Two vector fields commute
if near every point they are the images of the coordinate fields under a smooth map of the plane.

**6.3.4 Exercise.** *More general*: The curve `σ` need not be closed.

**6.3.5 Exercise.** *Correction*, part (2): The integral has the negative sign, as in formula (6.10).

**6.3.6 Exercise.** *Reading*: The curvature vector and the first variation are stated for curves in `ℝⁿ`, the
signed curvature for plane curves. For a closed curve the length of the equidistants is `ℓ - 2πnε` with an
integer `n`, and `ℓ - 2πε` for a simple closed curve and the normal that points into the inside, as long as
`ε k ≤ 1`.

**Section 6.3, formula (6.4).** *Correction by the authors*: The formula is used only at points with
`E = G = 1` and `F = 0`.

**6.3.7–6.3.9.** *Encoding* (`exercise_6_3_7_1`, `exercise_6_3_8_1`, `exercise_6_3_9_1`): The curvature
operator of the library has the opposite order of its first two arguments. The sectional curvature is the same
number. For fields that do not commute, the additional term `∇_[X, Y] Z` is stated.

**6.3.7 Exercise.** *Reading*: The vector fields are smooth on the whole surface and commute at the point.

**6.3.7 Exercise.** *Correction*, part (2): The right-hand side contains the additional term `(X f) ∇_Y Z`,
since `X` and `f Y` do not commute in general.

**6.3.10, 6.3.13, 6.3.14.** *Encoding* (`exercise_6_3_10`, `exercise_6_3_13`, `exercise_6_3_14`): The area of
a parallelogram enters through its square.

**6.3.11 Exercise.** *More general*: Every dimension; the metric `c² g` has the curvature `K / c²`.

**6.4.1 Definition.** *Encoding*: The field is of class `C²` on an open set of parameters.

**6.4.2 Exercise.** *Reading*: The geodesic is defined on an open interval, and the geodesics of the family
are defined near a given compact part of it.

**Section 6.4, formula (6.14).** *Correction*: The equation is `g'' = -g (K - |∇_T N|²)`; the text has the
opposite sign of the second term. The inequality `g'' ≥ -gK`, for which the text uses the equation, is as
printed. The equation is stated in any dimension.

**6.4.4 Exercise.** *Reading*: The curve `γ₀` is regular and injective on a compact set of parameters, or it
is a simple closed curve, or the statement is local. The distance is `|ε|` for both signs of `ε`.

**6.4.6 Lemma.** *More general, correction by the authors*: The statements (i)–(iii) hold for all curves of
the family, (iv) for those with unit speed. The list of corrections has (iv) at `γ₀`.

**6.4.7 Lemma.** *Correction*: The geodesic curvature of the curves `γ_ε` satisfies `dk_g/dε = k_g² + K`. The
equation of the text, `-k_g² + K`, holds at `γ₀` for the function `⟪∇_T T, V⟫` with the velocity `T` in the
common parameter `t`; this is `lemma_6_4_7_normal_component`. The curves `γ_ε` for `ε ≠ 0` do not have unit
speed in this parameter.

**6.4.8, 6.4.9.** *Reading* (`exercise_6_4_8`, `exercise_6_4_9_hyperbolic`): The families are given
explicitly. The circles in 6.4.9 have the outward normal, so that the curvature is `-coth r` with the limit
`-1`, and `-cot r` on the sphere.

**6.4.10 Exercise.** *Correction*: For `ε ≥ 0` the inequality is `k_g(γ_ε) ≥ k_g(σ_ε)`; the inequality `≤` of
the text holds for `ε ≤ 0`. The order for `ε ≥ 0` follows from the equation in 6.4.7.

**6.4.11 Exercise.** *Reading*: A focal point is a singular point of an equidistant curve. It exists at the
parameters with `k_g ≠ 0`.

**6.4.12 Lemma.** *Correction, more general*: The error term is `O(max(|pq|, |ps|)³)`; the text has `o`. On
surfaces of curvature `1` the difference is not of the order `o(max³)`, see `lemma_6_4_12_order`. The estimate
is stated in any dimension.

**6.4.13 Lemma.** *Correction, more general*: The radius of the sphere is `1 / √k`; the text has `√k`. The
metric coefficient for `k = 0` is `G = x²`; the text has `y²`. The isometry maps small balls onto balls about
an arbitrary point of the model. For two manifolds of the same dimension and the same constant curvature the
statement is `lemma_6_4_13_manifolds`.

**6.4.13, 6.4.14.** *Encoding* (`lemma_6_4_13`, `exercise_6_4_14`): The model spaces are the unit sphere with
the angular metric and the upper half-plane, with the distances multiplied by `1 / √|k|`.

**Section 6.5.** *Encoding*: A region with a metric is a Riemannian manifold without boundary, not necessarily
complete; derivatives along a geodesic on `[0, T]` are taken within the interval.

**6.5.1 Theorem.** *Reading*: The hypothesis on the curvatures is the displayed formula `K₀ ≤ K₁`; the
geodesics have unit speed, the Jacobi fields are normal to them, and `Y₁ ≠ 0` on `(0, T]`.

**6.5.1 Theorem.** *More general*: The first surface `Ω₀` can be a manifold of any dimension with a curvature
function along `γ₀`. Every dimension on both sides: `rauch` in the library.

**6.5.2 Exercise.** *Reading*: "fourth order" is the bound `|d(σ s₁, σ s₂) - d(s₁, s₂)| ≤ C ρ⁴` for points at
distance at most `ρ` from `q`.

**6.5.2 Exercise.** *More general*: Every dimension, if all planes at `q` and at `p` have the same curvature.

**6.5.3 Exercise.** *Reading*: The leading factor is `2 π r`, where the text has `π r²`: the length is
`2 π r (1 - K(p) r² / 6 + o(r²))`. The remainder is given as `C r⁴` for the length.

**6.5.4, 6.5.6, 6.5.7, 9.1.10.** *More general* (`theorem_6_5_4`, `theorem_6_5_6_le`, `exercise_6_5_7_i`,
`example_9_1_10`): The manifold has any dimension and need not be complete. The bounds are bounds for the
sectional curvatures of all planes; on a surface this is the Gaussian curvature
(`existsUnique_hasSectionalCurvatureAt`).

**6.5.4 Theorem.** *Correction*: The map `σ` goes from `Ω` to the surface of constant curvature `k`. It is
nonexpanding for `K ≤ k` and noncontracting for `K ≥ k`, as in the proof in the text; in the statement of the
theorem the two cases are exchanged, as for the map in the opposite direction.

**6.5.4 Theorem.** *Addition*: `theorem_6_5_4_radius`: if both exponential maps are diffeomorphisms on the
balls of radius `R`, and `R ≤ π / √k` for `k > 0`, then `ε = R / 2` is sufficient.

**6.5.5 Exercise.** *Reading*: The step of the proof of 6.5.4 that uses 6.5.1 is the comparison of circles:
`K ≤ K'` implies `k_g ≤ k_g'` and `G ≥ G'`. It is derived from the equation 6.4.7 for the geodesic curvature.

**6.5.5 Exercise.** *More general*, two surfaces: None of the two surfaces needs to have constant curvature.

**6.5.6 Theorem.** *Reading*: The neighbourhood `U` of a point is a small ball. The space `Ω_k` is `kPlane k`
(Definition 4.6.1). The points `a`, `b` are different from `c`, so that the angle at `c` is defined.

**6.5.7 Exercise.** *Reading*: The triangles have their vertices in a small neighbourhood of a given point.

**6.5.7 Exercise.** *Correction*: The angles are at least the Euclidean ones and have a sum of at least `π`
for nonnegative curvature; they are at most the Euclidean ones, with a sum of at most `π`, for nonpositive
curvature. In the text the two cases are exchanged.

### Chapter 7

**Chapter 7.** *Encoding*, all distances: Distances between spaces and between sets have values in `[0, ∞]`.
The Gromov–Hausdorff distance is defined by correspondences; 7.3.10 and 7.3.25 identify it with the infimum
over isometric copies in a common space.

**7.1.6 Exercise.** *Reading*: The metrics `d n` on the set induce the topology of the limit. Without this
condition the two forms of uniform convergence are different: `|x - y| + 1 / (n + 1)` for `x ≠ y` on `[0, 1]`
(`exercise_7_1_6_topology`).

**7.1.7 Exercise.** *Reading*: Convergence for the distance gives homeomorphisms for all large `n`; for
finitely many `n` the distance may be infinite.

**7.2.1, 7.2.4.** *Reading* (`definition_7_2_1`, `theorem_7_2_4`): The dilatations are replaced by
`max {1, ·}`; this is needed for one-point spaces only (`theorem_7_2_4_one_le`).

**7.2.2 Example.** *Reading*: The Finsler distance is the infimum of the lengths of continuously
differentiable curves. The structures need no continuity.

**7.2.3 Example.** *Restricted*: The family is continuously differentiable in `(t, x)` jointly. The parameter
region lies in a compact subset of the open set on which the maps are defined, and the first map is an
immersion at the points of this compact set.

**7.2.5 Remark.** *Addition*: The cardinality of the set of isometry classes is exactly the continuum.

**7.3.1 Definition.** *Reading*: The infimum is over `r > 0`.

**7.3.4 Exercise.** *Reading*: The sets `A n` are nonempty in the first statement; otherwise the points `a n`
exist for all large `n`.

**7.3.9 Remark.** *Reading*: The convex sets are nonempty.

**7.3.15, 7.4.6.** *Reading* (`exercise_7_3_15`, `exercise_7_4_6`): The spaces are nonempty.

**7.3.18, 7.3.20.** *More general* (`example_7_3_18`, `exercise_7_3_20`): For all sets.

**7.3.27 Definition.** *Encoding*: The library notion `IsApproxIsometry` demands that the distance to the
image is attained up to `ε`; 7.3.28 is stated for the printed condition.

**7.3.29 Remark.** *Reading*: An example with finite subsets of `[0, 1]`: all continuous maps to them have
distortion at least one.

**7.4.5 Exercise.** *Reading*: The convergence of the metrics holds for a subsequence. The bound on the number
of points of the limit holds for the sequence.

**7.4.12 Proposition.** *Addition*: A second statement has nets with the same number of points for all large
`n`.

**7.4.14 Exercise.** *More general*: The library has the bound for connected spaces
(`uniformlyTotallyBounded_of_nets`).

**7.4.15 Theorem.** *Addition*: The converse, as compactness of the closure in the Gromov–Hausdorff space.
Empty spaces are allowed in the sequence form.

**7.4.16 Exercise.** *Reading*: The manifold has no boundary. How small `ε` has to be depends on the manifold,
the constant only on the dimension.

**7.4.17 Exercise.** *Addition*: The spaces are flat tori of area one.

**7.5.1 Theorem.** *Addition*: The length spaces form a closed subset of the Gromov–Hausdorff space.

**7.5.2 Exercise.** *Encoding*: The radii are `1 / (n + 1)`. The spaces carry the angular metric, and the sets
the inner metric, which is finite (`exercise_7_5_2_metric`).

**7.5.2 Exercise.** *More general*, part (1): For spheres of every dimension at least two.

**7.5.5, 7.5.7.** *Reading* (`proposition_7_5_5`, `exercise_7_5_7_1`): Graphs are connected, and the lengths
of the edges are positive. Loops and several edges with the same ends are allowed. In 7.5.5 the space is not
empty.

**7.5.7 Exercise.** *Reading*: The limit is complete.

**7.5.7 Exercise.** *Addition*, part (2): The limit has at most `N` vertices and countably many edges, and
only finitely many are longer than any given positive number.

**7.5.8 Exercise.** *Reading*: The spaces `X n` are not empty.

**7.5.8 Exercise.** *Encoding*, parts (b), (c), (d): The circle and the sphere carry the angular metric, the
torus the product metric. By (e) the statements hold for all other metrics with the same topology.

**7.5.8 Exercise.** *More general*, part (f): For compact topological manifolds, with or without boundary.

**7.5.8 Exercise.** *Reading*, part (g): The condition is that `X` is a compact Euclidean neighbourhood
retract.

**7.5.9 Exercise.** *More general*: For every metric on the circle that gives its topology; the spaces `X n`
need not be compact.

**7.5.10 Remark.** *Encoding*: The arcs have length `2π - 1 / (n + 1)`.

**7.5.11 Exercise.** *Correction by the authors*: The limit is locally simply connected; semilocally simply
connected suffices. The spaces `X n` need not be locally simply connected or compact.

### Chapter 8

**8.1.1 Definition.** *Encoding*: `TendstoPointed` uses maps on the whole space, closed balls and inequalities
`≤`, and is defined for every filter; `definition_8_1_1` proves that it is the printed definition for
sequences.

**8.1.2 Exercise.** *Correction by the authors*: Part 1 has the assumption that the diameters of the spaces
`X n` are uniformly bounded. The spaces `{0, n + 1}` with the point `0` show that it is needed
(`exercise_8_1_2_1_unbounded`).

**8.1.2 Exercise.** *Addition*: For compact length spaces part 1 holds without an assumption on the diameters.

**8.1.7 Theorem.** *Reading*: One limit is boundedly compact and the other complete.

**8.1.10 Theorem.** *More general*: The balls need nets of points of the space, not of the ball. The limit is
boundedly compact.

**8.2.2, 8.2.7.** *More general*: The cones are limits for the real factor `λ → ∞` or `λ → 0` and are defined
for all metric spaces; `definition_8_2_2` and `definition_8_2_7` prove the equivalence with sequences of
factors. Uniqueness and invariance under scaling are stated for boundedly compact cones.

**8.2.4 Exercise.** *More general*: The manifold need not be complete; its metric is the Riemannian distance,
and there is no boundary.

**8.2.6 Remark.** *Restricted*: The "good" spaces are the geodesically complete, locally compact spaces with
curvature bounded above, and the finite-dimensional Alexandrov spaces. That the space of directions and the
cone over it determine each other holds for all metric spaces.

**8.2.9 Exercise.** *Reading*: The convex set is closed, as in Subsection 7.1.2.

**8.2.11 Exercise.** *Encoding*: The grid is a subset of the Euclidean plane with the infimum of the lengths
of curves in the grid as distance.

**8.2.12 Exercise.** *Encoding*: `ℤⁿ` is the lattice of integral points of `ℝⁿ`. The norm is given by a normed
space `W` with a linear bijection from `ℝⁿ`; `exercise_8_2_12_norm` proves that it exists for nonempty `S`.

**8.2.12 Exercise.** *Reading*: There is one constant `C` that bounds both the difference `d (x, y) - ‖x - y‖`
and the Gromov–Hausdorff distance.

**8.2.13 Exercise.** *More general*: The library theorem `not_isAsymptoticCone_hyperbolicSpace` holds for
hyperbolic spaces of every dimension at least two, and excludes every limit, complete or not.

**8.3.1 Definition.** *Encoding*: The Gromov–Hausdorff distance is defined by correspondences, with values in
`[0, ∞]`, as in Section 7.3.

**8.3.3 Definition.** *Encoding*: The library calls a map with (8.1) a quasi-isometric embedding, and a
quasi-isometry if its image is a net.

**8.3.6 Example.** *More general*: The library has the estimates for normed spaces, and there is no
quasi-isometric embedding into a space of smaller dimension. The proof is by the theorem of Borsuk and Ulam;
the estimates of the book are a separate statement.

**8.3.6 Example.** *Reading*, hyperbolic spaces: The dimension of the hyperbolic space is at least `2`; the
hyperbolic line is a Euclidean line.

**8.3.7 Exercise.** *More general*: No quasi-isometric embedding into a hyperbolic space of smaller dimension.

**8.3.8 Exercise.** *Encoding*: The quotient has the distance of orbits, which is a pseudometric in general.

**8.3.10 Exercise.** *More general*: The space need not be a length space and the action need not be free.

**8.3.11 Example.** *Addition*: The Cayley graph is a length space, and the word metric is the distance of its
vertices (`example_8_3_11_cayleyGraph`).

**8.3.12 Definition.** *Reading*: The length has values in `[0, ∞]` in every metric space. It is finite and
defines a metric if every point has a neighborhood in which paths with the same endpoints are homotopic in the
space; the book assumes local simple connectivity.

**8.3.13 Exercise.** *Encoding*: The universal covering is the space of homotopy classes of paths from the
base point, with the lifted metric. The first statement needs only that the universal covering exists; the
second one has the assumptions of 8.3.12.

**8.3.14 Remark.** *Encoding*: A covering is regular if the deck transformations act transitively on the
fibres. The distance of `g x` and `h x` is the infimum of the lengths of the loops in the coset `φ⁻¹(g⁻¹ h)`.

**8.3.15 Example.** *Addition*: The remark on `ℤ ^ m` and `ℤ ^ n` has a statement of its own.

**8.3.16 Exercise.** *Addition*: The map is onto the whole group with three generators.

**8.3.17 Exercise.** *Reading*: For `n ≥ 2`. The group with one generator is not quasi-isometric to these
groups (`exercise_8_3_17_one`).

**8.3.19 Theorem.** *Reading*: The action is totally discontinuous (Definition 3.4.14). The book lists this
assumption in 8.3.10 and 8.3.20, and its proof of 8.3.19 uses that orbits are separated nets.

**8.3.19, 8.3.20.** *More general* (`theorem_8_3_19`, `corollary_8_3_20`): In 8.3.20 the finite generation of
the group is a result, not an assumption.

**8.3.21 Remark.** *Reading*: Stabilizers are finite, and the action is totally discontinuous.

**8.3.22 Exercise.** *More general*: The constant `C` may be any real number; the finite generation of the
group is a result in the library.

**8.4.1 Definition.** *Reading*: The neighbourhoods are closed: `dist p q ≤ δ`.

**8.4.3, 8.4.4.** *Restricted* (`lemma_8_4_3`): The constants are `6δ` for `d(b', c')` and `2δ` for the
neighbourhoods, in place of `3δ` and `δ`. Exercise 8.4.4 asks for the proof of 8.4.3.

**8.4.7 Exercise.** *Addition*: Explicit constants: `log 2 / √(-k)` for four points, `(3 / 2) log 2 / √(-k)`
for triangles.

**8.4.8 Exercise.** *Addition*: A better value is `δ = (3/2) log 2 / √k`.

**8.4.9 Exercise.** *More general*: A normed space is Gromov hyperbolic if and only if its dimension is at
most one.

**8.4.10, 8.4.11, 8.4.15.** *Reading* (`lemma_8_4_10`, `lemma_8_4_11`, `lemma_8_4_15`): Edges of length zero
are allowed. Otherwise a point between two others is not a leaf.

**8.4.12 Exercise.** *Correction*, the text after the exercise: For the metric `c d` the constant is `c δ`;
printed is `δ / c`.

**8.4.13 Definition.** *Encoding*: `definition_8_4_13` states the condition for pairs of distinct points; the
library notion is `dist (q i y) (q i z) / N i → dist y z`.

**8.4.14 Lemma.** *Correction*: The second statement is for connected subcones. The space with two points is a
subcone at infinity for the real line and is not a tree (`lemma_8_4_14_disconnected`).

**8.4.17 Corollary.** *Correction*: Both spaces are length spaces. The graph of the absolute value in the
Euclidean plane is quasi-isometric to the line and is not Gromov hyperbolic (`corollary_8_4_17_absGraph`).

**8.4.20 Theorem.** *More general*: The space is any metric space with the condition on four points, and the
shortest path also lies in the neighbourhood of the quasi-geodesic.

**8.4.22 Lemma.** *Reading*: The last statement, printed with the constant `10 / k`, reads `C ≥ k / 10` for a
`C`-quasi-geodesic with different endpoints. The library has the constants `7 / k` and `3 / k` in place of
`10 / k`.

**8.4.23 Exercise.** *More general*: The library theorem `add_le_dist_geodesicLine` needs `cosh ℓ ≥ 3` for the
length `ℓ` of the segment.

**8.4.24 Lemma.** *Correction by the authors*: The constant is `6δ`. The library theorem has `4δ` in the
conclusion.

**8.4.24 Lemma.** *Correction*: The inequality `d(b₁, c₁) > 6δ` is strict. For `δ = 0` the statement with `≥`
does not hold (`lemma_8_4_24_strict`).

**8.4.25 Definition.** *Encoding*: The Cayley graph is represented by its set of vertices, the group with the
word metric. `definition_8_4_25_cayleyGraph` is the equivalence with the hyperbolicity of the graph as a
length space.

**8.4.25 Definition.** *Addition*: The Gromov–Hausdorff distance of the group and the Cayley graph is at most
`1 / 2`.

**8.4.27 Definition.** *Correction*: The subcones at infinity are connected, as in 8.4.14.

**8.4.28 Theorem.** *Restricted*: The statement is for compact length spaces of curvature at most `-k`. The
case of a Riemannian manifold with sectional curvature at most `-k` is not stated separately; it needs the
comparison of sectional curvature with this condition.

**8.4.30 Definition.** *Correction*, simple modifications: A generator next to its inverse can also be
inserted. Without such insertions the words `a a⁻¹ b` and `b a a⁻¹` of a free group have the same value, but
none of them can be transformed into the other one (`section_8_4_insertion_necessary`).

**8.4.31 Definition.** *Restricted*: Hyperbolic groups satisfy a linear isoperimetric inequality for each
presentation with finitely many generators. The converse, which the book states without proof, is not
formalized.

**8.4.31 Definition.** *Addition*, finite presentations: Hyperbolic groups are finitely presented.

**8.4.33 Exercise.** *More general*: Compact length spaces of curvature at most `κ < 0`.

**Chapter 8, Section 5.** *Encoding*, the lattice in 8.5.1–8.5.9: `G ≃ ℤ^N` is a lattice in a real vector
space `V` of finite dimension; the finite torsion group is not considered, as in the book after the first
paragraph.

**8.5.4 Theorem.** *Encoding*, part 2: The pointed convergence of Definition 8.1.1 is written out for the
scaled spaces `ScaledSpace c X`, `c → 0`.

**8.5.4 Theorem.** *Reading*, part 1: Uniform convergence means that `d (v) / ‖v‖` differs from `1` by at most
`ε` for `‖v‖ ≥ R (ε)`.

**8.5.6 Remark.** *Reading*: For a seminorm the first statement is `|d (v) - ‖v‖| ≤ ε |v|` for large `|v|`,
where `|·|` is a norm of `V`. For the metric `|x| + √|y|` on `ℤ²` the quotient `d (v) / ‖v‖` does not tend to
`1`, and the quotient space of `(V, ‖·‖)`, a line, is not the asymptotic cone (`remark_8_5_6_quotient`,
`remark_8_5_6_cone`).

**8.5.7 Exercise.** *Reading*: The set `S` is not empty. For `G = 0` and `S = ∅` the convex hull is empty.

**8.5.9 Remark.** *Addition*: The general theorem of D. Burago, which the book cites, is proved for cocompact
properly discontinuous actions on length spaces, in every dimension. The space with the stable norm is any
normed space `W` with a linear isometry from `V`.

**8.5.10, 8.5.11, 8.5.12, 8.5.14.** *Encoding*, Section 8.5.2 (`theorem_8_5_10`, `remark_8_5_11`,
`corollary_8_5_12`, `lemma_8_5_14`): Loops in the torus are given by their lifts, and `ℓ (v)` is the infimum
of `d (x, x + v)`; `translationLength_isLeast` proves that it is the smallest length of a curve from a point
`x` to `x + v`. The length metric of the torus itself does not occur.

**8.5.13 Corollary.** *More general*: Proved in every dimension, from Remark 8.5.9 and not from Theorem
8.5.10.

**8.5.14 Lemma.** *More general*: The library version `exists_chord` holds for every real part `a w`,
`0 < a < 1`, of the vector `w`. The proof uses the theorem of Poincaré and Miranda and no separation theorem
for the cylinder.

**8.5.17, 8.5.18.** *Reading* (`definition_8_5_17`, `proposition_8_5_18`): The volume is the Riemannian volume
of a continuous periodic Riemannian metric on `ℝⁿ`. For other periodic length metrics the statement holds for
every invariant measure that is finite on compact sets, with the cube `[0, 1)ⁿ` (more general).

**8.5.20 Theorem.** *Encoding*: For `n = 0` the number `(2 / n)ⁿ` is `1`.

**8.5.21 Exercise.** *Addition*: `isLUB_cubeRatio`: `λ (D)` is a least upper bound, and `n⁻ⁿ ≤ λ (D) ≤ 1`.

**8.5.22 Exercise.** *Addition*: The metrics are smooth, and `C` is an arbitrary real number.

### Chapter 9

**9.1.1 Definition.** *Encoding*: The space is a metric space; a space with the condition is locally geodesic,
and the property of a length space is not part of the definition. The distance in the comparison triangle is
given by the formula `cevianDist`.

**9.1.2 Definition.** *Reading*: The point `d` is an `ε`-midpoint of `a` and `c`, the ends of the side whose
midpoint is used in the comparison triangle. The perimeter is less than `2π / √k`. The function `f` depends on
`a`, `b`, `c` and not on `d`.

**9.1.3 Proposition.** *Reading*: Locally complete means that every point has a complete neighbourhood.

**9.1.3 Proposition.** *Addition*: Definition 9.1.1 implies the condition of 9.1.2 in every metric space.

**9.1.4 Example.** *Reading*: The discs with the radii `1 / (k + 1)²` overlap for `k ≥ 2`. The induced length
metric is finite, and the definition of curvature at most `κ` fails at the origin because some shortest paths
are missing. This is shown for every `κ`.

**9.1.5, 10.2.1.** *Reading* (`example_9_1_5`, `example_10_2_1`): In the remarks on products with a bound
`k < 0` (`k > 0`) the factors are length spaces with finite distances; then one of them has at most one point.

**9.1.7 Example.** *More general*: Proved for the complement of any open ball in `ℝⁿ`, `n ≥ 3`.

**9.1.9 Example.** *Encoding*: The circular cone is `x² + y² = c z²`, `z ≥ 0`, with `c > 0`. The completion is
given by an isometric embedding of the cone without the origin in a complete space as the dense complement of
one point.

**9.1.9 Example.** *Addition*: No neighbourhood of the origin satisfies an upper curvature bound.

**9.1.10 Example.** *Addition*: The equivalence for lower curvature bounds is included (end of Section 6.5, p.
240).

**9.1.10 Example.** *Addition*: `riemannianManifold_curvatureBounded`: every Riemannian manifold has curvature
bounded above and below in the sense of Definition 4.6.5. `riemannianManifold_normalBalls`: uniform normal
balls (Definition 9.1.15) and convex balls for compact sets.

**9.1.15 Definition.** *Encoding*: The convexity radius has values in `[0, ∞]`.

**9.1.17 Proposition.** *More general*: Completeness and local compactness are not used, and no curvature
bound outside the ball.

**9.1.17 Proposition.** *Correction*, part 3: The radius of the ball is at most `π / (2 √k)`. In a cap of
radius less than `π / 2` of the unit sphere there are larger balls that are not convex.

**9.1.18 Remark.** *More general*: The space is locally contractible and has a universal covering for every
upper curvature bound, not only for nonpositive curvature. For the covering the space is path-connected.

**9.1.19 Proposition.** *Reading*: The vertices are distinct and the perimeter is less than `2π / √k`, so that
the comparison triangle exists. A normal ball for `k = 1` can contain triangles of larger perimeter, for
example in a tripod with legs of length close to `π / 2`.

**9.1.19 Proposition.** *Encoding*: The `k`-plane is any metric space `M` in which the comparison holds with
equality; `proposition_9_1_19_model` proves that there is one with all comparison triangles. The full triangle
is the union of the shortest paths from one vertex to the opposite side; in a Euclidean space it is the convex
hull (`TopComb.NormalBalls.fullTriangle_eq_convexHull`). The images of the sides are the sides, since shortest
paths in a normal region are unique.

**9.1.21 Theorem.** *More general*: Local compactness is not assumed. If the common set is complete, the
spaces need not be complete, and local convexity of the sets suffices.

**9.1.21 Theorem.** *Reading*: The common set is not empty. Convexity is Definition 3.6.5, and the sets need
not be closed.

**9.1.21 Theorem.** *Encoding*: The glued space is `GlueSpace`. By `theorem_9_1_21_metric` it is isometric to
the metric quotient of the disjoint union.

**9.1.22 Remark.** *Reading*: For finitely many components the statement is that the space of 9.1.21 satisfies
again the assumptions of the theorem.

**9.1.22 Remark.** *Restricted*: Infinitely many components are treated when all are glued along one common
set, with a common radius at each point of it. Infinite chains with different convex sets are not covered.

**9.1.25 Proposition.** *More general*: Proved for curvature bounded above, without completeness, for `a > 0`.

**9.1.26 Example.** *Reading*: The cone over the line is not a surface near its vertex. "Boundary point" is
read as in 9.1.25: a point whose small punctured balls are contractible. The vertex is the only such point.

**9.1.27 Exercise.** *Correction*, part 1: A boundary point has arbitrarily small neighbourhoods `V` with
`V \ {p}` contractible. One neighbourhood is not enough: a sphere without a point is contractible. The surface
is a topological surface with boundary (more general).

**9.1.27 Exercise.** *Reading*, part 2: The statement that fails without an upper curvature bound is
Proposition 9.1.25. The example is the cone of total angle `π`.

**9.1.28 Proposition.** *Restricted*: The space has curvature bounded above, with a bound that may depend on
the point; the book assumes no bound. The bound is used to show that a limit of extensions is a shortest path
near its end. The geodesic is defined on an interval with more than one point, open or closed.

**9.1.30 Corollary.** *Reading*: The extended geodesic is a shortest path up to the distance `r` from `p`, so
that it reaches the sphere of radius `r`.

**9.1.32 Example.** *Encoding*: The segments are numbered from `0`, so the segment with number `n` has the
length `1 / (n + 1)`.

**9.1.32 Example.** *Reading*: That `0` has no round neighbourhood means that the conclusion of 9.1.30 fails
at `0`: for every `r > 0` there is a geodesic from `0` whose extensions all stay at distance less than `r`.

**9.1.35 Exercise.** *Reading*: The curvature is bounded above, as in Corollary 9.1.30, to which the hint
refers.

**9.1.36 Example.** *Addition*: The space of directions is countable, infinite and discrete, and any two
directions have the distance `π`.

**9.1.39, 9.1.44, 9.1.45.** *More general* (`lemma_9_1_39`, `theorem_9_1_44`, `corollary_9_1_45`):
Completeness and local compactness are not used.

**9.1.40 Remark.** *Reading*: The equivalence of the two definitions is Theorem 9.1.48. The obstacle is stated
as: in a locally compact space, if `K_p` is the Gromov–Hausdorff tangent cone, then `Σ_p` is compact.

**9.1.42 Remark.** *Restricted*: The first statement is proved for the space `Y` of 9.1.41: no ball about the
origin is homeomorphic to an open subset of the tangent cone. The sentence on lower curvature bounds is not
part of the statement.

**9.1.43 Remark.** *Restricted*, the text before the remark, `exp_p`: Near the origin `exp_p` is defined
everywhere if the space is geodesically complete and locally compact with curvature bounded above. Without
geodesic completeness the domain need not be dense near the origin, as in the bouquet 9.1.32.

**9.1.43 Remark.** *Reading*: `exp_p` is defined on the image of a ball about `p` under `log_p`. The constant
is `1 + δ` for a small ball (addition).

**9.1.44, 9.1.45.** *Addition* (`theorem_9_1_44`, `corollary_9_1_45`): The comparison holds in the large:
`K_p` is a CAT(0) space and `Σ_p` a CAT(1) space.

**9.1.45 Corollary.** *Addition*: The length metric induced by the angle is finite exactly on the connected
components of `Σ_p`, and each component is a CAT(1) space.

**9.1.46, 9.1.48.** *More general* (`proposition_9_1_46`, `theorem_9_1_48`): The metric need not be intrinsic
outside small balls.

**9.1.46 Proposition.** *Addition*: Every point of `Σ_p` is the direction of a shortest path.

**Chapter 9, Section 2.** *Reading*, Hadamard spaces: A Hadamard space is a complete space with the CAT(0)
comparison in the large. By the theorem of Cartan and Hadamard this is the same as a complete simply connected
length space of nonpositive curvature.

**9.2.2, 9.2.8.** *More general* (`theorem_9_2_2`, `corollary_9_2_8`): The spaces need not be locally compact.

**9.2.3 Lemma.** *More general*: The parameters are any interval, also an unbounded one.

**9.2.4 Lemma.** *More general*: The space is complete, and `r` is less than the convexity radius of the
geodesic.

**9.2.5 Remark.** *Addition*: The distance `d(α t, β t)` is at most `t d(α 1, β 1)`.

**9.2.6 Remark.** *Reading*: Every minimizing broken geodesic is a geodesic, if `10 r` is less than the
convexity radius and `c / N < r`, where `c` is the speed of `γ`. The existence of a minimum is a separate
statement for complete locally compact length spaces.

**9.2.7 Remark.** *Reading*: The map to the tangent cone is not injective if two geodesics with the same
direction exist such that none is a part of the other. The comb tree is an example.

**9.2.8 Corollary.** *Reading*: Geodesic loops are parametrized on `[0, 1]` with constant speed; the constant
loop is the geodesic loop of the trivial class. Addition: the geodesic loop is a shortest loop of its class.

**9.2.9 Theorem.** *Reading*: `k ≤ 0`. A Hadamard space of curvature at most `k` with `k > 0` has curvature at
most `0` by definition.

**9.2.10 Remark.** *More general*: For every real `k`.

**9.2.11 Remark.** *Reading*: The space is nonempty.

**9.2.12, 9.2.17.** *Encoding* (`definition_9_2_12`, `definition_9_2_17`): Convexity is defined by shortest
paths; the equivalence with the condition for all geodesics is proved. A `λ`-convex function has the parameter
`2λ`.

**9.2.12 Definition.** *More general*: The definition is stated for metric spaces, not only for length spaces.

**9.2.13–9.2.16.** *More general* (`proposition_9_2_13`, `corollary_9_2_14`, `corollary_9_2_15`,
`corollary_9_2_16`): Completeness is not assumed. In 9.2.15 local compactness is not assumed, which the
printed proof uses; in 9.2.16 the isometry need not be surjective.

**9.2.18 Proposition.** *Reading*: The metric is strictly intrinsic, as in 9.2.12 and 9.2.20. This is used for
the direction from convexity to midpoints.

**9.2.19 Theorem.** *Reading*: In the second part the space is nonempty.

**9.2.20 Proposition.** *Reading*: The space is nonempty.

**9.2.21, 9.2.22.** *More general* (`definition_9_2_21`, `exercise_9_2_22_continuous`): Masses may be zero,
but not all of them. The Lipschitz constant is `1`, for the weighted mean of the distances of the points.

**9.2.23–9.2.25.** *Reading* (`definition_9_2_23`, `proposition_9_2_24`, `exercise_9_2_25`): The sets are
nonempty.

**9.2.25 Exercise.** *Addition*: An explicit estimate: `d(a, b)² ≤ δ (r(A) + r(B) + δ)` for the Hausdorff
distance `δ` and the circumradii.

**9.2.26 Definition.** *Encoding*: A line is an isometric embedding of `ℝ`, a ray one of `[0, ∞)`; the
equivalence with the printed description is proved.

**9.2.26 Definition.** *Reading*: Two lines `γ` and `σ` are parallel if the distance of `γ t` and `σ t` is
bounded. The condition is written out in the statements.

**9.2.27 Exercise.** *Reading*: For lines the statement holds up to reversing one of them; `t` and `−t` in `ℝ`
show that this is needed.

**9.2.27 Exercise.** *More general*: The statement holds in every metric space.

**9.2.28 Proposition.** *More general*: The proof covers all complete spaces; the book proves the locally
compact case. The shortest paths from the point to the points of the ray converge by an estimate instead of
compactness.

**9.2.29 Theorem.** *More general*: Completeness of the space is not assumed. The proof uses the convexity of
the distance and an inequality for quadrangles in place of Lemma 9.2.30.

**9.2.29 Theorem.** *Reading*, second part: The space is a CAT(0) space, and the bound `k < 0` is the local
one.

**9.2.30 Lemma.** *Reading*: Consecutive vertices are different, so that the angles are defined; opposite
vertices may coincide, and the plane quadrangle may be degenerate. "Planar quadrangle" means a convex one: the
diagonals of the four points in the plane meet, and the region is their convex hull. The boundary of the
region is the union of the four sides, and is mapped onto the quadrangle.

**9.2.30 Lemma.** *More general*: Completeness is not assumed. In the library the statement is also proved for
normal regions in spaces of nonpositive curvature. The plane quadrangle has the same angles.

**9.2.30 Lemma.** *Encoding*: The isometry is given as a map on the plane that preserves the distances in the
region.

**9.2.31 Theorem.** *More general*: Completeness is assumed in the second part only. The product is written
`ℝ × Z`.

**9.2.31 Theorem.** *Addition*: For the union `Y` of all lines parallel to a line, `Y` is convex and closed,
and the factor `Z` can be chosen as a convex and closed subset of `Y`.

**9.3.3 Theorem.** *Addition*: The step on shortest loops has a statement of its own: closed geodesics in free
homotopy classes.

**9.3.4 Corollary.** *Reading*: The proof uses the axis of the whole subgroup, because the statement does not
follow from 9.3.2 and 9.3.3 alone for groups that are not finitely generated.

**9.3.5 Theorem.** *Correction*: The torus is immersed: a map `φ` from a flat torus `ℝᵏ / L` to `X` preserves
the distances in all balls of a certain radius and maps small balls onto convex sets. It is not injective in
general: a flat Klein bottle contains no subset isometric to a flat torus of dimension two, but its
fundamental group contains `ℤ²`. The image of the fundamental group of the torus is `G` up to the change of
the base point along a path. The rank is the rank as a module over `ℤ`.

**9.3.5 Theorem.** *More general*: `k > 1` is not needed, and `G` is not assumed finitely generated.

**9.3.5 Theorem.** *Addition*: Abelian subgroups are isomorphic to `ℤᵏ`. The text before the theorem has a
statement of its own: two commuting elements that belong to no common cyclic subgroup come from a flat torus
of dimension two.

**9.4.1–9.4.6.** *Restricted* (`definition_9_4_1`, `exercise_9_4_3`, `theorem_9_4_4`, `exercise_9_4_6_le`):
The space is a Euclidean space, or a real inner product space of any dimension, in place of a complete
manifold of nonpositive curvature. The gluing on p. 345 (`exists_isDevelopment` in the library) is for all
complete CAT(κ) spaces.

**Section 9.4, systems of balls as billiards.** *Encoding*, p. 342: The configuration space has the
coordinates `√(m i) • a i`; the kinetic energy is without the factor `1 / 2`.

**Section 9.4, the elastic collision of two balls.** *Addition*, p. 342: The conservation laws determine the
elastic collision.

**9.4.1 Definition.** *More general*: Walls need not be closed or smooth or have interior points; a reflection
is at a supporting hyperplane. For closed smooth walls with interior points the printed conditions are
equivalent. Collisions with several walls at the same time are not excluded.

**9.4.1 Definition.** *Reading*: A smooth boundary means a unique supporting hyperplane at every boundary
point. A tangential contact is not a collision.

**9.4.1 Definition.** *Addition*: The law of reflection is equivalent to minimal length; trajectories on
compact intervals are finite broken lines.

**9.4.3 Exercise.** *More general*: In the library the constant is explicit, the condition holds for all `ε`,
and the dimension is arbitrary.

**9.4.4 Theorem.** *Restricted*: Two walls. The bound is explicit, `2 (c + 1)² + 4`, for all trajectories in a
ball of radius `ε₀ / 2`.

**9.4.4 Theorem.** *Addition*: The proof compares lengths in the Euclidean space and does not use the glued
space.

**9.4.6 Exercise.** *More general*: At most one collision of two balls for all masses and radii.

**9.4.6 Exercise.** *Restricted*: Three balls: an example with four collisions, for all equal masses and equal
radii. The upper bound is not proved.

### Chapter 10

**Section 10.1, Alexandrov spaces.** *Reading*, p. 351: The comparison is required for all triangles, not only
for small ones, and any two points are joined by a shortest path. For `κ > 0` the distances are at most
`π / √κ`; this replaces the list of excluded one-dimensional spaces.

**10.1.1 Proposition.** *Encoding*: The comparison angle is a function of three real numbers with the value
`0` if a side at the vertex has length `0` or `π / √κ`.

**10.1.2 Exercise.** *Encoding*: The two geodesics are parametrized such that they agree on the common
interval.

**10.1.2, 10.1.4, 10.1.5.** *More general* (`exercise_10_1_2`, `exercise_10_1_4`, `exercise_10_1_5`): The
space need not be complete or locally compact.

**10.1.5 Exercise.** *Correction*: Two shortest paths with two common points coincide between these points, or
the points are the end points of both. Two pieces of one shortest path show that the first case occurs, which
the printed text does not mention.

**10.2.1 Example.** *More general*: The local bound is also given without completeness.

**10.2.2 Example.** *More general*: The cones over the unit spheres of all real inner product spaces, for all
`k`. The sphere of radius `1 / √k` is the unit sphere with the metric multiplied by `1 / √k`, and the
hyperbolic space of curvature `k` is the one of curvature `-1` multiplied by `1 / √(-k)`.

**10.2.2 Example.** *Addition*: The angle at the origin of two rays is the distance of their points in the
base.

**10.2.3 Theorem.** *Reading*: In the first part the space `X` is not empty. The cone has the distance from
the angles `min(d, π)`, so it is defined for every `X`; for distances at most `π` it is the cone of Example
10.2.2.

**10.2.3 Theorem.** *More general*: In the second part `X` is not assumed to be complete, because this
follows. The bound `2π` for the perimeters may be replaced by the condition that distances are at most `π`,
which belongs to the definition of the cone; the bound is then a consequence (`theorem_10_2_3_2_of_dist_le`).

**10.2.3 Theorem.** *Addition*: `theorem_10_2_3` states both parts as an equivalence. It contains the cone
over two points at distance `π`.

**10.2.4 Proposition.** *Restricted*: For the definition of the bound by triangles the space is locally
compact, as in the book's proof. For the definition by the quadruple condition there is no such hypothesis.

**10.2.4 Proposition.** *Addition*: The comparison for all triangles passes to quotients of locally compact
Alexandrov spaces.

**10.2.5 Exercise.** *Encoding*: The cone is given by its polar coordinates: a surjective map from pairs of a
radius and a point of `P²`, with the distances of the cone and the identification of the pairs with radius
`0`.

**10.3.1 Theorem.** *More general*: The space need not be locally compact, and shortest paths between points
at a large distance need not exist. The statement for complete length spaces concerns the points of the
shortest paths that exist; `theorem_10_3_1_geodesic` and `theorem_10_3_1_locallyCompact` give equivalences
with the notion in the large.

**10.3.1 Theorem.** *Addition*: `theorem_10_3_1_quadruple` is the version for four points, in which no
shortest paths occur.

**10.3.2 Remark.** *Reading*: The comparison in the large is required for perimeters less than `2π / √κ`. If
the perimeter is `2π / √κ` and two sides are shorter than `π / √κ`, then the angle between them is `π`
(`remark_10_3_2_perimeter_eq`).

**10.4.1, 10.4.2.** *Encoding* (`theorem_10_4_1`, `corollary_10_4_2`): The convention on p. 351 is a
hypothesis: the space is not isometric to the line, the half-line, a segment longer than `π / √κ` or a circle
longer than `2π / √κ`. The circle of length `ℓ` is `AddCircle ℓ`.

**10.4.1 Theorem.** *Addition*: The excluded spaces have curvature at least `κ` for every `κ`, and to exclude
them is equivalent to the bound for the diameter (`exceptional_spaces_iff`, `exceptional_spaces_curvature`).

**10.4.3 Exercise.** *Correction*: The space `Y` is an Alexandrov space of curvature at least `1` or consists
of two points at distance `π`. The second case occurs exactly for the circle of length `2π`
(`exercise_10_4_3_of_not_circle`, `exercise_10_4_3_circle`), as in Theorem 10.2.3 (2).

**10.4.3 Exercise.** *Encoding*: The circle of length `2π` is the unit circle of the complex plane with the
angular metric, `AngSphere ℂ`.

**10.4.3 Exercise.** *More general*: `exercise_10_4_3_iff` needs no compactness, and contains the converse.

**10.4.5 Exercise.** *Reading*: The radius is the smallest `r ≥ 0`, so that a space with one point has radius
`0`. `exercise_10_4_5_radius` shows that the smallest number exists for compact spaces.

**10.4.5 Exercise.** *More general*: The first part holds for all nonempty bounded spaces, with the infimum of
the radii.

**10.5.1, 10.5.4, 10.5.5, 10.5.6.** *Encoding*, Section 10.5 (`theorem_10_5_1`, `lemma_10_5_4`,
`corollary_10_5_5_1`, `lemma_10_5_6_1`): Nonnegative curvature is the comparison for all triangles in a
geodesic space. For complete spaces with shortest paths this is equivalent to the definition by small
triangles, by `theorem_10_3_1_geodesic`.

**10.5.1, 10.5.4, 10.5.5, 10.5.6.** *More general*, Section 10.5 (`theorem_10_5_1`, `lemma_10_5_4`,
`corollary_10_5_5_1`, `lemma_10_5_6_1`): Local compactness is not assumed. Completeness is assumed for Theorem
10.5.1 only.

**10.5.3 Definition.** *Encoding*: Parallel lines are defined by a formula for the distances of their points;
`definition_10_5_3` is the equivalence with the definition of the book.

**10.5.4 Lemma.** *Reading*: The angle is the one at a point `x` of the line that is different from the other
two vertices. The statement includes that the angle exists.

**10.5.6 Lemma.** *Reading*: Lines with the same points are regarded as equal.

**10.6.1, 10.6.5.** *Reading* (`theorem_10_6_1`, `corollary_10_6_5`): The open sets are nonempty; the empty
set has dimension `0`. The spaces are length spaces.

**10.6.2 Lemma.** *Correction*: The constant for `κ < 0` is `sinh (√(-κ) l R) / sinh (√(-κ) R)`, with the
square root of `-κ`. With `-κ` in its place the number is larger for `-1 < κ < 0`, and the inequality fails in
the plane of curvature `κ`.

**10.6.2 Lemma.** *Encoding*: `f x` is given by its distances from `p` and `x`; in these spaces such points
are the points of shortest paths.

**10.6.3 Exercise.** *Reading*: The space is connected, and the open sets are nonempty. The curvature bound
may depend on the point.

**10.6.4 Remark.** *Restricted*: Without local compactness, any two points are assumed to be joined by a
shortest path.

**10.6.6 Theorem.** *Encoding*: `μ_n` is the Hausdorff measure normalized by the unit cube, with values in
`[0, ∞]`; no value is excluded. The volume in the space form is that of the ball about the apex of the cone of
curvature `κ` over a unit sphere; `space_form_volume` shows that this is the volume of all balls of the radius
in Euclidean spaces, spheres and hyperbolic spaces.

**10.6.6 Theorem.** *Reading*: For `κ > 0` the convention on p. 351 on one-dimensional spaces is a hypothesis.

**10.6.6 Theorem.** *More general*: `theorem_10_6_6_closedBall` has no local compactness, and compares a
closed ball with a smaller open ball.

**10.6.6 Theorem.** *Addition*: The proof uses thin shells and not formula (10.5).

**10.6.8 Theorem.** *Encoding*: `μ_n` is the Hausdorff measure normalized by the unit cube, with values in
`[0, ∞]`. The number `modelVolume k n r` is the volume of the ball in the space of constant curvature, see
`space_form_volume`.

**10.6.8 Theorem.** *More general*: `n = 0` is included, and the spaces need not be locally compact;
`theorem_10_6_8_local` is for complete locally compact length spaces with the local definition of curvature
and the convention on p. 351. The library has the inequality for dimension at most `n`.

**10.6.9 Corollary.** *Encoding*: The sphere `S^n` is the unit sphere of `ℝⁿ⁺¹` with the angular metric.

**10.6.10 Proposition.** *Encoding*: The space of constant curvature is the `k`-cone over the unit sphere of
`ℝⁿ`. `proposition_10_6_10_space_forms` has the Euclidean space, spheres and hyperbolic spaces as targets.

**10.6.11 Lemma.** *Reading*: For `k > 0` the `k`-cone is the spherical one of diameter `π / √k`. The
statement is for every choice of the shortest paths; `lemma_10_6_11_exists` shows that such maps exist.

**10.7.1 Proposition.** *Reading*: The limit is complete; without this a dense subset of a limit is also a
limit.

**10.7.1 Proposition.** *Reading*: Shortest paths in the limit exist if it is locally compact, or if it is a
pointed limit of proper spaces. In general the limit is a length space with the quadruple condition (10.1) for
all points: `proposition_10_7_1_quadruple`, `proposition_10_7_1_pointed_quadruple`.

**10.7.1 Proposition.** *Addition*: `proposition_10_7_1_local` is for the local definition of curvature,
without the convention on p. 351. The library has all statements for curvature bounds `k_i` that converge to
`k`.

**10.7.2 Theorem.** *Encoding*: The classes `𝔐(n, k)` and `𝔐(n, k, D)` are sets in Mathlib's space `GHSpace`
of isometry classes of nonempty compact spaces. For `k > 0` the convention on p. 351 is part of the class.
One-point spaces belong to it, and `D` is any real number.

**10.7.2 Theorem.** *Addition*: `theorem_10_7_2_sequences` is the form with converging subsequences.

**10.7.4 Remark.** *Reading*: The constant `c` depends on `n`, `k`, `D` and also on `ε`.

**10.7.6 Remark.** *Reading*: The spaces `cX` are for compact nonempty `X`. The two circles of the tori have
the same length `a`, which is arbitrary; the product has the Euclidean product metric.

**Chapter 10, Sections 8–9.** *Encoding*, 10.8.1–10.8.24: Alexandrov spaces are the spaces with
`IsAlexandrov κ X`: complete, with shortest paths between all points, and with curvature at least `κ` in the
large. They need not be locally compact. The comparison angles are those of the plane of curvature `κ`.

**10.8.4 Theorem.** *Addition*: The two forms of (3) are separate items of the equivalence, and the theorem
includes `n = 0`.

**10.8.4 Theorem.** *Encoding*: The Lipschitz distance and the Gromov–Hausdorff distance have values in
`[0, ∞]`. The balls in (3) are closed.

**10.8.6 Theorem.** *Reading*: For `n = 1` the space of directions has one or two points, and two points have
distance `π` (`corollary_10_9_6_one`). Two points at distance `π` are not an Alexandrov space, because no
shortest path joins them.

**10.8.6, 10.9.6.** *Addition* (`theorem_10_8_6`, `corollary_10_9_6`): For `n ≥ 2` the space of directions is
nonempty and compact. `dimension_of_cone` is the fact on dimensions that is left to the reader on p. 393: the
cone over an `m`-dimensional Alexandrov space of curvature at least `1` has dimension `m + 1`.

**10.8.9 Definition.** *Reading*: `m`-strained means `(m, ε)`-strained with `ε = 1 / (100 m)`. The condition
with some smaller `ε` is the same, see `definition_strained_point`.

**10.8.11 Definition.** *Encoding*: The strainer numbers have values in `ℕ∞`; every point is `0`-strained.

**10.8.12 Proposition.** *Restricted*: Shortest paths exist in the class of spaces used here, so the form with
almost shortest paths is not stated.

**10.8.12 Proposition.** *Reading*: In part (1) the new points are different from `p`.

**10.8.13, 10.8.14.** *Reading* (`lemma_10_8_13`, `lemma_10_8_14`): The forms with explicit distances are for
curvature at least `0`, the case of the proofs in the book, and with `q ≠ p`. The difference of angle and
comparison angle is `≥ 0`; it is `0` in Euclidean spaces.

**10.8.13, 10.8.14.** *Addition* (`lemma_10_8_13`, `lemma_10_8_14`): For all `κ` the inequalities hold for all
points of a neighbourhood of `p`: `lemma_10_8_13_locally`, `lemma_10_8_14_locally` (there `ε ≤ 1 / 20`).

**Section 10.8, formula (10.7).** *Reading*: The inequality is not strict; there is equality if `x`, `y`, `z`
are on one line.

**10.8.18 Theorem.** *Reading*: The chart has values in `ℝ^m`, where `m` is the strainer number at the point.
For `m = 0` the point is isolated.

**10.8.18 Theorem.** *More general*: The constants are `√m` for the map and `50 m` for its inverse;
`theorem_10_8_18_constant` has `500 m`.

**10.8.18, 10.8.19.** *Addition* (`theorem_10_8_18`, `remark_10_8_19`): The estimates come from the law of
cosines to first order at points near `p` and from changing one coordinate after the other.

**10.8.19 Remark.** *Reading*: The number `ε` depends only on `m` and on the desired constant `1 + η`, and `m`
is the strainer number at the point.

**10.8.20 Corollary.** *More general*: Bounded closed sets are compact.

**10.8.21, 10.8.22.** *More general* (`corollary_10_8_21`): One statement without local compactness; also for
the strainer number at every point.

**10.8.23 Corollary.** *Addition*: The charts are bi-Lipschitz with constants that depend only on `n`.

**10.8.25 Corollary.** *Reading*: The limit is complete.

**10.8.25 Corollary.** *More general*: In the pointed version the spaces are not assumed to be locally
compact.

**10.9.1 Proposition.** *Reading*: The space of directions is the completion of the space of directions of
shortest paths. The proof shows that the space before the completion is totally bounded.

**10.9.2 Lemma.** *Reading*: "Separated by `ε r`" means that the distances are at least `ε r`.

**10.9.2 Lemma.** *More general*: `lemma_10_9_2_explicit` has the constant `(5 cosh (√(-k) ⬝ 5 r / 2)) ^ n`,
all radii, closed balls and dimension at most `n`. The set is not assumed to be finite.

**10.9.3 Theorem.** *Encoding*: The Gromov–Hausdorff tangent cone is the limit of the pointed spaces `(λX, p)`
for `λ → ∞`. The theorem also says that every complete limit is isometric to the cone.

**10.9.4 Remark.** *Reading*: The distortion of the logarithmic map is measured by `ε (|px| + |py|)`. The
angle is that of any two shortest paths from `p` to `x` and `y`; `angle_eq_dist_direction` shows that they
form an angle.

**10.9.4 Remark.** *More general*: The comparison angle can be taken in the plane of any curvature. The
distances of `x` and `y` from `p` need not be comparable.

**10.9.7 Definition.** *Reading*: The isometry of the tangent cone with `ℝⁿ` need not send the origin to `0`.

**10.9.7 Definition.** *Addition*: The definition is for all metric spaces; an Alexandrov space with a regular
point for `n` has the dimension `n`.

**10.9.10 Lemma.** *Addition*: `lemma_10_9_10_pair` also allows a pair of points at distance `π` and all `n`,
and uses only the distances `|x_i y_i|` and `|x_i x_j|`. This is the form needed for spaces of directions and
for the induction, whose first step is a pair of points.

**10.9.11 Exercise.** *Reading*: The two assertions are for the same collection of points; the condition on
the dimension is `dim Y + 1 = n`.

**10.9.13 Corollary.** *Reading*: The Alexandrov space has finite dimension, as in the proof.
`corollary_10_9_13` names the open dense sets.

**10.9.15 Exercise.** *Reading*: In (1) the base of the spherical cone is an Alexandrov space of curvature at
least `1` or a pair of points at distance `π`. The pair is needed for `n = 1`: the suspension over it is the
circle of length `2π`.

**10.9.15 Exercise.** *Encoding*: In (3) the condition is `μ_n(S^n) < μ_n(X) + δ` in `[0, ∞]`.

**10.9.16 Theorem.** *Addition*: The neighbourhood can be taken open and in every given neighbourhood.
`theorem_10_9_16_explicit` has the explicit bound that is mentioned on p. 397: every `δ` with
`24 (n + 1) δ ≤ 1` and `200 (n + 1)³ δ ≤ ε`.

**10.9.18 Remark.** *Restricted*: The convexity of the set of `ε`-regular points, which rests on a theorem of
Petrunin, is not included. A Euclidean neighbourhood is obtained for `48 (n + 1) ε ≤ 1`.

**10.9.20 Exercise.** *Encoding*: That `X` is a manifold is stated as the existence of an atlas of charts with
values in `ℝⁿ`.

## Checking

```
scripts/verify.sh
```

builds the package, checks the axioms of all statements and replays the package's modules through Lean's
kernel.
