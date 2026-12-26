module

public import TopComb.HausdorffDimension.CantorSet
public import TopComb.HausdorffDimension.SelfSimilar

/-!
# Hausdorff dimension of self-similar spaces: overview

A compact metric space `X` is the disjoint union of its images under finitely many maps `φ i : X →
X` that multiply all distances by constants `c i > 0` (`IsSplitting φ c`). The distances are in `[0,
∞]`.

* `IsSplitting.sum_rpow_dimH`: **Moran's equation** `∑ i, c i ^ d = 1` for the Hausdorff dimension
  `d` of `X`.
* `IsSplitting.hausdorffMeasure_dimH`: for at least two maps the dimension is finite, and the
  Hausdorff measure of `X` in this dimension is positive and finite.
* `dimH_cantorSet`: the Cantor set has dimension `log 2 / log 3`.
* `exists_isSplitting_dimH_eq_zero`: compactness is needed for Moran's equation.
* `isometry_of_edist_le`: a map of a compact space to itself that does not decrease distances is a
  surjective isometry.
-/
