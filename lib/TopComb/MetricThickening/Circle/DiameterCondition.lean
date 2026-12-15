module

public import TopComb.MetricThickening.Metric
public import TopComb.Rips.Critical.GeoSphere
public import Mathlib.Topology.Homotopy.Equiv
public import TopComb.MetricThickening.Circle.Inclusion

@[expose] public section

/-!
# Conjectures 6 and 22 of arXiv:1907.06276, as definitions

## Conjecture 6

Conjecture 6 of arXiv:1907.06276 is open; it is stated here as a definition. The metric
thickening `VR^m(S¹; r)` is `TopComb.MetricThickening (TopComb.Rips.GeoSphere 1) r` (finitely
supported probability measures on `S¹` with support of diameter at most `r`, with the
1-Wasserstein metric), and `S^{2k−1}` is the unit sphere `TopComb.Examples.Sphere (2k − 1)` of
`ℝ^{2k}`.

## Conjecture 22

Conjecture 22 (open) says that for `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` and `μ ∈ VR^m(S¹; r)` the
support of `ι(p(sm_{2k}(μ)))` adds nothing to the diameter of the support of `μ`. It is stated for
all `k` in a relational form that does not use `ι` (`DiameterConditionAt k r`,
`DiameterCondition k`): every law `ν ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(ν) = p(sm_{2k}(μ))`
satisfies `diam(supp μ ∪ supp ν) = diam(supp μ)`. Whenever `ι(p(sm_{2k}(μ)))` is such a law, this is
the printed statement.
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips Real

/-- Conjecture 6 of arXiv:1907.06276: for `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` the metric thickening
`VR^m(S¹; r)` is homotopy equivalent to `S^{2k−1}`. -/
def SphereHomotopyType (k : ℕ) : Prop :=
  ∀ r : ℝ, 2 * π * (k - 1) / (2 * k - 1) ≤ r → r < 2 * π * k / (2 * k + 1) →
    Nonempty (ContinuousMap.HomotopyEquiv (MetricThickening (GeoSphere 1) r)
      (Examples.Sphere (2 * k - 1)))

/-- Conjecture 22 of arXiv:1907.06276 at the scale `r`, in relational form: for every
`μ ∈ VR^m(S¹; r)` and every `ν ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(ν) = p(sm_{2k}(μ))`,
`diam(supp μ ∪ supp ν) = diam(supp μ)`. -/
def DiameterConditionAt (k : ℕ) (r : ℝ) : Prop :=
  ∀ (μ : MetricThickening (GeoSphere 1) r) (ν : MetricThickening (GeoSphere 1) (faceScale k)),
    smExt k ν = radialProj k (smExt k μ) →
      Metric.diam ((↑μ.weights.support : Set (GeoSphere 1)) ∪ ↑ν.weights.support) =
        Metric.diam (↑μ.weights.support : Set (GeoSphere 1))

/-- Conjecture 22 of arXiv:1907.06276, in relational form: `DiameterConditionAt k r` for every
`r` with `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)`. -/
def DiameterCondition (k : ℕ) : Prop :=
  ∀ r : ℝ, 2 * π * (k - 1) / (2 * k - 1) ≤ r → r < 2 * π * k / (2 * k + 1) → DiameterConditionAt k r

end TopComb.CircleThickening
