module

public import TopComb.MetricThickening.Circle.DiameterCondition
public import ThickeningsOrbitopes.Inclusion
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Conjecture 6

Conjecture 6 of arXiv:1907.06276 is stated here as a definition. It was proved by Moy (Theorem 2 of
arXiv:2206.03539); that proof is not formalized here. The metric thickening `VR^m(S¹; r)` is
`TopComb.MetricThickening (TopComb.Rips.GeoSphere 1) r` (finitely supported probability measures on
`S¹` with support of diameter at most `r`, with the 1-Wasserstein metric), and `S^{2k−1}` is the unit
sphere `TopComb.Examples.Sphere (2k − 1)` of `ℝ^{2k}`.

# Conjecture 22

Conjecture 22 says that for `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` and `μ ∈ VR^m(S¹; r)` the
support of `ι(p(sm_{2k}(μ)))` adds nothing to the diameter of the support of `μ`. It is stated
for all `k` in a relational form that does not use `ι` (`Conjecture22At k r`, `Conjecture22 k`):
every law `ν ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(ν) = p(sm_{2k}(μ))` satisfies
`diam(supp μ ∪ supp ν) = diam(supp μ)`. Whenever `ι(p(sm_{2k}(μ)))` is such a law, this is the
printed statement.

The proofs are in the library module `TopComb.MetricThickening.Circle.DiameterCondition` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.SphereHomotopyType, reducible]
alias Conjecture6 := TopComb.CircleThickening.SphereHomotopyType

@[inherit_doc TopComb.CircleThickening.DiameterConditionAt, reducible]
alias Conjecture22At := TopComb.CircleThickening.DiameterConditionAt

@[inherit_doc TopComb.CircleThickening.DiameterCondition, reducible]
alias Conjecture22 := TopComb.CircleThickening.DiameterCondition

end ThickeningsOrbitopes
