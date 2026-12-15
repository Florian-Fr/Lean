module

public import TopComb.MetricThickening.Circle.CircleCase
public import ThickeningsOrbitopes.Inclusion
public import ThickeningsOrbitopes.BoundaryRep
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The case `k = 1`: the orbitope `B_2` is the unit disk

For `k = 1` the curve `sm_2` is the inclusion of `S¹` into `ℝ²` (`symMomentGeo_one`), so
`B_2 = conv(S¹)` is the closed unit disk (`orbitope_one`) and `∂B_2` is the unit circle
(`frontier_orbitope_one`). By Corollary 12 for `k = 1` the only finitely supported law `μ` on
`S¹` with `sm_2(μ)` a point `x` of `∂B_2` is a Dirac mass (`rep_eq_dirac_of_mem_frontier_one`),
namely the Dirac mass at `x` (`eq_dirac_of_smLaw_one_mem_sphere`). Hence `ι(x) = δ_x` on `∂B_2`
(`iota_one`), `sm_2(ι(x)) = x` (`smExt_iota_one`), and `ι : ∂B_2 → VR^m(S¹; r)` is continuous
for every `r ≥ 0` (`lemma_20_one`, Lemma 20 for `k = 1`).

The proofs are in the library module `TopComb.MetricThickening.Circle.CircleCase` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.symMomentGeo_one]
alias symMomentGeo_one := TopComb.CircleThickening.symMomentGeo_one

@[inherit_doc TopComb.CircleThickening.circleOfSphere, reducible]
alias circleOfSphere := TopComb.CircleThickening.circleOfSphere

@[inherit_doc TopComb.CircleThickening.symMomentGeo_circleOfSphere]
alias symMomentGeo_circleOfSphere := TopComb.CircleThickening.symMomentGeo_circleOfSphere

@[inherit_doc TopComb.CircleThickening.range_symMomentGeo_one]
alias range_symMomentGeo_one := TopComb.CircleThickening.range_symMomentGeo_one

@[inherit_doc TopComb.CircleThickening.orbitope_one]
alias orbitope_one := TopComb.CircleThickening.orbitope_one

@[inherit_doc TopComb.CircleThickening.frontier_orbitope_one]
alias frontier_orbitope_one := TopComb.CircleThickening.frontier_orbitope_one

@[inherit_doc TopComb.CircleThickening.eq_dirac_of_smLaw_one_mem_sphere]
alias eq_dirac_of_smLaw_one_mem_sphere := TopComb.CircleThickening.eq_dirac_of_smLaw_one_mem_sphere

@[inherit_doc TopComb.CircleThickening.iota_one]
alias iota_one := TopComb.CircleThickening.iota_one

@[inherit_doc TopComb.CircleThickening.smExt_iota_one]
alias smExt_iota_one := TopComb.CircleThickening.smExt_iota_one

@[inherit_doc TopComb.CircleThickening.continuous_circleOfSphere]
alias continuous_circleOfSphere := TopComb.CircleThickening.continuous_circleOfSphere

@[inherit_doc TopComb.CircleThickening.continuousOn_iota_one]
alias continuousOn_iota_one := TopComb.CircleThickening.continuousOn_iota_one

@[inherit_doc TopComb.CircleThickening.continuous_iotaAt_one]
alias lemma_20_one := TopComb.CircleThickening.continuous_iotaAt_one

end ThickeningsOrbitopes
