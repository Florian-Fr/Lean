module

public import TopComb.MetricThickening.Circle.HomotopyType
public import ThickeningsOrbitopes.CircleConjecture
public import ThickeningsOrbitopes.SphereRetract
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Corollary 21, Theorem 23 and the homotopy type of `VR^m(S¹; r)` for `r < 2π/3`

Let `2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)`, `k ≥ 1`. The arguments of Corollary 21 and Theorem 23
are proved for every `k` for which `ι : ∂B_{2k} → VR^m(S¹; r)` is continuous (Lemma 20) and
`sm_{2k}(ι(x)) = x` on `∂B_{2k}` (Corollary 12). Then `p ∘ sm_{2k} ∘ ι` is the identity of
`∂B_{2k} ≅ S^{2k−1}`, so `S^{2k−1}` is a retract of `VR^m(S¹; r)`, and

* `H_{2k−1}`, `H^{2k−1}` (integral singular homology and cohomology) and `π_{2k−1}` of
  `VR^m(S¹; r)` are nontrivial (`nontrivial_groups_of_iota`);
* if Conjecture 22 holds at `r`, then `ι ∘ p ∘ sm_{2k}` is homotopic to the identity by the
  linear homotopy, so `VR^m(S¹; r) ≃ S^{2k−1}` (`homotopyEquiv_of_conjecture22At`,
  `conjecture6_of_conjecture22`).

For `k = 1` both conditions on `ι` are proved (`continuousOn_iota_one`, `smExt_iota_one`), which
gives Corollary 21 and Theorem 23 for `k = 1` (`corollary_21_one`, `theorem_23_one`). With
Conjecture 22 for `k = 1` (`conjecture22_one`) this proves `VR^m(S¹; r) ≃ S¹` for `0 ≤ r < 2π/3`
(`vrm_lt_two_pi_div_three`).

The proofs are in the library module `TopComb.MetricThickening.Circle.HomotopyType` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.pathConnectedSpace_geoSphere_one]
alias pathConnectedSpace_geoSphere_one := TopComb.CircleThickening.pathConnectedSpace_geoSphere_one

@[inherit_doc TopComb.CircleThickening.pathConnectedSpace_vrm]
alias pathConnectedSpace_vrm := TopComb.CircleThickening.pathConnectedSpace_vrm

@[inherit_doc TopComb.CircleThickening.iotaMap, reducible]
alias iotaMap := TopComb.CircleThickening.iotaMap

@[inherit_doc TopComb.CircleThickening.smProj_comp_iotaMap]
alias smProj_comp_iotaMap := TopComb.CircleThickening.smProj_comp_iotaMap

@[inherit_doc TopComb.CircleThickening.nontrivial_groups_of_iota]
alias nontrivial_groups_of_iota := TopComb.CircleThickening.nontrivial_groups_of_iota

@[inherit_doc TopComb.CircleThickening.diam_union_iota_eq]
alias diam_union_iota_eq := TopComb.CircleThickening.diam_union_iota_eq

@[inherit_doc TopComb.CircleThickening.homotopyEquiv_of_diameterConditionAt]
alias homotopyEquiv_of_conjecture22At :=
  TopComb.CircleThickening.homotopyEquiv_of_diameterConditionAt

@[inherit_doc TopComb.CircleThickening.sphereHomotopyType_of_diameterCondition]
alias conjecture6_of_conjecture22 :=
  TopComb.CircleThickening.sphereHomotopyType_of_diameterCondition

@[inherit_doc TopComb.CircleThickening.nontrivial_groups_circle_below_two_pi_div_three]
alias corollary_21_one := TopComb.CircleThickening.nontrivial_groups_circle_below_two_pi_div_three

@[inherit_doc TopComb.CircleThickening.circleHomotopyType_of_diameterCondition]
alias theorem_23_one := TopComb.CircleThickening.circleHomotopyType_of_diameterCondition

@[inherit_doc TopComb.CircleThickening.vrm_lt_two_pi_div_three]
alias vrm_lt_two_pi_div_three := TopComb.CircleThickening.vrm_lt_two_pi_div_three

end ThickeningsOrbitopes
