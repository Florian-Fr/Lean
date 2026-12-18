module

public import TopComb.MetricThickening.Circle.CaseGeneral
public import ThickeningsOrbitopes.CaseTwo
public import ThickeningsOrbitopes.Corollary12
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Every `k`: Lemma 20, Corollary 21 and Theorem 23

By Corollary 12 (`corollary_12`), every boundary point `x` of `B_{2k}`, `k ≥ 1`, is `sm_{2k}(μ)`
for exactly one finitely supported law `μ` on `S¹`, and its support has diameter at most
`2π(k−1)/(2k−1)` (`exists_unique_rep_of_mem_frontier`, `dist_le_of_mem_support_rep`). Hence `ι(x)`
is that law and `sm_{2k}(ι(x)) = x` (`smExt_iota_of_mem_frontier`).

**Lemma 20** (`continuousOn_iota`, `lemma_20`). As in the paper, `ι` is the inverse of a continuous
bijection from a compact space onto the Hausdorff space `∂B_{2k}`: the set `ι(∂B_{2k})` of laws
`μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) ∈ ∂B_{2k}` (`boundaryLaws`) is closed, and each of
its laws has at most `2k + 1` atoms, since the atoms are vertices of an affinely independent set of
`ℝ^{2k}`; so it is compact. The paper obtains the compactness from the compactness of the space of
all probability measures on `S¹`.

With both properties of `ι`, the arguments of Corollary 21 and Theorem 23 give `corollary_21` and
`theorem_23`. For `k = 0` the boundary of `B_0` is empty and the range
`2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)` is empty.

The proofs are in the library module `TopComb.MetricThickening.Circle.CaseGeneral` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier]
alias eq_of_smExt_eq_of_mem_frontier := TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier]
alias exists_smExt_eq_of_mem_frontier := TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.smExt_iota_of_mem_frontier]
alias smExt_iota_of_mem_frontier := TopComb.CircleThickening.smExt_iota_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.iota_smExt_of_mem_frontier]
alias iota_smExt_of_mem_frontier := TopComb.CircleThickening.iota_smExt_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.card_support_le_of_mem_frontier]
alias card_support_le_of_mem_frontier := TopComb.CircleThickening.card_support_le_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.boundaryLaws, reducible]
alias boundaryLaws := TopComb.CircleThickening.boundaryLaws

@[inherit_doc TopComb.CircleThickening.isCompact_boundaryLaws]
alias isCompact_boundaryLaws := TopComb.CircleThickening.isCompact_boundaryLaws

@[inherit_doc TopComb.CircleThickening.continuousOn_iota]
alias continuousOn_iota := TopComb.CircleThickening.continuousOn_iota

@[inherit_doc TopComb.CircleThickening.continuous_iotaAt]
alias lemma_20 := TopComb.CircleThickening.continuous_iotaAt

@[inherit_doc TopComb.CircleThickening.nontrivial_groups_circle]
alias corollary_21 := TopComb.CircleThickening.nontrivial_groups_circle

@[inherit_doc TopComb.CircleThickening.diameterCondition_imp_sphereHomotopyType]
alias theorem_23 := TopComb.CircleThickening.diameterCondition_imp_sphereHomotopyType

end ThickeningsOrbitopes
