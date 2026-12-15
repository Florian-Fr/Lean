module

public import TopComb.MetricThickening.Circle.CaseTwo
public import ThickeningsOrbitopes.HomotopyType
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The case `k = 2`: Lemma 20, Corollary 21 and Theorem 23

For `k = 2` the scale `2π(k−1)/(2k−1)` is `2π/3` (`faceScale_two`). By Theorem 11 and
Corollary 12, every boundary point `x` of `B_4` is `sm_4(μ)` for exactly one finitely supported
law `μ` on `S¹`, and its support has diameter at most `2π/3`
(`exists_unique_rep_of_mem_frontier_two`, `dist_le_of_mem_support_rep_two`). Hence `ι(x)` is
that law and `sm_4(ι(x)) = x` (`smExt_iota_two`).

**Lemma 20 for `k = 2`** (`continuousOn_iota_two`, `lemma_20_two`). As in the paper, `ι` is the
inverse of a continuous bijection from a compact space onto the Hausdorff space `∂B_4`: the set
`ι(∂B_4)` of laws `μ ∈ VR^m(S¹; 2π/3)` with `sm_4(μ) ∈ ∂B_4` (`boundaryLawsTwo`) is closed, and
each of its laws has at most five atoms, since the atoms are vertices of an affinely independent
set of `ℝ⁴`; so it is compact (`MetricThickening.isCompact_of_isClosed_of_card_support_le`). The
paper obtains the compactness from the compactness of the space of all probability measures on
`S¹`.

With both properties of `ι`, the arguments of Corollary 21 and Theorem 23 give
`corollary_21_two` and `theorem_23_two`.

The proofs are in the library module `TopComb.MetricThickening.Circle.CaseTwo` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.faceScale_two]
alias faceScale_two := TopComb.CircleThickening.faceScale_two

@[inherit_doc TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier_two]
alias eq_of_smExt_eq_of_mem_frontier_two :=
  TopComb.CircleThickening.eq_of_smExt_eq_of_mem_frontier_two

@[inherit_doc TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier_two]
alias exists_smExt_eq_of_mem_frontier_two :=
  TopComb.CircleThickening.exists_smExt_eq_of_mem_frontier_two

@[inherit_doc TopComb.CircleThickening.smExt_iota_two]
alias smExt_iota_two := TopComb.CircleThickening.smExt_iota_two

@[inherit_doc TopComb.CircleThickening.iota_smExt_two]
alias iota_smExt_two := TopComb.CircleThickening.iota_smExt_two

@[inherit_doc TopComb.CircleThickening.card_support_le_of_mem_frontier_two]
alias card_support_le_of_mem_frontier_two :=
  TopComb.CircleThickening.card_support_le_of_mem_frontier_two

@[inherit_doc TopComb.CircleThickening.boundaryLawsTwo, reducible]
alias boundaryLawsTwo := TopComb.CircleThickening.boundaryLawsTwo

@[inherit_doc TopComb.CircleThickening.isCompact_boundaryLawsTwo]
alias isCompact_boundaryLawsTwo := TopComb.CircleThickening.isCompact_boundaryLawsTwo

@[inherit_doc TopComb.CircleThickening.boundaryLawsTwoHomeomorph, reducible]
alias boundaryLawsTwoHomeomorph := TopComb.CircleThickening.boundaryLawsTwoHomeomorph

@[inherit_doc TopComb.CircleThickening.iota_eq_boundaryLawsTwoHomeomorph_symm]
alias iota_eq_boundaryLawsTwoHomeomorph_symm :=
  TopComb.CircleThickening.iota_eq_boundaryLawsTwoHomeomorph_symm

@[inherit_doc TopComb.CircleThickening.continuousOn_iota_two]
alias continuousOn_iota_two := TopComb.CircleThickening.continuousOn_iota_two

@[inherit_doc TopComb.CircleThickening.continuous_iotaAt_two]
alias lemma_20_two := TopComb.CircleThickening.continuous_iotaAt_two

@[inherit_doc TopComb.CircleThickening.nontrivial_groups_circle_below_four_pi_div_five]
alias corollary_21_two := TopComb.CircleThickening.nontrivial_groups_circle_below_four_pi_div_five

@[inherit_doc TopComb.CircleThickening.threeSphereHomotopyType_of_diameterCondition]
alias theorem_23_two := TopComb.CircleThickening.threeSphereHomotopyType_of_diameterCondition

end ThickeningsOrbitopes
