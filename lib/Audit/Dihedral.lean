import TopComb.Obstruction.DegreeCalculus
import TopComb.Index.Dihedral.Basic
import TopComb.Index.Dihedral.Join
import TopComb.Index.Dihedral.Chart
import TopComb.Index.Dihedral.Collar
import TopComb.Index.Dihedral.Cell0
import TopComb.Index.Dihedral.Action
import TopComb.Index.Dihedral.Avoid
import TopComb.Index.Dihedral.Homotopy
import TopComb.Index.Dihedral.Count0
import TopComb.Index.Dihedral.Strata
import TopComb.Index.Dihedral.Theta0
import TopComb.Index.Dihedral.ExistsZero
import TopComb.Index.Dihedral.Slice
import TopComb.Index.Dihedral.Chart1
import TopComb.Index.Dihedral.Cell1
import TopComb.Index.Dihedral.Signs
import TopComb.Index.Dihedral.Transfer
import TopComb.Index.Dihedral.Theta1
import TopComb.Index.Dihedral.JoinCount
import TopComb.Index.Dihedral.OddOrbits
import TopComb.Tverberg.MultiRadonDihedral

/-! Axiom audit of the `D₄` engine (`TopComb/Index/Dihedral/`), the Brouwer degree calculus
(`TopComb/Obstruction/DegreeCalculus.lean`), and the test-map lemmas of the Radon form
(`TopComb/Tverberg/MultiRadon.lean`, `TopComb/Tverberg/MultiRadonDihedral.lean`). The main Radon
results and the test-map lemmas `radonPairs_of_zero`, `familyMap_update_neg`,
`familyMap_comp_perm` and `walsh11_familyMap_nonneg` are guarded in `Audit/Tverberg.lean`. -/

#check @TopComb.HomologicalOrientation.localDegree_eq_add
/-- info: 'TopComb.HomologicalOrientation.localDegree_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HomologicalOrientation.localDegree_eq_add

#check @TopComb.HomologicalOrientation.localDegree_comp_of_fiber
/-- info: 'TopComb.HomologicalOrientation.localDegree_comp_of_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HomologicalOrientation.localDegree_comp_of_fiber

#check @TopComb.brouwerDegree_eq_add
/-- info: 'TopComb.brouwerDegree_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_eq_add

#check @TopComb.brouwerDegree_comp_homeomorph
/-- info: 'TopComb.brouwerDegree_comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_comp_homeomorph

#check @TopComb.brouwerDegree_eq_of_zeros_subset
/-- info: 'TopComb.brouwerDegree_eq_of_zeros_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_eq_of_zeros_subset

#check @TopComb.brouwerDegree_continuousLinearEquiv
/-- info: 'TopComb.brouwerDegree_continuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_continuousLinearEquiv

#check @TopComb.sign_det_continuousLinearEquiv_eq
/-- info: 'TopComb.sign_det_continuousLinearEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sign_det_continuousLinearEquiv_eq

#check @TopComb.brouwerDegree_linear_comp
/-- info: 'TopComb.brouwerDegree_linear_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_linear_comp

#check @TopComb.brouwerDegree_image_of_equivariant
/-- info: 'TopComb.brouwerDegree_image_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_image_of_equivariant

#check @TopComb.brouwerDegree_image_of_equivariant_eq
/-- info: 'TopComb.brouwerDegree_image_of_equivariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_image_of_equivariant_eq

#check @TopComb.Dihedral.negAt_apply
/-- info: 'TopComb.Dihedral.negAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.negAt_apply

#check @TopComb.Dihedral.swapPt_apply
/-- info: 'TopComb.Dihedral.swapPt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.swapPt_apply

#check @TopComb.Dihedral.coordMap_eq_zero_iff
/-- info: 'TopComb.Dihedral.coordMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.coordMap_eq_zero_iff

#check @TopComb.Dihedral.normalize_coe
/-- info: 'TopComb.Dihedral.normalize_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.normalize_coe

#check @TopComb.Dihedral.continuousAt_normalize
/-- info: 'TopComb.Dihedral.continuousAt_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuousAt_normalize

#check @TopComb.Dihedral.normalize_smul
/-- info: 'TopComb.Dihedral.normalize_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.normalize_smul

#check @TopComb.Dihedral.normalize_neg
/-- info: 'TopComb.Dihedral.normalize_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.normalize_neg

#check @TopComb.Dihedral.continuous_ptOf_at
/-- info: 'TopComb.Dihedral.continuous_ptOf_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_ptOf_at

#check @TopComb.Dihedral.continuous_smul_of_bounded
/-- info: 'TopComb.Dihedral.continuous_smul_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_smul_of_bounded

#check @TopComb.Dihedral.continuous_joinMap
/-- info: 'TopComb.Dihedral.continuous_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_joinMap

#check @TopComb.Dihedral.sqn_nonneg
/-- info: 'TopComb.Dihedral.sqn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_nonneg

#check @TopComb.Dihedral.continuous_sqn
/-- info: 'TopComb.Dihedral.continuous_sqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_sqn

#check @TopComb.Dihedral.continuous_rad
/-- info: 'TopComb.Dihedral.continuous_rad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_rad

#check @TopComb.Dihedral.col_zero
/-- info: 'TopComb.Dihedral.col_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.col_zero

#check @TopComb.Dihedral.col_succ
/-- info: 'TopComb.Dihedral.col_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.col_succ

#check @TopComb.Dihedral.norm_col_sq
/-- info: 'TopComb.Dihedral.norm_col_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_col_sq

#check @TopComb.Dihedral.continuous_col
/-- info: 'TopComb.Dihedral.continuous_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_col

#check @TopComb.Dihedral.continuous_chart₀
/-- info: 'TopComb.Dihedral.continuous_chart₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_chart₀

#check @TopComb.Dihedral.rad_sq
/-- info: 'TopComb.Dihedral.rad_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_sq

#check @TopComb.Dihedral.norm_chart₀_sq
/-- info: 'TopComb.Dihedral.norm_chart₀_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_chart₀_sq

#check @TopComb.Dihedral.chart₀_apply_zero_zero
/-- info: 'TopComb.Dihedral.chart₀_apply_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_apply_zero_zero

#check @TopComb.Dihedral.chart₀_apply_one_zero
/-- info: 'TopComb.Dihedral.chart₀_apply_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_apply_one_zero

#check @TopComb.Dihedral.rad_pos
/-- info: 'TopComb.Dihedral.rad_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_pos

#check @TopComb.Dihedral.chart₀_mem_cell
/-- info: 'TopComb.Dihedral.chart₀_mem_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_mem_cell

#check @TopComb.Dihedral.continuous_timeOf
/-- info: 'TopComb.Dihedral.continuous_timeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_timeOf

#check @TopComb.Dihedral.continuous_clampA
/-- info: 'TopComb.Dihedral.continuous_clampA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_clampA

#check @TopComb.Dihedral.clampA_mem
/-- info: 'TopComb.Dihedral.clampA_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.clampA_mem

#check @TopComb.Dihedral.timeOf_nonneg
/-- info: 'TopComb.Dihedral.timeOf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_nonneg

#check @TopComb.Dihedral.timeOf_of_mem
/-- info: 'TopComb.Dihedral.timeOf_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_of_mem

#check @TopComb.Dihedral.clampA_of_mem
/-- info: 'TopComb.Dihedral.clampA_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.clampA_of_mem

#check @TopComb.Dihedral.timeOf_of_le
/-- info: 'TopComb.Dihedral.timeOf_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_of_le

#check @TopComb.Dihedral.timeOf_of_ge
/-- info: 'TopComb.Dihedral.timeOf_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_of_ge

#check @TopComb.Dihedral.clampA_of_le
/-- info: 'TopComb.Dihedral.clampA_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.clampA_of_le

#check @TopComb.Dihedral.clampA_of_ge
/-- info: 'TopComb.Dihedral.clampA_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.clampA_of_ge

#check @TopComb.Dihedral.timeOf_le_one
/-- info: 'TopComb.Dihedral.timeOf_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_le_one

#check @TopComb.Dihedral.timeOf_lt_one
/-- info: 'TopComb.Dihedral.timeOf_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_lt_one

#check @TopComb.Dihedral.timeOf_eq_one
/-- info: 'TopComb.Dihedral.timeOf_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.timeOf_eq_one

#check @TopComb.Dihedral.CollarHyp.continuous_comp
/-- info: 'TopComb.Dihedral.CollarHyp.continuous_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHyp.continuous_comp

#check @TopComb.Dihedral.CollarHyp.continuous_collarMap
/-- info: 'TopComb.Dihedral.CollarHyp.continuous_collarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHyp.continuous_collarMap

#check @TopComb.Dihedral.closure_Ioo_prod
/-- info: 'TopComb.Dihedral.closure_Ioo_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.closure_Ioo_prod

#check @TopComb.Dihedral.frontier_Ioo_prod
/-- info: 'TopComb.Dihedral.frontier_Ioo_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.frontier_Ioo_prod

#check @TopComb.Dihedral.isBounded_Ioo_prod
/-- info: 'TopComb.Dihedral.isBounded_Ioo_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isBounded_Ioo_prod

#check @TopComb.Dihedral.isCompact_zeros_of_closure
/-- info: 'TopComb.Dihedral.isCompact_zeros_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isCompact_zeros_of_closure

#check @TopComb.Dihedral.brouwerDegree_collarMap_eq_zero
/-- info: 'TopComb.Dihedral.brouwerDegree_collarMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.brouwerDegree_collarMap_eq_zero

#check @TopComb.Dihedral.collarMap_ne_zero
/-- info: 'TopComb.Dihedral.collarMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.collarMap_ne_zero

#check @TopComb.Dihedral.collar_identity
/-- info: 'TopComb.Dihedral.collar_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.collar_identity

#check @TopComb.Dihedral.slabHi_ne_zero_of_frontier
/-- info: 'TopComb.Dihedral.slabHi_ne_zero_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.slabHi_ne_zero_of_frontier

#check @TopComb.Dihedral.slabLo_ne_zero_of_frontier
/-- info: 'TopComb.Dihedral.slabLo_ne_zero_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.slabLo_ne_zero_of_frontier

#check @TopComb.Dihedral.CollarHyp.continuous_slabHi
/-- info: 'TopComb.Dihedral.CollarHyp.continuous_slabHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHyp.continuous_slabHi

#check @TopComb.Dihedral.CollarHyp.continuous_slabLo
/-- info: 'TopComb.Dihedral.CollarHyp.continuous_slabLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHyp.continuous_slabLo

#check @TopComb.Dihedral.brouwerDegree_slab_split
/-- info: 'TopComb.Dihedral.brouwerDegree_slab_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.brouwerDegree_slab_split

#check @TopComb.Dihedral.even_of_slab_pair
/-- info: 'TopComb.Dihedral.even_of_slab_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.even_of_slab_pair

#check @TopComb.Dihedral.isOpen_ballW
/-- info: 'TopComb.Dihedral.isOpen_ballW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_ballW

#check @TopComb.Dihedral.sq_le_sqn
/-- info: 'TopComb.Dihedral.sq_le_sqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sq_le_sqn

#check @TopComb.Dihedral.isBounded_ballW
/-- info: 'TopComb.Dihedral.isBounded_ballW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isBounded_ballW

#check @TopComb.Dihedral.closure_ballW_subset
/-- info: 'TopComb.Dihedral.closure_ballW_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.closure_ballW_subset

#check @TopComb.Dihedral.frontier_ballW_subset
/-- info: 'TopComb.Dihedral.frontier_ballW_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.frontier_ballW_subset

#check @TopComb.Dihedral.cellDom₀_eq
/-- info: 'TopComb.Dihedral.cellDom₀_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.cellDom₀_eq

#check @TopComb.Dihedral.negW_apply
/-- info: 'TopComb.Dihedral.negW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.negW_apply

#check @TopComb.Dihedral.swapW_apply
/-- info: 'TopComb.Dihedral.swapW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.swapW_apply

#check @TopComb.Dihedral.sqn_update_neg
/-- info: 'TopComb.Dihedral.sqn_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_update_neg

#check @TopComb.Dihedral.sqn_comp_swap
/-- info: 'TopComb.Dihedral.sqn_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_comp_swap

#check @TopComb.Dihedral.sqn_negW
/-- info: 'TopComb.Dihedral.sqn_negW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_negW

#check @TopComb.Dihedral.sqn_swapW
/-- info: 'TopComb.Dihedral.sqn_swapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_swapW

#check @TopComb.Dihedral.col_neg
/-- info: 'TopComb.Dihedral.col_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.col_neg

#check @TopComb.Dihedral.chart₀_negW
/-- info: 'TopComb.Dihedral.chart₀_negW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_negW

#check @TopComb.Dihedral.chart₀_swapW
/-- info: 'TopComb.Dihedral.chart₀_swapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_swapW

#check @TopComb.Dihedral.even_degree_cell₀
/-- info: 'TopComb.Dihedral.even_degree_cell₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.even_degree_cell₀

#check @TopComb.Dihedral.joinMap_eq_zero_iff
/-- info: 'TopComb.Dihedral.joinMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_eq_zero_iff

#check @TopComb.odd_sum_iff_of_eq_one_or_eq_neg_one
/-- info: 'TopComb.odd_sum_iff_of_eq_one_or_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.odd_sum_iff_of_eq_one_or_eq_neg_one

#check @TopComb.odd_brouwerDegree_iff
/-- info: 'TopComb.odd_brouwerDegree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.odd_brouwerDegree_iff

#check @TopComb.Dihedral.crdNeg_apply
/-- info: 'TopComb.Dihedral.crdNeg_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.crdNeg_apply

#check @TopComb.Dihedral.crdSwap_apply
/-- info: 'TopComb.Dihedral.crdSwap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.crdSwap_apply

#check @TopComb.Dihedral.tgtNeg_apply
/-- info: 'TopComb.Dihedral.tgtNeg_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.tgtNeg_apply

#check @TopComb.Dihedral.tgtSwap_apply
/-- info: 'TopComb.Dihedral.tgtSwap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.tgtSwap_apply

#check @TopComb.Dihedral.walsh_comp_swap
/-- info: 'TopComb.Dihedral.walsh_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.walsh_comp_swap

#check @TopComb.Dihedral.walshSet_map_swap
/-- info: 'TopComb.Dihedral.walshSet_map_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.walshSet_map_swap

#check @TopComb.Dihedral.coordMap_update_neg
/-- info: 'TopComb.Dihedral.coordMap_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.coordMap_update_neg

#check @TopComb.Dihedral.coordMap_comp_swap
/-- info: 'TopComb.Dihedral.coordMap_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.coordMap_comp_swap

#check @TopComb.Dihedral.ptOf_update
/-- info: 'TopComb.Dihedral.ptOf_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ptOf_update

#check @TopComb.Dihedral.norm_update_neg
/-- info: 'TopComb.Dihedral.norm_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_update_neg

#check @TopComb.Dihedral.joinMap_update_neg
/-- info: 'TopComb.Dihedral.joinMap_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_update_neg

#check @TopComb.Dihedral.joinMap_comp_swap
/-- info: 'TopComb.Dihedral.joinMap_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_comp_swap

#check @TopComb.Dihedral.D4Act.Aτ_A₁
/-- info: 'TopComb.Dihedral.D4Act.Aτ_A₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.Aτ_A₁

#check @TopComb.Dihedral.D4Act.Tτ_T₁
/-- info: 'TopComb.Dihedral.D4Act.Tτ_T₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.Tτ_T₁

#check @TopComb.Dihedral.D4Act.sym₁_A₀
/-- info: 'TopComb.Dihedral.D4Act.sym₁_A₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym₁_A₀

#check @TopComb.Dihedral.D4Act.sym₁_A₁
/-- info: 'TopComb.Dihedral.D4Act.sym₁_A₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym₁_A₁

#check @TopComb.Dihedral.D4Act.sym_equivariant
/-- info: 'TopComb.Dihedral.D4Act.sym_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym_equivariant

#check @TopComb.Dihedral.D4Act.sym_of_equivariant
/-- info: 'TopComb.Dihedral.D4Act.sym_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym_of_equivariant

#check @TopComb.Dihedral.D4Act.sym_sub
/-- info: 'TopComb.Dihedral.D4Act.sym_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym_sub

#check @TopComb.Dihedral.D4Act.one_le_K
/-- info: 'TopComb.Dihedral.D4Act.one_le_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.one_le_K

#check @TopComb.Dihedral.D4Act.norm_sym₁_le
/-- info: 'TopComb.Dihedral.D4Act.norm_sym₁_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.norm_sym₁_le

#check @TopComb.Dihedral.D4Act.norm_sym_le
/-- info: 'TopComb.Dihedral.D4Act.norm_sym_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.norm_sym_le

#check @TopComb.Dihedral.D4Act.differentiable_sym
/-- info: 'TopComb.Dihedral.D4Act.differentiable_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.differentiable_sym

#check @TopComb.Dihedral.D4Act.exists_ball_of_ne
/-- info: 'TopComb.Dihedral.D4Act.exists_ball_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.exists_ball_of_ne

#check @TopComb.Dihedral.D4Act.notMem_ball_of_le
/-- info: 'TopComb.Dihedral.D4Act.notMem_ball_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.notMem_ball_of_le

#check @TopComb.Dihedral.D4Act.Free.exists_freeBall
/-- info: 'TopComb.Dihedral.D4Act.Free.exists_freeBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.Free.exists_freeBall

#check @TopComb.Dihedral.D4Act.sym_eq_self
/-- info: 'TopComb.Dihedral.D4Act.sym_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.sym_eq_self

#check @TopComb.Dihedral.D4Act.exists_differentiable_equivariant_near
/--
info: 'TopComb.Dihedral.D4Act.exists_differentiable_equivariant_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.exists_differentiable_equivariant_near

#check @TopComb.SymAvoid.avoid_step
/-- info: 'TopComb.SymAvoid.avoid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymAvoid.avoid_step

#check @TopComb.SymAvoid.avoid_finset
/-- info: 'TopComb.SymAvoid.avoid_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymAvoid.avoid_finset

#check @TopComb.SymAvoid.exists_avoid
/-- info: 'TopComb.SymAvoid.exists_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.SymAvoid.exists_avoid

#check @TopComb.Dihedral.D4Act.equivariant_add
/-- info: 'TopComb.Dihedral.D4Act.equivariant_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.equivariant_add

#check @TopComb.Dihedral.D4Act.avoid_step
/-- info: 'TopComb.Dihedral.D4Act.avoid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.avoid_step

#check @TopComb.Dihedral.D4Act.avoid_finset
/-- info: 'TopComb.Dihedral.D4Act.avoid_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.avoid_finset

#check @TopComb.Dihedral.D4Act.exists_avoid
/-- info: 'TopComb.Dihedral.D4Act.exists_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.D4Act.exists_avoid

#check @TopComb.Dihedral.ambNeg_apply
/-- info: 'TopComb.Dihedral.ambNeg_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ambNeg_apply

#check @TopComb.Dihedral.ambSwap_apply
/-- info: 'TopComb.Dihedral.ambSwap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ambSwap_apply

#check @TopComb.Dihedral.joinMap_equivariant
/-- info: 'TopComb.Dihedral.joinMap_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_equivariant

#check @TopComb.Dihedral.free_of_ne
/-- info: 'TopComb.Dihedral.free_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.free_of_ne

#check @TopComb.Dihedral.walshSign_add_one
/-- info: 'TopComb.Dihedral.walshSign_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.walshSign_add_one

#check @TopComb.Dihedral.sum_walshSign_add
/-- info: 'TopComb.Dihedral.sum_walshSign_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sum_walshSign_add

#check @TopComb.Dihedral.walsh11_stdF
/-- info: 'TopComb.Dihedral.walsh11_stdF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.walsh11_stdF

#check @TopComb.Dihedral.isD4Map_stdF
/-- info: 'TopComb.Dihedral.isD4Map_stdF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isD4Map_stdF

#check @TopComb.Dihedral.isShielded_stdF
/-- info: 'TopComb.Dihedral.isShielded_stdF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isShielded_stdF

#check @TopComb.Dihedral.continuous_wt₀
/-- info: 'TopComb.Dihedral.continuous_wt₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_wt₀

#check @TopComb.Dihedral.continuous_wt₁
/-- info: 'TopComb.Dihedral.continuous_wt₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_wt₁

#check @TopComb.Dihedral.continuous_wt₂
/-- info: 'TopComb.Dihedral.continuous_wt₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_wt₂

#check @TopComb.Dihedral.isD4Map_path
/-- info: 'TopComb.Dihedral.isD4Map_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isD4Map_path

#check @TopComb.Dihedral.pathF_zero
/-- info: 'TopComb.Dihedral.pathF_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.pathF_zero

#check @TopComb.Dihedral.pathG_zero
/-- info: 'TopComb.Dihedral.pathG_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.pathG_zero

#check @TopComb.Dihedral.pathF_one
/-- info: 'TopComb.Dihedral.pathF_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.pathF_one

#check @TopComb.Dihedral.pathG_one
/-- info: 'TopComb.Dihedral.pathG_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.pathG_one

#check @TopComb.Dihedral.walsh_lincomb
/-- info: 'TopComb.Dihedral.walsh_lincomb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.walsh_lincomb

#check @TopComb.Dihedral.homotopy_eq
/-- info: 'TopComb.Dihedral.homotopy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.homotopy_eq

#check @TopComb.Dihedral.continuous_homotopy
/-- info: 'TopComb.Dihedral.continuous_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_homotopy

#check @TopComb.Dihedral.homotopy_equivariant
/-- info: 'TopComb.Dihedral.homotopy_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.homotopy_equivariant

#check @TopComb.Dihedral.homotopy_zero
/-- info: 'TopComb.Dihedral.homotopy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.homotopy_zero

#check @TopComb.Dihedral.homotopy_one
/-- info: 'TopComb.Dihedral.homotopy_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.homotopy_one

#check @TopComb.Dihedral.update_neg_mem_zeroSet
/-- info: 'TopComb.Dihedral.update_neg_mem_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.update_neg_mem_zeroSet

#check @TopComb.Dihedral.path_notMem_zeroSet_diag
/-- info: 'TopComb.Dihedral.path_notMem_zeroSet_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.path_notMem_zeroSet_diag

#check @TopComb.Dihedral.homotopy_ne_zero_of_not_free
/-- info: 'TopComb.Dihedral.homotopy_ne_zero_of_not_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.homotopy_ne_zero_of_not_free

#check @TopComb.Dihedral.chart₀_injOn
/-- info: 'TopComb.Dihedral.chart₀_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_injOn

#check @TopComb.Dihedral.norm_sq_eq_sum
/-- info: 'TopComb.Dihedral.norm_sq_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_sq_eq_sum

#check @TopComb.Dihedral.chart₀_ne_zero
/-- info: 'TopComb.Dihedral.chart₀_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_ne_zero

#check @TopComb.Dihedral.normalize_coe_apply
/-- info: 'TopComb.Dihedral.normalize_coe_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.normalize_coe_apply

#check @TopComb.Dihedral.eq_norm_smul_normalize
/-- info: 'TopComb.Dihedral.eq_norm_smul_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.eq_norm_smul_normalize

#check @TopComb.Dihedral.normalize_of_norm_eq_one
/-- info: 'TopComb.Dihedral.normalize_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.normalize_of_norm_eq_one

#check @TopComb.Dihedral.ptOf_chart₀_mem_of_joinMap_eq_zero
/-- info: 'TopComb.Dihedral.ptOf_chart₀_mem_of_joinMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ptOf_chart₀_mem_of_joinMap_eq_zero

#check @TopComb.Dihedral.exists_mem_cellDom₀_of_mem
/-- info: 'TopComb.Dihedral.exists_mem_cellDom₀_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_mem_cellDom₀_of_mem

#check @TopComb.Dihedral.eq_of_joinMap_eq
/-- info: 'TopComb.Dihedral.eq_of_joinMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.eq_of_joinMap_eq

#check @TopComb.Dihedral.continuousOn_ptOf_chart₀
/-- info: 'TopComb.Dihedral.continuousOn_ptOf_chart₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuousOn_ptOf_chart₀

#check @TopComb.Dihedral.isOpen_cellDom₀
/-- info: 'TopComb.Dihedral.isOpen_cellDom₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_cellDom₀

#check @TopComb.Dihedral.odd_degree_joinMap_cell₀
/-- info: 'TopComb.Dihedral.odd_degree_joinMap_cell₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.odd_degree_joinMap_cell₀

#check @TopComb.Dihedral.jn_smul
/-- info: 'TopComb.Dihedral.jn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.jn_smul

#check @TopComb.Dihedral.differentiable_jn
/-- info: 'TopComb.Dihedral.differentiable_jn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.differentiable_jn

#check @TopComb.Dihedral.continuous_jn
/-- info: 'TopComb.Dihedral.continuous_jn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_jn

#check @TopComb.Dihedral.finrank_amb
/-- info: 'TopComb.Dihedral.finrank_amb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_amb

#check @TopComb.Dihedral.dimH_image_Icc_prod_le
/-- info: 'TopComb.Dihedral.dimH_image_Icc_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.dimH_image_Icc_prod_le

#check @TopComb.Dihedral.finrank_ker_of_surjective
/-- info: 'TopComb.Dihedral.finrank_ker_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_ker_of_surjective

#check @TopComb.Dihedral.exists_margin
/-- info: 'TopComb.Dihedral.exists_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_margin

#check @TopComb.Dihedral.isCompact_join
/-- info: 'TopComb.Dihedral.isCompact_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isCompact_join

#check @TopComb.Dihedral.jn_chart₀
/-- info: 'TopComb.Dihedral.jn_chart₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.jn_chart₀

#check @TopComb.Dihedral.chart₀_succ
/-- info: 'TopComb.Dihedral.chart₀_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_succ

#check @TopComb.Dihedral.rad_nonneg
/-- info: 'TopComb.Dihedral.rad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_nonneg

#check @TopComb.Dihedral.rad_eq_zero
/-- info: 'TopComb.Dihedral.rad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_eq_zero

#check @TopComb.Dihedral.chart₀_pi_div_two
/-- info: 'TopComb.Dihedral.chart₀_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_pi_div_two

#check @TopComb.Dihedral.chart₀_pi_div_four
/-- info: 'TopComb.Dihedral.chart₀_pi_div_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_pi_div_four

#check @TopComb.Dihedral.coordL_apply
/-- info: 'TopComb.Dihedral.coordL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.coordL_apply

#check @TopComb.Dihedral.mem_ker_pairL
/-- info: 'TopComb.Dihedral.mem_ker_pairL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.mem_ker_pairL

#check @TopComb.Dihedral.surjective_pairL
/-- info: 'TopComb.Dihedral.surjective_pairL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.surjective_pairL

#check @TopComb.Dihedral.dimH_image_ker_lt
/-- info: 'TopComb.Dihedral.dimH_image_ker_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.dimH_image_ker_lt

#check @TopComb.Dihedral.finrank_tgt
/-- info: 'TopComb.Dihedral.finrank_tgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_tgt

#check @TopComb.Dihedral.finrank_dom
/-- info: 'TopComb.Dihedral.finrank_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_dom

#check @TopComb.Dihedral.exists_zero_of_isReference₀
/-- info: 'TopComb.Dihedral.exists_zero_of_isReference₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₀

#check @TopComb.Dihedral.exists_zero_two_pow
/-- info: 'TopComb.Dihedral.exists_zero_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_zero_two_pow

#check @TopComb.Dihedral.sqv_nonneg
/-- info: 'TopComb.Dihedral.sqv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqv_nonneg

#check @TopComb.Dihedral.norm_sliceVec_zero
/-- info: 'TopComb.Dihedral.norm_sliceVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_sliceVec_zero

#check @TopComb.Dihedral.norm_sliceVec_one
/-- info: 'TopComb.Dihedral.norm_sliceVec_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_sliceVec_one

#check @TopComb.Dihedral.slice₁_coe
/-- info: 'TopComb.Dihedral.slice₁_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.slice₁_coe

#check @TopComb.Dihedral.slice₁_coords
/-- info: 'TopComb.Dihedral.slice₁_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.slice₁_coords

#check @TopComb.Dihedral.isOpen_wallDom
/-- info: 'TopComb.Dihedral.isOpen_wallDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_wallDom

#check @TopComb.Dihedral.isBounded_wallDom
/-- info: 'TopComb.Dihedral.isBounded_wallDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isBounded_wallDom

#check @TopComb.Dihedral.isOpen_cellDom₁
/-- info: 'TopComb.Dihedral.isOpen_cellDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_cellDom₁

#check @TopComb.Dihedral.closure_wallDom_subset
/-- info: 'TopComb.Dihedral.closure_wallDom_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.closure_wallDom_subset

#check @TopComb.Dihedral.frontier_wallDom_subset
/-- info: 'TopComb.Dihedral.frontier_wallDom_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.frontier_wallDom_subset

#check @TopComb.Dihedral.continuous_chart₁
/-- info: 'TopComb.Dihedral.continuous_chart₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_chart₁

#check @TopComb.Dihedral.chart₁_zero_zero
/-- info: 'TopComb.Dihedral.chart₁_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_zero_zero

#check @TopComb.Dihedral.chart₁_zero_one
/-- info: 'TopComb.Dihedral.chart₁_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_zero_one

#check @TopComb.Dihedral.chart₁_one_zero
/-- info: 'TopComb.Dihedral.chart₁_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_one_zero

#check @TopComb.Dihedral.chart₁_one_one
/-- info: 'TopComb.Dihedral.chart₁_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_one_one

#check @TopComb.Dihedral.chart₁_succ_succ
/-- info: 'TopComb.Dihedral.chart₁_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_succ_succ

#check @TopComb.Dihedral.norm_chart₁_sq
/-- info: 'TopComb.Dihedral.norm_chart₁_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_chart₁_sq

#check @TopComb.Dihedral.jn_chart₁
/-- info: 'TopComb.Dihedral.jn_chart₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.jn_chart₁

#check @TopComb.Dihedral.negWAt_apply
/-- info: 'TopComb.Dihedral.negWAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.negWAt_apply

#check @TopComb.Dihedral.sqn_negWAt
/-- info: 'TopComb.Dihedral.sqn_negWAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_negWAt

#check @TopComb.Dihedral.rad_negWAt
/-- info: 'TopComb.Dihedral.rad_negWAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_negWAt

#check @TopComb.Dihedral.rad_swapW
/-- info: 'TopComb.Dihedral.rad_swapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_swapW

#check @TopComb.Dihedral.rad_update_neg
/-- info: 'TopComb.Dihedral.rad_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_update_neg

#check @TopComb.Dihedral.rad_comp_swap
/-- info: 'TopComb.Dihedral.rad_comp_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.rad_comp_swap

#check @TopComb.Dihedral.negXW_apply
/-- info: 'TopComb.Dihedral.negXW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.negXW_apply

#check @TopComb.Dihedral.negYW_apply
/-- info: 'TopComb.Dihedral.negYW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.negYW_apply

#check @TopComb.Dihedral.swapYW_apply
/-- info: 'TopComb.Dihedral.swapYW_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.swapYW_apply

#check @TopComb.Dihedral.fin_cons_neg
/-- info: 'TopComb.Dihedral.fin_cons_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.fin_cons_neg

#check @TopComb.Dihedral.chart₁_negXW
/-- info: 'TopComb.Dihedral.chart₁_negXW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_negXW

#check @TopComb.Dihedral.chart₁_negYW
/-- info: 'TopComb.Dihedral.chart₁_negYW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_negYW

#check @TopComb.Dihedral.chart₁_swapYW
/-- info: 'TopComb.Dihedral.chart₁_swapYW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_swapYW

#check @TopComb.Dihedral.det_negWAt
/-- info: 'TopComb.Dihedral.det_negWAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_negWAt

#check @TopComb.Dihedral.det_swapW
/-- info: 'TopComb.Dihedral.det_swapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_swapW

#check @TopComb.Dihedral.det_prodCongr
/-- info: 'TopComb.Dihedral.det_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_prodCongr

#check @TopComb.Dihedral.det_neg_real
/-- info: 'TopComb.Dihedral.det_neg_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_neg_real

#check @TopComb.Dihedral.det_refl_real
/-- info: 'TopComb.Dihedral.det_refl_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_refl_real

#check @TopComb.Dihedral.sign_neg_one_pow
/-- info: 'TopComb.Dihedral.sign_neg_one_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sign_neg_one_pow

#check @TopComb.Dihedral.det_slab_negXW
/-- info: 'TopComb.Dihedral.det_slab_negXW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_slab_negXW

#check @TopComb.Dihedral.det_slab_negYW
/-- info: 'TopComb.Dihedral.det_slab_negYW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_slab_negYW

#check @TopComb.Dihedral.det_slab_swapYW
/-- info: 'TopComb.Dihedral.det_slab_swapYW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_slab_swapYW

#check @TopComb.Dihedral.isOpen_piece
/-- info: 'TopComb.Dihedral.isOpen_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_piece

#check @TopComb.Dihedral.piece_subset_wallDom
/-- info: 'TopComb.Dihedral.piece_subset_wallDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.piece_subset_wallDom

#check @TopComb.Dihedral.image_negYW_piece
/-- info: 'TopComb.Dihedral.image_negYW_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.image_negYW_piece

#check @TopComb.Dihedral.image_swapYW_piece
/-- info: 'TopComb.Dihedral.image_swapYW_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.image_swapYW_piece

#check @TopComb.Dihedral.image_negXW_wallDom
/-- info: 'TopComb.Dihedral.image_negXW_wallDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.image_negXW_wallDom

#check @TopComb.Dihedral.slab_split_piece
/-- info: 'TopComb.Dihedral.slab_split_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.slab_split_piece

#check @TopComb.Dihedral.four_dvd_degree_cell₁
/-- info: 'TopComb.Dihedral.four_dvd_degree_cell₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.four_dvd_degree_cell₁

#check @TopComb.det_comp_clm
/-- info: 'TopComb.det_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.det_comp_clm

#check @TopComb.sign_det_trans_symm
/-- info: 'TopComb.sign_det_trans_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sign_det_trans_symm

#check @TopComb.brouwerDegree_image_of_equivariant_affine
/-- info: 'TopComb.brouwerDegree_image_of_equivariant_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.brouwerDegree_image_of_equivariant_affine

#check @TopComb.Dihedral.det_smul_id_real
/-- info: 'TopComb.Dihedral.det_smul_id_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_smul_id_real

#check @TopComb.Dihedral.det_smul_id_fun
/-- info: 'TopComb.Dihedral.det_smul_id_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_smul_id_fun

#check @TopComb.Dihedral.det_crdNeg
/-- info: 'TopComb.Dihedral.det_crdNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_crdNeg

#check @TopComb.Dihedral.det_tgtNeg
/-- info: 'TopComb.Dihedral.det_tgtNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_tgtNeg

#check @TopComb.Dihedral.det_swap3
/-- info: 'TopComb.Dihedral.det_swap3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_swap3

#check @TopComb.Dihedral.det_crdSwap
/-- info: 'TopComb.Dihedral.det_crdSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_crdSwap

#check @TopComb.Dihedral.det_tgtSwap
/-- info: 'TopComb.Dihedral.det_tgtSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_tgtSwap

#check @TopComb.Dihedral.det_conj_clm
/-- info: 'TopComb.Dihedral.det_conj_clm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.det_conj_clm

#check @TopComb.Dihedral.sqn_eq_sqv
/-- info: 'TopComb.Dihedral.sqn_eq_sqv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_eq_sqv

#check @TopComb.Dihedral.sqv_cons
/-- info: 'TopComb.Dihedral.sqv_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqv_cons

#check @TopComb.Dihedral.norm_chart₁_zero_sq
/-- info: 'TopComb.Dihedral.norm_chart₁_zero_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_chart₁_zero_sq

#check @TopComb.Dihedral.norm_chart₁_one_sq
/-- info: 'TopComb.Dihedral.norm_chart₁_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_chart₁_one_sq

#check @TopComb.Dihedral.cx_sq_add
/-- info: 'TopComb.Dihedral.cx_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.cx_sq_add

#check @TopComb.Dihedral.nX_add_nY
/-- info: 'TopComb.Dihedral.nX_add_nY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.nX_add_nY

#check @TopComb.Dihedral.cell_pos
/-- info: 'TopComb.Dihedral.cell_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.cell_pos

#check @TopComb.Dihedral.nX_pos
/-- info: 'TopComb.Dihedral.nX_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.nX_pos

#check @TopComb.Dihedral.nY_pos
/-- info: 'TopComb.Dihedral.nY_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.nY_pos

#check @TopComb.Dihedral.col_smul
/-- info: 'TopComb.Dihedral.col_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.col_smul

#check @TopComb.Dihedral.fin_cons_smul
/-- info: 'TopComb.Dihedral.fin_cons_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.fin_cons_smul

#check @TopComb.Dihedral.chart₁_zero_eq
/-- info: 'TopComb.Dihedral.chart₁_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_zero_eq

#check @TopComb.Dihedral.chart₁_one_eq
/-- info: 'TopComb.Dihedral.chart₁_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₁_one_eq

#check @TopComb.Dihedral.sqv_div
/-- info: 'TopComb.Dihedral.sqv_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqv_div

#check @TopComb.Dihedral.sliceVec_cellToSlice
/-- info: 'TopComb.Dihedral.sliceVec_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sliceVec_cellToSlice

#check @TopComb.Dihedral.cellToSlice_mem
/-- info: 'TopComb.Dihedral.cellToSlice_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.cellToSlice_mem

#check @TopComb.Dihedral.ptOf_chart₁
/-- info: 'TopComb.Dihedral.ptOf_chart₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ptOf_chart₁

#check @TopComb.Dihedral.joinMap_chart₁
/-- info: 'TopComb.Dihedral.joinMap_chart₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_chart₁

#check @TopComb.Dihedral.sqrt_one_add_div_sq
/-- info: 'TopComb.Dihedral.sqrt_one_add_div_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqrt_one_add_div_sq

#check @TopComb.Dihedral.polar_arctan
/-- info: 'TopComb.Dihedral.polar_arctan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.polar_arctan

#check @TopComb.Dihedral.half_add_cellToSlice
/-- info: 'TopComb.Dihedral.half_add_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.half_add_cellToSlice

#check @TopComb.Dihedral.half_sub_cellToSlice
/-- info: 'TopComb.Dihedral.half_sub_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.half_sub_cellToSlice

#check @TopComb.Dihedral.lX_cellToSlice
/-- info: 'TopComb.Dihedral.lX_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.lX_cellToSlice

#check @TopComb.Dihedral.lY_cellToSlice
/-- info: 'TopComb.Dihedral.lY_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.lY_cellToSlice

#check @TopComb.Dihedral.lZ_cellToSlice
/-- info: 'TopComb.Dihedral.lZ_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.lZ_cellToSlice

#check @TopComb.Dihedral.sliceToCell_cellToSlice
/-- info: 'TopComb.Dihedral.sliceToCell_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sliceToCell_cellToSlice

#check @TopComb.Dihedral.sqv_succ
/-- info: 'TopComb.Dihedral.sqv_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqv_succ

#check @TopComb.Dihedral.sliceToCell_mem
/-- info: 'TopComb.Dihedral.sliceToCell_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sliceToCell_mem

#check @TopComb.Dihedral.cellToSlice_sliceToCell
/-- info: 'TopComb.Dihedral.cellToSlice_sliceToCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.cellToSlice_sliceToCell

#check @TopComb.Dihedral.contDiff_sqn
/-- info: 'TopComb.Dihedral.contDiff_sqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.contDiff_sqn

#check @TopComb.Dihedral.contDiff_sqv
/-- info: 'TopComb.Dihedral.contDiff_sqv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.contDiff_sqv

#check @TopComb.Dihedral.contDiffAt_cellToSlice
/-- info: 'TopComb.Dihedral.contDiffAt_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.contDiffAt_cellToSlice

#check @TopComb.Dihedral.differentiableAt_sliceToCell
/-- info: 'TopComb.Dihedral.differentiableAt_sliceToCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.differentiableAt_sliceToCell

#check @TopComb.Dihedral.finrank_cellSp
/-- info: 'TopComb.Dihedral.finrank_cellSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_cellSp

#check @TopComb.Dihedral.finrank_slSp
/-- info: 'TopComb.Dihedral.finrank_slSp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_slSp

#check @TopComb.Dihedral.hasFDerivAt_cellToSlice
/-- info: 'TopComb.Dihedral.hasFDerivAt_cellToSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.hasFDerivAt_cellToSlice

#check @TopComb.Dihedral.jacCell_ne_zero
/-- info: 'TopComb.Dihedral.jacCell_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.jacCell_ne_zero

#check @TopComb.Dihedral.continuousOn_jacCell
/-- info: 'TopComb.Dihedral.continuousOn_jacCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuousOn_jacCell

#check @TopComb.Dihedral.sqn_smul
/-- info: 'TopComb.Dihedral.sqn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sqn_smul

#check @TopComb.Dihedral.base_mem_ballW
/-- info: 'TopComb.Dihedral.base_mem_ballW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.base_mem_ballW

#check @TopComb.Dihedral.isPreconnected_cellDom₁
/-- info: 'TopComb.Dihedral.isPreconnected_cellDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isPreconnected_cellDom₁

#check @TopComb.Dihedral.sign_eq_of_isPreconnected
/-- info: 'TopComb.Dihedral.sign_eq_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sign_eq_of_isPreconnected

#check @TopComb.Dihedral.base_mem_cellDom₁
/-- info: 'TopComb.Dihedral.base_mem_cellDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.base_mem_cellDom₁

#check @TopComb.Dihedral.sign_jacCell
/-- info: 'TopComb.Dihedral.sign_jacCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sign_jacCell

#check @TopComb.Dihedral.sq_le_sqv
/-- info: 'TopComb.Dihedral.sq_le_sqv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sq_le_sqv

#check @TopComb.Dihedral.isOpen_sliceDom₁
/-- info: 'TopComb.Dihedral.isOpen_sliceDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isOpen_sliceDom₁

#check @TopComb.Dihedral.norm_le_one_of_sqv
/-- info: 'TopComb.Dihedral.norm_le_one_of_sqv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.norm_le_one_of_sqv

#check @TopComb.Dihedral.isBounded_sliceDom₁
/-- info: 'TopComb.Dihedral.isBounded_sliceDom₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.isBounded_sliceDom₁

#check @TopComb.Dihedral.closure_sliceDom₁_subset
/-- info: 'TopComb.Dihedral.closure_sliceDom₁_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.closure_sliceDom₁_subset

#check @TopComb.Dihedral.frontier_sliceDom₁_subset
/-- info: 'TopComb.Dihedral.frontier_sliceDom₁_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.frontier_sliceDom₁_subset

#check @TopComb.Dihedral.continuous_sliceVec
/-- info: 'TopComb.Dihedral.continuous_sliceVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_sliceVec

#check @TopComb.Dihedral.continuous_coordMap
/-- info: 'TopComb.Dihedral.continuous_coordMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuous_coordMap

#check @TopComb.Dihedral.continuousOn_slice₁
/-- info: 'TopComb.Dihedral.continuousOn_slice₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.continuousOn_slice₁

#check @TopComb.Dihedral.ptOf_coord
/-- info: 'TopComb.Dihedral.ptOf_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ptOf_coord

#check @TopComb.Dihedral.joinMap_ne_zero_of_wall
/-- info: 'TopComb.Dihedral.joinMap_ne_zero_of_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_ne_zero_of_wall

#check @TopComb.Dihedral.joinMap_chart₁_ne_zero
/-- info: 'TopComb.Dihedral.joinMap_chart₁_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_chart₁_ne_zero

#check @TopComb.Dihedral.joinMap_chart₁_eq_zero_iff
/-- info: 'TopComb.Dihedral.joinMap_chart₁_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.joinMap_chart₁_eq_zero_iff

#check @TopComb.Dihedral.sign_det_halfMap
/-- info: 'TopComb.Dihedral.sign_det_halfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.sign_det_halfMap

#check @TopComb.Dihedral.brouwerDegree_cell₁_eq
/-- info: 'TopComb.Dihedral.brouwerDegree_cell₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.brouwerDegree_cell₁_eq

#check @TopComb.Dihedral.mem_ker_tripleL
/-- info: 'TopComb.Dihedral.mem_ker_tripleL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.mem_ker_tripleL

#check @TopComb.Dihedral.surjective_tripleL
/-- info: 'TopComb.Dihedral.surjective_tripleL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.surjective_tripleL

#check @TopComb.Dihedral.finrank_ker_of_surjective₃
/-- info: 'TopComb.Dihedral.finrank_ker_of_surjective₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.finrank_ker_of_surjective₃

#check @TopComb.Dihedral.dimH_image_ker₃_lt
/-- info: 'TopComb.Dihedral.dimH_image_ker₃_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.dimH_image_ker₃_lt

#check @TopComb.Dihedral.coordL_unitAmb
/-- info: 'TopComb.Dihedral.coordL_unitAmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.coordL_unitAmb

#check @TopComb.Dihedral.neg_one_pow_eq_of_mod
/-- info: 'TopComb.Dihedral.neg_one_pow_eq_of_mod' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TopComb.Dihedral.neg_one_pow_eq_of_mod

#check @TopComb.Dihedral.exists_zero_of_isReference₁
/-- info: 'TopComb.Dihedral.exists_zero_of_isReference₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₁

#check @TopComb.sideWeight_comp_perm
/-- info: 'TopComb.sideWeight_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sideWeight_comp_perm

#check @TopComb.familyValue_comp_perm
/-- info: 'TopComb.familyValue_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyValue_comp_perm

#check @TopComb.sideWeight_eq_zero_of_diag
/-- info: 'TopComb.sideWeight_eq_zero_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sideWeight_eq_zero_of_diag

#check @TopComb.familyValue_eq_zero_of_diag
/-- info: 'TopComb.familyValue_eq_zero_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyValue_eq_zero_of_diag

#check @TopComb.empty_notMem_of_familyColorable
/-- info: 'TopComb.empty_notMem_of_familyColorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.empty_notMem_of_familyColorable

#check @TopComb.continuous_padCoord
/-- info: 'TopComb.continuous_padCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_padCoord

#check @TopComb.padCoord_update_neg
/-- info: 'TopComb.padCoord_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.padCoord_update_neg

#check @TopComb.padCoord_comp
/-- info: 'TopComb.padCoord_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.padCoord_comp

#check @TopComb.padCoord_ne_zero
/-- info: 'TopComb.padCoord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.padCoord_ne_zero

#check @TopComb.familyValue_nonneg
/-- info: 'TopComb.familyValue_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyValue_nonneg

#check @TopComb.continuous_familyValue
/-- info: 'TopComb.continuous_familyValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_familyValue

#check @TopComb.continuous_familyMap
/-- info: 'TopComb.continuous_familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_familyMap

#check @TopComb.sum_familyMap
/-- info: 'TopComb.sum_familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sum_familyMap

#check @TopComb.familyValue_update_neg
/-- info: 'TopComb.familyValue_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyValue_update_neg

#check @TopComb.familyValue_eq_zero_of_familyMap
/-- info: 'TopComb.familyValue_eq_zero_of_familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.familyValue_eq_zero_of_familyMap

#check @TopComb.not_subset_of_familyValue_eq_zero
/-- info: 'TopComb.not_subset_of_familyValue_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_subset_of_familyValue_eq_zero

#check @TopComb.radonCoord_neg
/-- info: 'TopComb.radonCoord_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.radonCoord_neg

#check @TopComb.continuous_radonCoord
/-- info: 'TopComb.continuous_radonCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.continuous_radonCoord

#check @TopComb.radonPair_of_radonCoord_eq_zero
/-- info: 'TopComb.radonPair_of_radonCoord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.radonPair_of_radonCoord_eq_zero

#check @TopComb.Dihedral.exists_zero_two_pow_add_one
/-- info: 'TopComb.Dihedral.exists_zero_two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_zero_two_pow_add_one

#check @TopComb.Dihedral.exists_zero
/-- info: 'TopComb.Dihedral.exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_zero

#check @TopComb.Dihedral.CollarHyp.toRel
/-- info: 'TopComb.Dihedral.CollarHyp.toRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHyp.toRel

#check @TopComb.Dihedral.CollarHypRel.continuous_comp
/-- info: 'TopComb.Dihedral.CollarHypRel.continuous_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHypRel.continuous_comp

#check @TopComb.Dihedral.CollarHypRel.continuous_collarMap
/-- info: 'TopComb.Dihedral.CollarHypRel.continuous_collarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHypRel.continuous_collarMap

#check @TopComb.Dihedral.brouwerDegree_collarMap_eq_add
/-- info: 'TopComb.Dihedral.brouwerDegree_collarMap_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.brouwerDegree_collarMap_eq_add

#check @TopComb.Dihedral.brouwerDegree_collarMap_eq_one
/-- info: 'TopComb.Dihedral.brouwerDegree_collarMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.brouwerDegree_collarMap_eq_one

#check @TopComb.Dihedral.collar_identity_rel
/-- info: 'TopComb.Dihedral.collar_identity_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.collar_identity_rel

#check @TopComb.Dihedral.CollarHypRel.continuous_slabHi
/-- info: 'TopComb.Dihedral.CollarHypRel.continuous_slabHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHypRel.continuous_slabHi

#check @TopComb.Dihedral.CollarHypRel.continuous_slabLo
/-- info: 'TopComb.Dihedral.CollarHypRel.continuous_slabLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.CollarHypRel.continuous_slabLo

#check @TopComb.Dihedral.even_slabs_cell₀
/-- info: 'TopComb.Dihedral.even_slabs_cell₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.even_slabs_cell₀

#check @TopComb.Dihedral.even_sub_degree_cell₀
/-- info: 'TopComb.Dihedral.even_sub_degree_cell₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.even_sub_degree_cell₀

#check @TopComb.Dihedral.exists_avoid_strata₀
/-- info: 'TopComb.Dihedral.exists_avoid_strata₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_avoid_strata₀

#check @TopComb.Dihedral.chart₀_mem_walls₀_of_frontier
/-- info: 'TopComb.Dihedral.chart₀_mem_walls₀_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.chart₀_mem_walls₀_of_frontier

#check @TopComb.Dihedral.odd_degree_cell₀_of_isJoinHomotopy
/-- info: 'TopComb.Dihedral.odd_degree_cell₀_of_isJoinHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.odd_degree_cell₀_of_isJoinHomotopy

#check @TopComb.Dihedral.ncard_eq_two_mul_ncard_inter
/-- info: 'TopComb.Dihedral.ncard_eq_two_mul_ncard_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ncard_eq_two_mul_ncard_inter

#check @TopComb.Dihedral.update_neg_mem_joinZeros
/-- info: 'TopComb.Dihedral.update_neg_mem_joinZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.update_neg_mem_joinZeros

#check @TopComb.Dihedral.comp_swap_mem_joinZeros
/-- info: 'TopComb.Dihedral.comp_swap_mem_joinZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.comp_swap_mem_joinZeros

#check @TopComb.Dihedral.ncard_joinZeros_eq
/-- info: 'TopComb.Dihedral.ncard_joinZeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.ncard_joinZeros_eq

#check @TopComb.Dihedral.exists_chart₀_eq
/-- info: 'TopComb.Dihedral.exists_chart₀_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_chart₀_eq

#check @TopComb.Dihedral.odd_ncard_cell₀
/-- info: 'TopComb.Dihedral.odd_ncard_cell₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.odd_ncard_cell₀

#check @TopComb.Dihedral.mem_joinSkeleton_of_walls₀
/-- info: 'TopComb.Dihedral.mem_joinSkeleton_of_walls₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.mem_joinSkeleton_of_walls₀

#check @TopComb.Dihedral.notMem_zeroSet_of_joinSkeleton
/-- info: 'TopComb.Dihedral.notMem_zeroSet_of_joinSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.notMem_zeroSet_of_joinSkeleton

#check @TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isJoinHomotopy
/--
info: 'TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isJoinHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isJoinHomotopy

#check @TopComb.Dihedral.exists_odd_ncard_joinZeros
/-- info: 'TopComb.Dihedral.exists_odd_ncard_joinZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_odd_ncard_joinZeros

#check @TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded
/-- info: 'TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded
