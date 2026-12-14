module

import TopComb.Index.Hyperoctahedral.Join
import TopComb.Index.Hyperoctahedral.Collar
import TopComb.Index.Hyperoctahedral.Reference
import TopComb.Index.Hyperoctahedral.ExistsZero

/-! # Axiom audit of the library: the join scheme and the hyperoctahedral engine

Prints the principal statements of `TopComb/Index/Hyperoctahedral/` and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Hyperoctahedral.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

#check TopComb.Hyperoctahedral.continuous_joinMapK
/-- info: 'TopComb.Hyperoctahedral.continuous_joinMapK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.continuous_joinMapK

#check TopComb.Hyperoctahedral.joinMapK_wkAct
/-- info: 'TopComb.Hyperoctahedral.joinMapK_wkAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinMapK_wkAct

#check TopComb.Hyperoctahedral.joinMapK_mem_joinTgtSub
/-- info: 'TopComb.Hyperoctahedral.joinMapK_mem_joinTgtSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinMapK_mem_joinTgtSub

#check TopComb.Hyperoctahedral.joinMapK_eq_zero_iff
/-- info: 'TopComb.Hyperoctahedral.joinMapK_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinMapK_eq_zero_iff

#check TopComb.Hyperoctahedral.exists_joinMapK_eq_zero_iff
/-- info: 'TopComb.Hyperoctahedral.exists_joinMapK_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.exists_joinMapK_eq_zero_iff

#check TopComb.Hyperoctahedral.walsh_testMap_of_eq
/-- info: 'TopComb.Hyperoctahedral.walsh_testMap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.walsh_testMap_of_eq

#check TopComb.Hyperoctahedral.walsh_testMap_of_eq_neg
/-- info: 'TopComb.Hyperoctahedral.walsh_testMap_of_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.walsh_testMap_of_eq_neg

#check TopComb.Hyperoctahedral.walsh_joinMapK_testMap_of_eq
/-- info: 'TopComb.Hyperoctahedral.walsh_joinMapK_testMap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.walsh_joinMapK_testMap_of_eq

#check TopComb.Hyperoctahedral.joinMapK_testMap_ne_zero
/-- info: 'TopComb.Hyperoctahedral.joinMapK_testMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinMapK_testMap_ne_zero

#check TopComb.Hyperoctahedral.testMap_lineMap_ne_zero
/-- info: 'TopComb.Hyperoctahedral.testMap_lineMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.testMap_lineMap_ne_zero

#check TopComb.Hyperoctahedral.joinMapK_lineMap_ne_zero
/-- info: 'TopComb.Hyperoctahedral.joinMapK_lineMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinMapK_lineMap_ne_zero

#check TopComb.Hyperoctahedral.forall_exists_zero_iff_not_exists_sphere_join
/-- info: 'TopComb.Hyperoctahedral.forall_exists_zero_iff_not_exists_sphere_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.forall_exists_zero_iff_not_exists_sphere_join

#check TopComb.Hyperoctahedral.massEquipartPropK_of_forall_exists_zero_join
/-- info: 'TopComb.Hyperoctahedral.massEquipartPropK_of_forall_exists_zero_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.massEquipartPropK_of_forall_exists_zero_join

#check TopComb.Hyperoctahedral.massEquipartPropK_of_probability
/-- info: 'TopComb.Hyperoctahedral.massEquipartPropK_of_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.massEquipartPropK_of_probability

#check TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy
/-- info: 'TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy

#check TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy_join
/-- info: 'TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.massEquipartPropK_of_not_exists_homotopy_join

#check TopComb.Hyperoctahedral.GrpAct.sym_apply
/-- info: 'TopComb.Hyperoctahedral.GrpAct.sym_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.sym_apply

#check TopComb.Hyperoctahedral.GrpAct.sym_equivariant
/-- info: 'TopComb.Hyperoctahedral.GrpAct.sym_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.sym_equivariant

#check TopComb.Hyperoctahedral.GrpAct.equivariant_add
/-- info: 'TopComb.Hyperoctahedral.GrpAct.equivariant_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.equivariant_add

#check TopComb.Hyperoctahedral.GrpAct.exists_avoid
/-- info: 'TopComb.Hyperoctahedral.GrpAct.exists_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.exists_avoid

#check TopComb.Hyperoctahedral.brouwerDegree_eq_sum
/-- info: 'TopComb.Hyperoctahedral.brouwerDegree_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.brouwerDegree_eq_sum

#check TopComb.Hyperoctahedral.CollarHypN.collar_identityN
/-- info: 'TopComb.Hyperoctahedral.CollarHypN.collar_identityN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.CollarHypN.collar_identityN

#check TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_slab
/-- info: 'TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_slab

#check TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_cellN
/-- info: 'TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_cellN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.CollarHypN.even_brouwerDegree_cellN

#check TopComb.Hyperoctahedral.isStrictShieldedK_testMap
/-- info: 'TopComb.Hyperoctahedral.isStrictShieldedK_testMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.isStrictShieldedK_testMap

#check TopComb.Hyperoctahedral.walsh_nonpos_of_eq_neg
/-- info: 'TopComb.Hyperoctahedral.walsh_nonpos_of_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.walsh_nonpos_of_eq_neg

#check TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree
/-- info: 'TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree

#check TopComb.Hyperoctahedral.joinHomY_equivariant
/-- info: 'TopComb.Hyperoctahedral.joinHomY_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinHomY_equivariant

#check TopComb.Hyperoctahedral.finrank_YK
/-- info: 'TopComb.Hyperoctahedral.finrank_YK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.finrank_YK

#check TopComb.Hyperoctahedral.gapK_chartL
/-- info: 'TopComb.Hyperoctahedral.gapK_chartL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.gapK_chartL

#check TopComb.Hyperoctahedral.chartL_injective
/-- info: 'TopComb.Hyperoctahedral.chartL_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.chartL_injective

#check TopComb.Hyperoctahedral.chartL_gap
/-- info: 'TopComb.Hyperoctahedral.chartL_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.chartL_gap

#check TopComb.Hyperoctahedral.jnK_chartL
/-- info: 'TopComb.Hyperoctahedral.jnK_chartL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.jnK_chartL

#check TopComb.Hyperoctahedral.pairEl_cellSec
/-- info: 'TopComb.Hyperoctahedral.pairEl_cellSec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.pairEl_cellSec

#check TopComb.Hyperoctahedral.pairEl_mem_KSub
/-- info: 'TopComb.Hyperoctahedral.pairEl_mem_KSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.pairEl_mem_KSub

#check TopComb.Hyperoctahedral.sepAmb_pairEl
/-- info: 'TopComb.Hyperoctahedral.sepAmb_pairEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.sepAmb_pairEl

#check TopComb.Hyperoctahedral.pairEl_involutive
/-- info: 'TopComb.Hyperoctahedral.pairEl_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.pairEl_involutive

#check TopComb.Hyperoctahedral.odd_brouwerDegree_joinMapY
/-- info: 'TopComb.Hyperoctahedral.odd_brouwerDegree_joinMapY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.odd_brouwerDegree_joinMapY

#check TopComb.Hyperoctahedral.exists_cellDomK_of_mem
/-- info: 'TopComb.Hyperoctahedral.exists_cellDomK_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.exists_cellDomK_of_mem

#check TopComb.Hyperoctahedral.eq_one_of_wkAct_eq
/-- info: 'TopComb.Hyperoctahedral.eq_one_of_wkAct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.eq_one_of_wkAct_eq

#check TopComb.Hyperoctahedral.isClosed_joinNonFree
/-- info: 'TopComb.Hyperoctahedral.isClosed_joinNonFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.isClosed_joinNonFree

#check TopComb.Hyperoctahedral.finrank_YK_eq_EK
/-- info: 'TopComb.Hyperoctahedral.finrank_YK_eq_EK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.finrank_YK_eq_EK

#check TopComb.Hyperoctahedral.finrank_stratL
/-- info: 'TopComb.Hyperoctahedral.finrank_stratL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.finrank_stratL

#check TopComb.Hyperoctahedral.dimH_image_stratL_le
/-- info: 'TopComb.Hyperoctahedral.dimH_image_stratL_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.dimH_image_stratL_le

#check TopComb.Hyperoctahedral.frontier_cellDomK_subset
/-- info: 'TopComb.Hyperoctahedral.frontier_cellDomK_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.frontier_cellDomK_subset

#check TopComb.Hyperoctahedral.GrpAct.equivariant_conj
/-- info: 'TopComb.Hyperoctahedral.GrpAct.equivariant_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.equivariant_conj

#check TopComb.Hyperoctahedral.exists_zero_of_isReferenceK
/-- info: 'TopComb.Hyperoctahedral.exists_zero_of_isReferenceK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.exists_zero_of_isReferenceK
