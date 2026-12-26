module

import TopComb.CoxeterCatalan.Overview

/-! # Axiom audit of the library: noncrossing partitions and cluster complexes

Prints the principal statements of `TopComb/CoxeterCatalan/` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/CoxeterCatalan.lean`. The file imports only the entry
module of these results, not the root `TopComb`. -/

#check TopComb.CoxeterCatalan.absLE_iff_movedSpace_le
/-- info: 'TopComb.CoxeterCatalan.absLE_iff_movedSpace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.absLE_iff_movedSpace_le

#check TopComb.CoxeterCatalan.OrthogonalOrder.iicOrderIso
/-- info: 'TopComb.CoxeterCatalan.OrthogonalOrder.iicOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.OrthogonalOrder.iicOrderIso

#check TopComb.CoxeterCatalan.IsReflectionGroup.isLeast_movedRank
/-- info: 'TopComb.CoxeterCatalan.IsReflectionGroup.isLeast_movedRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsReflectionGroup.isLeast_movedRank

#check TopComb.CoxeterCatalan.IsReflectionGroup.length_eq_iff
/-- info: 'TopComb.CoxeterCatalan.IsReflectionGroup.length_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsReflectionGroup.length_eq_iff

#check TopComb.CoxeterCatalan.NC.kreweras
/-- info: 'TopComb.CoxeterCatalan.NC.kreweras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.NC.kreweras

#check TopComb.CoxeterCatalan.NC.gradeOrder
/-- info: 'TopComb.CoxeterCatalan.NC.gradeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.NC.gradeOrder

#check TopComb.CoxeterCatalan.NC.iccOrderIso
/-- info: 'TopComb.CoxeterCatalan.NC.iccOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.NC.iccOrderIso

#check TopComb.CoxeterCatalan.exists_isOrthogonalRep
/-- info: 'TopComb.CoxeterCatalan.exists_isOrthogonalRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.exists_isOrthogonalRep

#check TopComb.CoxeterCatalan.exists_isCoxeterElement
/-- info: 'TopComb.CoxeterCatalan.exists_isCoxeterElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.exists_isCoxeterElement

#check TopComb.CoxeterCatalan.IsCoxeterElement.lattice
/-- info: 'TopComb.CoxeterCatalan.IsCoxeterElement.lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsCoxeterElement.lattice

#check TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel
/-- info: 'TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsSimpleList.isELLabeling_rootLabel

#check TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex
/-- info: 'TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsCoxeterElement.isShellable_orderComplex

#check TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex
/-- info: 'TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsCoxeterElement.isHomotopyCohenMacaulay_orderComplex

#check TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge
/-- info: 'TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge

#check TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList
/-- info: 'TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList

#check TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique
/-- info: 'TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique

#check TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList_length_eq
/-- info: 'TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList_length_eq

#check TopComb.CoxeterCatalan.AbsolutePoset.nonempty_orderIso_orderDual
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.nonempty_orderIso_orderDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.nonempty_orderIso_orderDual

#check TopComb.CoxeterCatalan.AbsolutePoset.reflectionLength_wordProd
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.reflectionLength_wordProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.reflectionLength_wordProd

#check TopComb.CoxeterCatalan.AbsolutePoset.lattice
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.lattice

#check TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex

#check TopComb.CoxeterCatalan.AbsolutePoset.isHomotopyCohenMacaulay_orderComplex
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.isHomotopyCohenMacaulay_orderComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.isHomotopyCohenMacaulay_orderComplex

#check TopComb.CoxeterCatalan.AbsolutePoset.nonempty_homotopyEquiv_sphereWedge
/-- info: 'TopComb.CoxeterCatalan.AbsolutePoset.nonempty_homotopyEquiv_sphereWedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.AbsolutePoset.nonempty_homotopyEquiv_sphereWedge

#check TopComb.CoxeterCatalan.reflectionLength_permCoxeterSystem
/-- info: 'TopComb.CoxeterCatalan.reflectionLength_permCoxeterSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.reflectionLength_permCoxeterSystem

#check TopComb.CoxeterCatalan.nonempty_orderIso_noncrossingPartition
/-- info: 'TopComb.CoxeterCatalan.nonempty_orderIso_noncrossingPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.nonempty_orderIso_noncrossingPartition

#check TopComb.CoxeterCatalan.card_Iic_permCoxeterSystem
/-- info: 'TopComb.CoxeterCatalan.card_Iic_permCoxeterSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.card_Iic_permCoxeterSystem

#check TopComb.CoxeterCatalan.isReduced_sortingWord
/-- info: 'TopComb.CoxeterCatalan.isReduced_sortingWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.isReduced_sortingWord

#check TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex
/-- info: 'TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.isVertexDecomposable_multiclusterComplex

#check TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex
/-- info: 'TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.card_eq_iff_isReduced_multiclusterComplex

#check TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex
/-- info: 'TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.isCombinatorialSphere_multiclusterComplex

#check TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex
/-- info: 'TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex

#check TopComb.CoxeterCatalan.IsOrthogonalRep.pairwise_rootSeq_sortingWord
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.pairwise_rootSeq_sortingWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.pairwise_rootSeq_sortingWord

#check TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff

#check TopComb.CoxeterCatalan.mem_clusterComplex_iff_forall_pair
/-- info: 'TopComb.CoxeterCatalan.mem_clusterComplex_iff_forall_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.mem_clusterComplex_iff_forall_pair

#check TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.isCompatible_rotateRoot

#check TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.eq_isCompatible_of_recursion

#check TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map
/-- info: 'TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.exists_multitriangulationComplex_eq_map

#check TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map
/-- info: 'TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.exists_dissectionComplex_eq_map

#check TopComb.CoxeterCatalan.card_noncrossing_four
/-- info: 'TopComb.CoxeterCatalan.card_noncrossing_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.card_noncrossing_four

#check TopComb.CoxeterCatalan.clusterComplex_four
/-- info: 'TopComb.CoxeterCatalan.clusterComplex_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.clusterComplex_four

#check TopComb.CoxeterCatalan.IsOrthogonalRep.length_eq_of_inversionSet_subset
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.length_eq_of_inversionSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.length_eq_of_inversionSet_subset

#check TopComb.CoxeterCatalan.IsOrthogonalRep.posLift_conj_eq
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.posLift_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.posLift_conj_eq

#check TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.unique
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.unique

#check TopComb.CoxeterCatalan.IsOrthogonalRep.exists_isLift
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.exists_isLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.exists_isLift

#check TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.of_sublist
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.of_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.of_sublist

#check TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.mul_eq
/-- info: 'TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.IsOrthogonalRep.IsLift.mul_eq

#check TopComb.CoxeterCatalan.hurwitzEquiv_map_simple
/-- info: 'TopComb.CoxeterCatalan.hurwitzEquiv_map_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.hurwitzEquiv_map_simple

#check TopComb.CoxeterCatalan.DualBraidGroup.braid_relation
/-- info: 'TopComb.CoxeterCatalan.DualBraidGroup.braid_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.DualBraidGroup.braid_relation

#check TopComb.CoxeterCatalan.exists_mulEquiv_dualBraidGroup
/-- info: 'TopComb.CoxeterCatalan.exists_mulEquiv_dualBraidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.exists_mulEquiv_dualBraidGroup

#check TopComb.CoxeterCatalan.card_isReflection
/-- info: 'TopComb.CoxeterCatalan.card_isReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.card_isReflection

#check TopComb.CoxeterCatalan.card_Iic_pair
/-- info: 'TopComb.CoxeterCatalan.card_Iic_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.card_Iic_pair

#check TopComb.CoxeterCatalan.nonempty_homeomorph_circle_pair
/-- info: 'TopComb.CoxeterCatalan.nonempty_homeomorph_circle_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoxeterCatalan.nonempty_homeomorph_circle_pair
