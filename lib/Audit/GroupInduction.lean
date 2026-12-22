module

import TopComb.Algebra.CategoryModules.GroupInduction

/-! Group induction as induction over one-object categories, including the formulas for the
group ring tensor generators (tom Dieck, *Transformation Groups*, I(11.10)). -/

#check TopComb.groupCategoryMap
/--
info: 'TopComb.groupCategoryMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupCategoryMap

#check TopComb.groupPoint
/--
info: 'TopComb.groupPoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupPoint

#check TopComb.rightModuleRep
/--
info: 'TopComb.rightModuleRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightModuleRep

#check TopComb.rightModuleRep_apply
/--
info: 'TopComb.rightModuleRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rightModuleRep_apply

#check TopComb.groupRestrictionIso
/--
info: 'TopComb.groupRestrictionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRestrictionIso

#check TopComb.groupInductionIso
/--
info: 'TopComb.groupInductionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupInductionIso

#check TopComb.groupInductionTensor
/--
info: 'TopComb.groupInductionTensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupInductionTensor

#check TopComb.groupInductionTensor_balanced
/--
info: 'TopComb.groupInductionTensor_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupInductionTensor_balanced

#check TopComb.groupInductionTensor_mul
/--
info: 'TopComb.groupInductionTensor_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupInductionTensor_mul

#check TopComb.groupInductionIso_tensor
/--
info: 'TopComb.groupInductionIso_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupInductionIso_tensor
