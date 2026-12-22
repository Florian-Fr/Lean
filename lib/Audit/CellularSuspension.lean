module

import TopComb.GCW.SuspensionIso

/-! # Axiom audit of cellular suspension (tom Dieck II(3.9))

The excision isomorphism, equivariance, the signs on chains and cochains and the resulting
isomorphism on equivariant cohomology. -/

#check TopComb.RelativeSuspension.Stretching.isIso_of_cover
/--
info: 'TopComb.RelativeSuspension.Stretching.isIso_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.Stretching.isIso_of_cover

#check TopComb.RelGCWComplex.isIso_suspPairMap
/--
info: 'TopComb.RelGCWComplex.isIso_suspPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIso_suspPairMap

#check TopComb.RelGCWComplex.isIso_cellularSuspension
/--
info: 'TopComb.RelGCWComplex.isIso_cellularSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isIso_cellularSuspension

#check TopComb.RelGCWComplex.cellularSuspension_equivariant
/--
info: 'TopComb.RelGCWComplex.cellularSuspension_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularSuspension_equivariant

#check TopComb.RelGCWComplex.cellularSuspensionIso_hom
/--
info: 'TopComb.RelGCWComplex.cellularSuspensionIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularSuspensionIso_hom

#check TopComb.RelGCWComplex.signedCellularSuspensionIso_d
/--
info: 'TopComb.RelGCWComplex.signedCellularSuspensionIso_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.signedCellularSuspensionIso_d

#check TopComb.RelGCWComplex.cellularCochainsSuspensionIso_apply
/--
info: 'TopComb.RelGCWComplex.cellularCochainsSuspensionIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCochainsSuspensionIso_apply

#check TopComb.RelGCWComplex.cellularCochainsSuspensionIso_d
/--
info: 'TopComb.RelGCWComplex.cellularCochainsSuspensionIso_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCochainsSuspensionIso_d

#check TopComb.RelGCWComplex.isZero_cylinder_cellularCochains_zero
/--
info: 'TopComb.RelGCWComplex.isZero_cylinder_cellularCochains_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_cylinder_cellularCochains_zero

#check TopComb.RelGCWComplex.cellularCohomologySuspensionIso
/--
info: 'TopComb.RelGCWComplex.cellularCohomologySuspensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCohomologySuspensionIso
