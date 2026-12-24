module

import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-! The localization of stable equivariant cohomology and homology theories at Euler classes: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check TopComb.StableCohomologyTheory.unstable
/--
info: 'TopComb.StableCohomologyTheory.unstable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unstable

#check TopComb.PointedGSpace.zeroSection_homotopic_const
/--
info: 'TopComb.PointedGSpace.zeroSection_homotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.zeroSection_homotopic_const

#check TopComb.PointedGSpace.exists_deformation_to_suspension
/--
info: 'TopComb.PointedGSpace.exists_deformation_to_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.exists_deformation_to_suspension

#check TopComb.ComplexRepClass.toRepRing_injective
/--
info: 'TopComb.ComplexRepClass.toRepRing_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRepClass.toRepRing_injective

#check TopComb.GradedMonoidAction.isInternal_piece
/--
info: 'TopComb.GradedMonoidAction.isInternal_piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.isInternal_piece

#check TopComb.GradedMonoidAction.bijective_localizedMap
/--
info: 'TopComb.GradedMonoidAction.bijective_localizedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.bijective_localizedMap

#check TopComb.GradedMonoidAction.directLimitEquiv
/--
info: 'TopComb.GradedMonoidAction.directLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedMonoidAction.directLimitEquiv

#check TopComb.StableCohomologyTheory.eulerMap_addBasepoint_eq_zero
/--
info: 'TopComb.StableCohomologyTheory.eulerMap_addBasepoint_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.eulerMap_addBasepoint_eq_zero

#check TopComb.StableHomologyTheory.eulerMap_addBasepoint_eq_zero
/--
info: 'TopComb.StableHomologyTheory.eulerMap_addBasepoint_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.eulerMap_addBasepoint_eq_zero

#check TopComb.StableCohomologyTheory.euler_prod
/--
info: 'TopComb.StableCohomologyTheory.euler_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.euler_prod

#check TopComb.StableHomologyTheory.euler_prod
/--
info: 'TopComb.StableHomologyTheory.euler_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.euler_prod

#check TopComb.notMem_localizedSet_iff
/--
info: 'TopComb.notMem_localizedSet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_localizedSet_iff

#check TopComb.localizedSet_withoutTrivialSummand
/--
info: 'TopComb.localizedSet_withoutTrivialSummand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedSet_withoutTrivialSummand

#check TopComb.RelGCWComplex.exists_equivariantMap_zeroSet
/--
info: 'TopComb.RelGCWComplex.exists_equivariantMap_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantMap_zeroSet

#check TopComb.PointedGSpace.isGComplex_localizedSub
/--
info: 'TopComb.PointedGSpace.isGComplex_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isGComplex_localizedSub

#check TopComb.StableCohomologyTheory.toLocalized_eq_zero_iff
/--
info: 'TopComb.StableCohomologyTheory.toLocalized_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.toLocalized_eq_zero_iff

#check TopComb.StableHomologyTheory.toLocalized_eq_zero_iff
/--
info: 'TopComb.StableHomologyTheory.toLocalized_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.toLocalized_eq_zero_iff

#check TopComb.StableCohomologyTheory.bijective_localizedRes_sub
/--
info: 'TopComb.StableCohomologyTheory.bijective_localizedRes_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_localizedRes_sub

#check TopComb.StableHomologyTheory.bijective_localizedPush_sub
/--
info: 'TopComb.StableHomologyTheory.bijective_localizedPush_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_localizedPush_sub

#check TopComb.StableCohomologyTheory.bijective_localizedRes_localizedSub
/--
info: 'TopComb.StableCohomologyTheory.bijective_localizedRes_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_localizedRes_localizedSub

#check TopComb.StableHomologyTheory.bijective_localizedPush_localizedSub
/--
info: 'TopComb.StableHomologyTheory.bijective_localizedPush_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_localizedPush_localizedSub

#check TopComb.StableCohomologyTheory.localizedPieceEquiv
/--
info: 'TopComb.StableCohomologyTheory.localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.localizedPieceEquiv

#check TopComb.StableHomologyTheory.localizedPieceEquiv
/--
info: 'TopComb.StableHomologyTheory.localizedPieceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizedPieceEquiv

#check TopComb.CofinalSequence.sphereIncl_apply
/--
info: 'TopComb.CofinalSequence.sphereIncl_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.sphereIncl_apply

#check TopComb.StableCohomologyTheory.directLimitEquiv
/--
info: 'TopComb.StableCohomologyTheory.directLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.directLimitEquiv

#check TopComb.StableHomologyTheory.directLimitEquiv
/--
info: 'TopComb.StableHomologyTheory.directLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.directLimitEquiv

#check TopComb.StableHomologyTheory.sphereLimitEquiv
/--
info: 'TopComb.StableHomologyTheory.sphereLimitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereLimitEquiv

#check TopComb.StableHomologyTheory.sphereLimitEquiv_of_zeroHom
/--
info: 'TopComb.StableHomologyTheory.sphereLimitEquiv_of_zeroHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereLimitEquiv_of_zeroHom
