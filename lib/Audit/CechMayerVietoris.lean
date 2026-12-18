module

import TopComb.Cech.CircleProduct
import TopComb.Cech.Tautness

/-! # Axiom audit of the library: Mayer–Vietoris sequences and tautness in Čech cohomology

Prints the statements on closed subspace pairs, the Mayer–Vietoris sequence of a closed cover
(on the nerves and in Čech cohomology, with its naturality), closed excision and disjoint unions,
tautness of closed neighbourhood systems, and products with the disk and the circle (with
`Ȟ⁰(pt; M) ≅ M` and the generator `u₀ ∈ Ȟ²(D², S¹; ℤ)`), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechMayerVietoris.lean`. -/

#check @TopComb.Cech.PointCell

/--
info: 'TopComb.Cech.PointCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.PointCell

#check @TopComb.Cech.bijective_circleSplitting

/--
info: 'TopComb.Cech.bijective_circleSplitting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_circleSplitting

#check @TopComb.Cech.circleHomeomorph

/--
info: 'TopComb.Cech.circleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleHomeomorph

#check @TopComb.Cech.circleProductEquiv

/--
info: 'TopComb.Cech.circleProductEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleProductEquiv

#check @TopComb.Cech.circleProductEquivZero

/--
info: 'TopComb.Cech.circleProductEquivZero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleProductEquivZero

#check @TopComb.Cech.circleSection

/--
info: 'TopComb.Cech.circleSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSection

#check @TopComb.Cech.circleSectionMap

/--
info: 'TopComb.Cech.circleSectionMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSectionMap

#check @TopComb.Cech.circleSectionMap_restriction_diskProjMap_apply

/--
info: 'TopComb.Cech.circleSectionMap_restriction_diskProjMap_apply' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSectionMap_restriction_diskProjMap_apply

#check @TopComb.Cech.circleSplitting

/--
info: 'TopComb.Cech.circleSplitting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSplitting

#check @TopComb.Cech.circleSplitting_apply

/--
info: 'TopComb.Cech.circleSplitting_apply' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSplitting_apply

#check @TopComb.Cech.continuous_circleSection

/--
info: 'TopComb.Cech.continuous_circleSection' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_circleSection

#check @TopComb.Cech.diskBoundary

/--
info: 'TopComb.Cech.diskBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskBoundary

#check @TopComb.Cech.diskBoundaryEquiv

/--
info: 'TopComb.Cech.diskBoundaryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskBoundaryEquiv

#check @TopComb.Cech.diskBoundaryEquiv_diskGenerator

/--
info: 'TopComb.Cech.diskBoundaryEquiv_diskGenerator' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskBoundaryEquiv_diskGenerator

#check @TopComb.Cech.diskCentre

/--
info: 'TopComb.Cech.diskCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCentre

#check @TopComb.Cech.diskCircle

/--
info: 'TopComb.Cech.diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCircle

#check @TopComb.Cech.diskContraction

/--
info: 'TopComb.Cech.diskContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskContraction

#check @TopComb.Cech.diskGenerator

/--
info: 'TopComb.Cech.diskGenerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskGenerator

#check @TopComb.Cech.diskOne

/--
info: 'TopComb.Cech.diskOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskOne

#check @TopComb.Cech.diskProjMap

/--
info: 'TopComb.Cech.diskProjMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskProjMap

#check @TopComb.Cech.diskProjMap_restriction_circleSectionMap

/--
info: 'TopComb.Cech.diskProjMap_restriction_circleSectionMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskProjMap_restriction_circleSectionMap

#check @TopComb.Cech.diskZero

/--
info: 'TopComb.Cech.diskZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskZero

#check @TopComb.Cech.diskZeroMap

/--
info: 'TopComb.Cech.diskZeroMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskZeroMap

#check @TopComb.Cech.diskZeroMap_comp_diskProjMap

/--
info: 'TopComb.Cech.diskZeroMap_comp_diskProjMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskZeroMap_comp_diskProjMap

#check @TopComb.Cech.diskZeroMap_diskProjMap_apply

/--
info: 'TopComb.Cech.diskZeroMap_diskProjMap_apply' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskZeroMap_diskProjMap_apply

#check @TopComb.Cech.existsUnique_eq_zsmul_diskGenerator

/--
info: 'TopComb.Cech.existsUnique_eq_zsmul_diskGenerator' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.existsUnique_eq_zsmul_diskGenerator

#check @TopComb.Cech.injective_restriction_diskCircle

/--
info: 'TopComb.Cech.injective_restriction_diskCircle' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restriction_diskCircle

#check @TopComb.Cech.uniquePointCellZero

/--
info: 'TopComb.Cech.uniquePointCellZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.uniquePointCellZero

#check @TopComb.Cech.isClosed_diskBoundary

/--
info: 'TopComb.Cech.isClosed_diskBoundary' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_diskBoundary

#check @TopComb.Cech.isClosed_diskCircle

/--
info: 'TopComb.Cech.isClosed_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_diskCircle

#check @TopComb.Cech.isEmpty_pointCell_succ

/--
info: 'TopComb.Cech.isEmpty_pointCell_succ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isEmpty_pointCell_succ

#check @TopComb.Cech.mem_diskCircle

/--
info: 'TopComb.Cech.mem_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_diskCircle

#check @TopComb.Cech.nonempty_pointCell_zero

/--
info: 'TopComb.Cech.nonempty_pointCell_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_pointCell_zero

#check @TopComb.Cech.pointCochains

/--
info: 'TopComb.Cech.pointCochains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointCochains

#check @TopComb.Cech.pointCochainsZeroEquiv

/--
info: 'TopComb.Cech.pointCochainsZeroEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointCochainsZeroEquiv

#check @TopComb.Cech.pointCochains_d_zero

/--
info: 'TopComb.Cech.pointCochains_d_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointCochains_d_zero

#check @TopComb.Cech.pointEquiv

/--
info: 'TopComb.Cech.pointEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointEquiv

#check @TopComb.Cech.preimage_diskRel_empty

/--
info: 'TopComb.Cech.preimage_diskRel_empty' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_diskRel_empty

#check @TopComb.Cech.smul_mem_disk

/--
info: 'TopComb.Cech.smul_mem_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_mem_disk

#check @TopComb.Cech.subsingleton_pointCell_zero

/--
info: 'TopComb.Cech.subsingleton_pointCell_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_pointCell_zero

#check @TopComb.Cech.surjective_closedConnecting_diskCircle

/--
info: 'TopComb.Cech.surjective_closedConnecting_diskCircle' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_closedConnecting_diskCircle

#check @TopComb.Cech.Disk

/--
info: 'TopComb.Cech.Disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Disk

#check @TopComb.Cech.Seg

/--
info: 'TopComb.Cech.Seg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Seg

#check @TopComb.Cech.abs_sign

/--
info: 'TopComb.Cech.abs_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.abs_sign

#check @TopComb.Cech.bijective_diskConnecting

/--
info: 'TopComb.Cech.bijective_diskConnecting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_diskConnecting

#check @TopComb.Cech.bijective_segConnecting

/--
info: 'TopComb.Cech.bijective_segConnecting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segConnecting

#check @TopComb.Cech.continuous_diskPush

/--
info: 'TopComb.Cech.continuous_diskPush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_diskPush

#check @TopComb.Cech.diskConnecting

/--
info: 'TopComb.Cech.diskConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskConnecting

#check @TopComb.Cech.diskEquiv

/--
info: 'TopComb.Cech.diskEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskEquiv

#check @TopComb.Cech.diskEquiv_naturality

/--
info: 'TopComb.Cech.diskEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskEquiv_naturality

#check @TopComb.Cech.diskHalf

/--
info: 'TopComb.Cech.diskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHalf

#check @TopComb.Cech.diskHalf_union

/--
info: 'TopComb.Cech.diskHalf_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHalf_union

#check @TopComb.Cech.diskHomotopy

/--
info: 'TopComb.Cech.diskHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHomotopy

#check @TopComb.Cech.diskMiddleHomeomorph

/--
info: 'TopComb.Cech.diskMiddleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskMiddleHomeomorph

#check @TopComb.Cech.diskMiddleHomeomorph_preimage

/--
info: 'TopComb.Cech.diskMiddleHomeomorph_preimage' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskMiddleHomeomorph_preimage

#check @TopComb.Cech.diskPush

/--
info: 'TopComb.Cech.diskPush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush

#check @TopComb.Cech.diskPush_eq_self

/--
info: 'TopComb.Cech.diskPush_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush_eq_self

#check @TopComb.Cech.diskPush_im

/--
info: 'TopComb.Cech.diskPush_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush_im

#check @TopComb.Cech.diskPush_mem

/--
info: 'TopComb.Cech.diskPush_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush_mem

#check @TopComb.Cech.diskPush_re

/--
info: 'TopComb.Cech.diskPush_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush_re

#check @TopComb.Cech.diskPush_zero

/--
info: 'TopComb.Cech.diskPush_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskPush_zero

#check @TopComb.Cech.diskRel

/--
info: 'TopComb.Cech.diskRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRel

#check @TopComb.Cech.diskRel_subset

/--
info: 'TopComb.Cech.diskRel_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRel_subset

#check @TopComb.Cech.diskRetract

/--
info: 'TopComb.Cech.diskRetract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRetract

#check @TopComb.Cech.diskSuspensionEquiv

/--
info: 'TopComb.Cech.diskSuspensionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskSuspensionEquiv

#check @TopComb.Cech.diskSuspensionEquiv_naturality

/--
info: 'TopComb.Cech.diskSuspensionEquiv_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskSuspensionEquiv_naturality

#check @TopComb.Cech.eq_sign_of_abs_eq_one

/--
info: 'TopComb.Cech.eq_sign_of_abs_eq_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_sign_of_abs_eq_one

#check @TopComb.Cech.eq_zero_of_mem_segHalf_inter

/--
info: 'TopComb.Cech.eq_zero_of_mem_segHalf_inter' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_mem_segHalf_inter

#check @TopComb.Cech.im_eq_zero_of_mem_diskHalf_inter

/--
info: 'TopComb.Cech.im_eq_zero_of_mem_diskHalf_inter' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.im_eq_zero_of_mem_diskHalf_inter

#check @TopComb.Cech.isClosed_diskHalf

/--
info: 'TopComb.Cech.isClosed_diskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_diskHalf

#check @TopComb.Cech.isClosed_diskRel

/--
info: 'TopComb.Cech.isClosed_diskRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_diskRel

#check @TopComb.Cech.isClosed_segHalf

/--
info: 'TopComb.Cech.isClosed_segHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_segHalf

#check @TopComb.Cech.isClosed_segRel

/--
info: 'TopComb.Cech.isClosed_segRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_segRel

#check @TopComb.Cech.mapsTo_diskHalf

/--
info: 'TopComb.Cech.mapsTo_diskHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_diskHalf

#check @TopComb.Cech.mapsTo_segHalf

/--
info: 'TopComb.Cech.mapsTo_segHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mapsTo_segHalf

#check @TopComb.Cech.norm_diskPush_one

/--
info: 'TopComb.Cech.norm_diskPush_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_diskPush_one

#check @TopComb.Cech.norm_le_one_of_mem_disk

/--
info: 'TopComb.Cech.norm_le_one_of_mem_disk' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_le_one_of_mem_disk

#check @TopComb.Cech.norm_sq_eq

/--
info: 'TopComb.Cech.norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_sq_eq

#check @TopComb.Cech.punit_equivariant

/--
info: 'TopComb.Cech.punit_equivariant' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.punit_equivariant

#check @TopComb.Cech.segConnecting

/--
info: 'TopComb.Cech.segConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segConnecting

#check @TopComb.Cech.segHalf

/--
info: 'TopComb.Cech.segHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segHalf

#check @TopComb.Cech.segHalf_union

/--
info: 'TopComb.Cech.segHalf_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segHalf_union

#check @TopComb.Cech.segHomotopy

/--
info: 'TopComb.Cech.segHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segHomotopy

#check @TopComb.Cech.segMiddleHomeomorph

/--
info: 'TopComb.Cech.segMiddleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segMiddleHomeomorph

#check @TopComb.Cech.segMiddleHomeomorph_preimage

/--
info: 'TopComb.Cech.segMiddleHomeomorph_preimage' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segMiddleHomeomorph_preimage

#check @TopComb.Cech.segRel

/--
info: 'TopComb.Cech.segRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segRel

#check @TopComb.Cech.segRel_subset

/--
info: 'TopComb.Cech.segRel_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segRel_subset

#check @TopComb.Cech.segRetract

/--
info: 'TopComb.Cech.segRetract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segRetract

#check @TopComb.Cech.segSuspensionEquiv

/--
info: 'TopComb.Cech.segSuspensionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segSuspensionEquiv

#check @TopComb.Cech.segSuspensionEquiv_naturality

/--
info: 'TopComb.Cech.segSuspensionEquiv_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segSuspensionEquiv_naturality

#check @TopComb.Cech.sign_mem_Icc

/--
info: 'TopComb.Cech.sign_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sign_mem_Icc

#check @TopComb.Cech.sign_mul_self

/--
info: 'TopComb.Cech.sign_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sign_mul_self

#check @TopComb.Cech.subsingleton_cohomology_diskHalf

/--
info: 'TopComb.Cech.subsingleton_cohomology_diskHalf' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_diskHalf

#check @TopComb.Cech.subsingleton_cohomology_disk_one

/--
info: 'TopComb.Cech.subsingleton_cohomology_disk_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_disk_one

#check @TopComb.Cech.subsingleton_cohomology_disk_zero

/--
info: 'TopComb.Cech.subsingleton_cohomology_disk_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_disk_zero

#check @TopComb.Cech.subsingleton_cohomology_of_homotopy

/--
info: 'TopComb.Cech.subsingleton_cohomology_of_homotopy' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_homotopy

#check @TopComb.Cech.subsingleton_cohomology_segHalf

/--
info: 'TopComb.Cech.subsingleton_cohomology_segHalf' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_segHalf

#check @TopComb.Cech.subsingleton_cohomology_seg_zero

/--
info: 'TopComb.Cech.subsingleton_cohomology_seg_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_seg_zero

#check @TopComb.Cech.bijective_mvConnecting_of_pieces

/--
info: 'TopComb.Cech.bijective_mvConnecting_of_pieces' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_mvConnecting_of_pieces

#check @TopComb.Cech.bijective_mvToProd_of_disjoint

/--
info: 'TopComb.Cech.bijective_mvToProd_of_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_mvToProd_of_disjoint

#check @TopComb.Cech.disjointUnionEquiv

/--
info: 'TopComb.Cech.disjointUnionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.disjointUnionEquiv

#check @TopComb.Cech.excisionEquiv

/--
info: 'TopComb.Cech.excisionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.excisionEquiv

#check @TopComb.Cech.excisionEquiv_apply

/--
info: 'TopComb.Cech.excisionEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.excisionEquiv_apply

#check @TopComb.Cech.injective_cohomologyMap_excision

/--
info: 'TopComb.Cech.injective_cohomologyMap_excision' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_cohomologyMap_excision

#check @TopComb.Cech.injective_mvToProd_zero

/--
info: 'TopComb.Cech.injective_mvToProd_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_mvToProd_zero

#check @TopComb.Cech.isIso_cohomologyMap_excision

/--
info: 'TopComb.Cech.isIso_cohomologyMap_excision' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_excision

#check @TopComb.Cech.isZero_cohomology_univ

/--
info: 'TopComb.Cech.isZero_cohomology_univ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isZero_cohomology_univ

#check @TopComb.Cech.subsingleton_cohomology_of_eq_univ

/--
info: 'TopComb.Cech.subsingleton_cohomology_of_eq_univ' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_eq_univ

#check @TopComb.Cech.subsingleton_cohomology_of_isEmpty

/--
info: 'TopComb.Cech.subsingleton_cohomology_of_isEmpty' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_isEmpty

#check @TopComb.Cech.subsingleton_cohomology_zero_of_pieces

/--
info: 'TopComb.Cech.subsingleton_cohomology_zero_of_pieces' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_zero_of_pieces

#check @TopComb.Cech.surjective_cohomologyMap_excision

/--
info: 'TopComb.Cech.surjective_cohomologyMap_excision' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyMap_excision

#check @TopComb.Smith.MVQuad.injective_toProd_zero

/--
info: 'TopComb.Smith.MVQuad.injective_toProd_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.injective_toProd_zero

#check @TopComb.Cech.GCovering.IsCentered

/--
info: 'TopComb.Cech.GCovering.IsCentered' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsCentered

#check @TopComb.Cech.GCovering.mapsTo_mvQuad

/--
info: 'TopComb.Cech.GCovering.mapsTo_mvQuad' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mapsTo_mvQuad

#check @TopComb.Cech.GCovering.mvQuad

/--
info: 'TopComb.Cech.GCovering.mvQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mvQuad

#check @TopComb.Cech.cohomologyInDiagramRestrict

/--
info: 'TopComb.Cech.cohomologyInDiagramRestrict' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInDiagramRestrict

#check @TopComb.Cech.cohomologyInFullToRel

/--
info: 'TopComb.Cech.cohomologyInFullToRel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInFullToRel

#check @TopComb.Cech.cohomologyInIsoOfIsCofinal

/--
info: 'TopComb.Cech.cohomologyInIsoOfIsCofinal' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfIsCofinal

#check @TopComb.Cech.cohomologyInMap_comp_eq

/--
info: 'TopComb.Cech.cohomologyInMap_comp_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_comp_eq

#check @TopComb.Cech.cohomologyMap_comp_eq

/--
info: 'TopComb.Cech.cohomologyMap_comp_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_eq

#check @TopComb.Cech.colimMap_desc_apply_colimitProdIso_symm

/--
info: 'TopComb.Cech.colimMap_desc_apply_colimitProdIso_symm' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_desc_apply_colimitProdIso_symm

#check @TopComb.Cech.colimMap_neg

/--
info: 'TopComb.Cech.colimMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_neg

#check @TopComb.Cech.colimitProdIso_apply_colimMap_lift

/--
info: 'TopComb.Cech.colimitProdIso_apply_colimMap_lift' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitProdIso_apply_colimMap_lift

#check @TopComb.Cech.exact_colimMap_connecting_mvI

/--
info: 'TopComb.Cech.exact_colimMap_connecting_mvI' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_connecting_mvI

#check @TopComb.Cech.exact_colimMap_desc

/--
info: 'TopComb.Cech.exact_colimMap_desc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_desc

#check @TopComb.Cech.exact_colimMap_lift

/--
info: 'TopComb.Cech.exact_colimMap_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_lift

#check @TopComb.Cech.exact_colimMap_lift_desc

/--
info: 'TopComb.Cech.exact_colimMap_lift_desc' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_lift_desc

#check @TopComb.Cech.exact_colimMap_mvI_mvJ

/--
info: 'TopComb.Cech.exact_colimMap_mvI_mvJ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_mvI_mvJ

#check @TopComb.Cech.exact_colimMap_mvJ_connecting

/--
info: 'TopComb.Cech.exact_colimMap_mvJ_connecting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_mvJ_connecting

#check @TopComb.Cech.exact_mvConnecting_mvToProd

/--
info: 'TopComb.Cech.exact_mvConnecting_mvToProd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_mvConnecting_mvToProd

#check @TopComb.Cech.exact_mvFromProd_mvConnecting

/--
info: 'TopComb.Cech.exact_mvFromProd_mvConnecting' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_mvFromProd_mvConnecting

#check @TopComb.Cech.exact_mvToProd_mvFromProd

/--
info: 'TopComb.Cech.exact_mvToProd_mvFromProd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_mvToProd_mvFromProd

#check @TopComb.Cech.exact_of_linearEquiv

/--
info: 'TopComb.Cech.exact_of_linearEquiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_of_linearEquiv

#check @TopComb.Cech.isCofinal_isCentered

/--
info: 'TopComb.Cech.isCofinal_isCentered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCofinal_isCentered

#check @TopComb.Cech.isCofinal_mvIndex

/--
info: 'TopComb.Cech.isCofinal_mvIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCofinal_mvIndex

#check @TopComb.Cech.isFiltered_of_isCofinal

/--
info: 'TopComb.Cech.isFiltered_of_isCofinal' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isFiltered_of_isCofinal

#check @TopComb.Cech.isIso_cohomologyInMap_val_inter

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_val_inter' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_val_inter

#check @TopComb.Cech.mvConnecting

/--
info: 'TopComb.Cech.mvConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvConnecting

#check @TopComb.Cech.mvConnectingNat

/--
info: 'TopComb.Cech.mvConnectingNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvConnectingNat

#check @TopComb.Cech.mvConnecting_mvPieceIso

/--
info: 'TopComb.Cech.mvConnecting_mvPieceIso' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvConnecting_mvPieceIso

#check @TopComb.Cech.mvConnecting_naturality

/--
info: 'TopComb.Cech.mvConnecting_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvConnecting_naturality

#check @TopComb.Cech.mvDiagram

/--
info: 'TopComb.Cech.mvDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvDiagram

#check @TopComb.Cech.mvFromProd

/--
info: 'TopComb.Cech.mvFromProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvFromProd

#check @TopComb.Cech.mvFromProd_mvPieceIso

/--
info: 'TopComb.Cech.mvFromProd_mvPieceIso' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvFromProd_mvPieceIso

#check @TopComb.Cech.mvIndex

/--
info: 'TopComb.Cech.mvIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvIndex

#check @TopComb.Cech.mvI₁

/--
info: 'TopComb.Cech.mvI₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvI₁

#check @TopComb.Cech.mvI₂

/--
info: 'TopComb.Cech.mvI₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvI₂

#check @TopComb.Cech.mvJ₁

/--
info: 'TopComb.Cech.mvJ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvJ₁

#check @TopComb.Cech.mvJ₂

/--
info: 'TopComb.Cech.mvJ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvJ₂

#check @TopComb.Cech.mvPieceIso

/--
info: 'TopComb.Cech.mvPieceIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvPieceIso

#check @TopComb.Cech.mvRestrict

/--
info: 'TopComb.Cech.mvRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvRestrict

#check @TopComb.Cech.mvRestrict_mvPieceIso_hom

/--
info: 'TopComb.Cech.mvRestrict_mvPieceIso_hom' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvRestrict_mvPieceIso_hom

#check @TopComb.Cech.mvRestrict_mvPieceIso_hom_piece

/--
info: 'TopComb.Cech.mvRestrict_mvPieceIso_hom_piece' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvRestrict_mvPieceIso_hom_piece

#check @TopComb.Cech.mvToProd

/--
info: 'TopComb.Cech.mvToProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvToProd

#check @TopComb.Cech.mvToProd_mvTotalIso

/--
info: 'TopComb.Cech.mvToProd_mvTotalIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvToProd_mvTotalIso

#check @TopComb.Cech.mvTotalIso

/--
info: 'TopComb.Cech.mvTotalIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mvTotalIso

#check @TopComb.Cech.preimage_val_subset_preimage_restrict

/--
info: 'TopComb.Cech.preimage_val_subset_preimage_restrict' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_val_subset_preimage_restrict

#check @TopComb.Cech.prodDiagramDesc

/--
info: 'TopComb.Cech.prodDiagramDesc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramDesc

#check @TopComb.Cech.prodDiagramLift

/--
info: 'TopComb.Cech.prodDiagramLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramLift

#check @TopComb.Cech.toCohomologyIn_cohomologyInFullToRel

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInFullToRel' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInFullToRel

#check @TopComb.Cech.toCohomologyIn_cohomologyInFullToRel_assoc

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInFullToRel_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInFullToRel_assoc

#check @TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap

/--
info: 'TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap

#check @TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_assoc

/--
info: 'TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_assoc

#check @TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id

/--
info: 'TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id

#check @TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id_assoc

/--
info: 'TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_fullToRel_cohomologyInMap_id_assoc

#check @TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom

/--
info: 'TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom

#check @TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom_assoc

/--
info: 'TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_cohomologyInIsoOfIsCofinal_hom_assoc

#check @TopComb.Cech.ι_mvPieceIso_hom_cohomologyMap

/--
info: 'TopComb.Cech.ι_mvPieceIso_hom_cohomologyMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvPieceIso_hom_cohomologyMap

#check @TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn

/--
info: 'TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn

#check @TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn_assoc

/--
info: 'TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvPieceIso_hom_cohomologyToIn_assoc

#check @TopComb.Cech.ι_mvTotalIso_hom_cohomologyMap

/--
info: 'TopComb.Cech.ι_mvTotalIso_hom_cohomologyMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvTotalIso_hom_cohomologyMap

#check @TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn

/--
info: 'TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn

#check @TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn_assoc

/--
info: 'TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_mvTotalIso_hom_cohomologyToIn_assoc

#check @TopComb.Smith.tripleChainMap_congr

/--
info: 'TopComb.Smith.tripleChainMap_congr' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_congr

#check @TopComb.Smith.MVQuad

/--
info: 'TopComb.Smith.MVQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad

#check @TopComb.Smith.MVQuad.L₀

/--
info: 'TopComb.Smith.MVQuad.L₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₀

#check @TopComb.Smith.MVQuad.L₀'

/--
info: 'TopComb.Smith.MVQuad.L₀'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₀'

#check @TopComb.Smith.MVQuad.L₁

/--
info: 'TopComb.Smith.MVQuad.L₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₁

#check @TopComb.Smith.MVQuad.L₁'

/--
info: 'TopComb.Smith.MVQuad.L₁'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₁'

#check @TopComb.Smith.MVQuad.L₂

/--
info: 'TopComb.Smith.MVQuad.L₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₂

#check @TopComb.Smith.MVQuad.L₂'

/--
info: 'TopComb.Smith.MVQuad.L₂'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₂'

#check @TopComb.Smith.MVQuad.L₃

/--
info: 'TopComb.Smith.MVQuad.L₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₃

#check @TopComb.Smith.MVQuad.L₃'

/--
info: 'TopComb.Smith.MVQuad.L₃'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.L₃'

#check @TopComb.Smith.MVQuad.MapsTo

/--
info: 'TopComb.Smith.MVQuad.MapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo

#check @TopComb.Smith.MVQuad.MapsTo.h₀

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₀

#check @TopComb.Smith.MVQuad.MapsTo.h₀'

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₀'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₀'

#check @TopComb.Smith.MVQuad.MapsTo.h₁

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₁

#check @TopComb.Smith.MVQuad.MapsTo.h₁'

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₁'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₁'

#check @TopComb.Smith.MVQuad.MapsTo.h₂

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₂

#check @TopComb.Smith.MVQuad.MapsTo.h₂'

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₂'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₂'

#check @TopComb.Smith.MVQuad.MapsTo.h₃

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₃

#check @TopComb.Smith.MVQuad.MapsTo.h₃'

/--
info: 'TopComb.Smith.MVQuad.MapsTo.h₃'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.MapsTo.h₃'

#check @TopComb.Smith.MVQuad.T₀

/--
info: 'TopComb.Smith.MVQuad.T₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.T₀

#check @TopComb.Smith.MVQuad.T₁

/--
info: 'TopComb.Smith.MVQuad.T₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.T₁

#check @TopComb.Smith.MVQuad.T₂

/--
info: 'TopComb.Smith.MVQuad.T₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.T₂

#check @TopComb.Smith.MVQuad.T₃

/--
info: 'TopComb.Smith.MVQuad.T₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.T₃

#check @TopComb.Smith.MVQuad.cochainShortExact

/--
info: 'TopComb.Smith.MVQuad.cochainShortExact' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.cochainShortExact

#check @TopComb.Smith.MVQuad.connecting

/--
info: 'TopComb.Smith.MVQuad.connecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.connecting

#check @TopComb.Smith.MVQuad.connecting_naturality

/--
info: 'TopComb.Smith.MVQuad.connecting_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.connecting_naturality

#check @TopComb.Smith.MVQuad.cover

/--
info: 'TopComb.Smith.MVQuad.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.cover

#check @TopComb.Smith.MVQuad.exact_connecting_toProd

/--
info: 'TopComb.Smith.MVQuad.exact_connecting_toProd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.exact_connecting_toProd

#check @TopComb.Smith.MVQuad.exact_fromProd_connecting

/--
info: 'TopComb.Smith.MVQuad.exact_fromProd_connecting' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.exact_fromProd_connecting

#check @TopComb.Smith.MVQuad.exact_toProd_fromProd

/--
info: 'TopComb.Smith.MVQuad.exact_toProd_fromProd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.exact_toProd_fromProd

#check @TopComb.Smith.MVQuad.fromProd

/--
info: 'TopComb.Smith.MVQuad.fromProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.fromProd

#check @TopComb.Smith.MVQuad.fromProd_naturality

/--
info: 'TopComb.Smith.MVQuad.fromProd_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.fromProd_naturality

#check @TopComb.Smith.MVQuad.isSplitMono_f

/--
info: 'TopComb.Smith.MVQuad.isSplitMono_f' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.isSplitMono_f

#check @TopComb.Smith.MVQuad.j₁

/--
info: 'TopComb.Smith.MVQuad.j₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.j₁

#check @TopComb.Smith.MVQuad.j₁_mapT₀

/--
info: 'TopComb.Smith.MVQuad.j₁_mapT₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.j₁_mapT₀

#check @TopComb.Smith.MVQuad.j₂

/--
info: 'TopComb.Smith.MVQuad.j₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.j₂

#check @TopComb.Smith.MVQuad.j₂_mapT₀

/--
info: 'TopComb.Smith.MVQuad.j₂_mapT₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.j₂_mapT₀

#check @TopComb.Smith.MVQuad.le₀

/--
info: 'TopComb.Smith.MVQuad.le₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₀

#check @TopComb.Smith.MVQuad.le₁

/--
info: 'TopComb.Smith.MVQuad.le₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₁

#check @TopComb.Smith.MVQuad.le₁₀

/--
info: 'TopComb.Smith.MVQuad.le₁₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₁₀

#check @TopComb.Smith.MVQuad.le₁₀'

/--
info: 'TopComb.Smith.MVQuad.le₁₀'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₁₀'

#check @TopComb.Smith.MVQuad.le₂

/--
info: 'TopComb.Smith.MVQuad.le₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₂

#check @TopComb.Smith.MVQuad.le₂₀

/--
info: 'TopComb.Smith.MVQuad.le₂₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₂₀

#check @TopComb.Smith.MVQuad.le₂₀'

/--
info: 'TopComb.Smith.MVQuad.le₂₀'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₂₀'

#check @TopComb.Smith.MVQuad.le₃

/--
info: 'TopComb.Smith.MVQuad.le₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₃

#check @TopComb.Smith.MVQuad.le₃₁

/--
info: 'TopComb.Smith.MVQuad.le₃₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₃₁

#check @TopComb.Smith.MVQuad.le₃₁'

/--
info: 'TopComb.Smith.MVQuad.le₃₁'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₃₁'

#check @TopComb.Smith.MVQuad.le₃₂

/--
info: 'TopComb.Smith.MVQuad.le₃₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₃₂

#check @TopComb.Smith.MVQuad.le₃₂'

/--
info: 'TopComb.Smith.MVQuad.le₃₂'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.le₃₂'

#check @TopComb.Smith.MVQuad.mapT₀

/--
info: 'TopComb.Smith.MVQuad.mapT₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mapT₀

#check @TopComb.Smith.MVQuad.mapT₁

/--
info: 'TopComb.Smith.MVQuad.mapT₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mapT₁

#check @TopComb.Smith.MVQuad.mapT₂

/--
info: 'TopComb.Smith.MVQuad.mapT₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mapT₂

#check @TopComb.Smith.MVQuad.mapT₃

/--
info: 'TopComb.Smith.MVQuad.mapT₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mapT₃

#check @TopComb.Smith.MVQuad.mvF

/--
info: 'TopComb.Smith.MVQuad.mvF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvF

#check @TopComb.Smith.MVQuad.mvF_comp

/--
info: 'TopComb.Smith.MVQuad.mvF_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvF_comp

#check @TopComb.Smith.MVQuad.mvF_comp_prodEquiv_symm

/--
info: 'TopComb.Smith.MVQuad.mvF_comp_prodEquiv_symm' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvF_comp_prodEquiv_symm

#check @TopComb.Smith.MVQuad.mvF_mvG

/--
info: 'TopComb.Smith.MVQuad.mvF_mvG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvF_mvG

#check @TopComb.Smith.MVQuad.mvG

/--
info: 'TopComb.Smith.MVQuad.mvG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvG

#check @TopComb.Smith.MVQuad.mvG_comp

/--
info: 'TopComb.Smith.MVQuad.mvG_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.mvG_comp

#check @TopComb.Smith.MVQuad.prodEquiv

/--
info: 'TopComb.Smith.MVQuad.prodEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.prodEquiv

#check @TopComb.Smith.MVQuad.prodEquiv_comp_mvG

/--
info: 'TopComb.Smith.MVQuad.prodEquiv_comp_mvG' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.prodEquiv_comp_mvG

#check @TopComb.Smith.MVQuad.sep₁

/--
info: 'TopComb.Smith.MVQuad.sep₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.sep₁

#check @TopComb.Smith.MVQuad.sep₂

/--
info: 'TopComb.Smith.MVQuad.sep₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.sep₂

#check @TopComb.Smith.MVQuad.sep₃

/--
info: 'TopComb.Smith.MVQuad.sep₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.sep₃

#check @TopComb.Smith.MVQuad.sep₄

/--
info: 'TopComb.Smith.MVQuad.sep₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.sep₄

#check @TopComb.Smith.MVQuad.sep₅

/--
info: 'TopComb.Smith.MVQuad.sep₅' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.sep₅

#check @TopComb.Smith.MVQuad.shortComplex

/--
info: 'TopComb.Smith.MVQuad.shortComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.shortComplex

#check @TopComb.Smith.MVQuad.shortComplexMap

/--
info: 'TopComb.Smith.MVQuad.shortComplexMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.shortComplexMap

#check @TopComb.Smith.MVQuad.shortExact

/--
info: 'TopComb.Smith.MVQuad.shortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.shortExact

#check @TopComb.Smith.MVQuad.toProd

/--
info: 'TopComb.Smith.MVQuad.toProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.toProd

#check @TopComb.Smith.MVQuad.toProd_naturality

/--
info: 'TopComb.Smith.MVQuad.toProd_naturality' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.toProd_naturality

#check @TopComb.Smith.MVQuad.tripleChainMap_comp_id

/--
info: 'TopComb.Smith.MVQuad.tripleChainMap_comp_id' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleChainMap_comp_id

#check @TopComb.Smith.MVQuad.tripleChainMap_id_comp

/--
info: 'TopComb.Smith.MVQuad.tripleChainMap_id_comp' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleChainMap_id_comp

#check @TopComb.Smith.MVQuad.tripleIncl_j₁

/--
info: 'TopComb.Smith.MVQuad.tripleIncl_j₁' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleIncl_j₁

#check @TopComb.Smith.MVQuad.tripleIncl_j₂

/--
info: 'TopComb.Smith.MVQuad.tripleIncl_j₂' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleIncl_j₂

#check @TopComb.Smith.MVQuad.tripleIncl_ι₁

/--
info: 'TopComb.Smith.MVQuad.tripleIncl_ι₁' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleIncl_ι₁

#check @TopComb.Smith.MVQuad.tripleIncl_ι₂

/--
info: 'TopComb.Smith.MVQuad.tripleIncl_ι₂' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.tripleIncl_ι₂

#check @TopComb.Smith.MVQuad.ι₁

/--
info: 'TopComb.Smith.MVQuad.ι₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.ι₁

#check @TopComb.Smith.MVQuad.ι₁_j₁

/--
info: 'TopComb.Smith.MVQuad.ι₁_j₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.ι₁_j₁

#check @TopComb.Smith.MVQuad.ι₁_mapT₁

/--
info: 'TopComb.Smith.MVQuad.ι₁_mapT₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.ι₁_mapT₁

#check @TopComb.Smith.MVQuad.ι₂

/--
info: 'TopComb.Smith.MVQuad.ι₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.ι₂

#check @TopComb.Smith.MVQuad.ι₂_mapT₂

/--
info: 'TopComb.Smith.MVQuad.ι₂_mapT₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.MVQuad.ι₂_mapT₂

#check @TopComb.Smith.RelChain.incl_apply

/--
info: 'TopComb.Smith.RelChain.incl_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_apply

#check @TopComb.Smith.RelChain.incl_apply_of_mem

/--
info: 'TopComb.Smith.RelChain.incl_apply_of_mem' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_apply_of_mem

#check @TopComb.Smith.RelChain.incl_injective

/--
info: 'TopComb.Smith.RelChain.incl_injective' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_injective

#check @TopComb.Smith.RelChain.incl_proj

/--
info: 'TopComb.Smith.RelChain.incl_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_proj

#check @TopComb.Smith.RelChain.incl_proj_incl

/--
info: 'TopComb.Smith.RelChain.incl_proj_incl' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_proj_incl

#check @TopComb.Smith.RelChain.mem_of_incl_ne_zero

/--
info: 'TopComb.Smith.RelChain.mem_of_incl_ne_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.mem_of_incl_ne_zero

#check @TopComb.Smith.RelChain.notMem_of_incl_ne_zero

/--
info: 'TopComb.Smith.RelChain.notMem_of_incl_ne_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.notMem_of_incl_ne_zero

#check @TopComb.Smith.RelChain.proj_eq_zero

/--
info: 'TopComb.Smith.RelChain.proj_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.proj_eq_zero

#check @TopComb.Smith.chainHomMk

/--
info: 'TopComb.Smith.chainHomMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainHomMk

#check @TopComb.Smith.chainHomMk_f

/--
info: 'TopComb.Smith.chainHomMk_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainHomMk_f

#check @TopComb.Smith.cohomologyMap_neg

/--
info: 'TopComb.Smith.cohomologyMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_neg

#check @TopComb.Smith.comp_prodLift

/--
info: 'TopComb.Smith.comp_prodLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.comp_prodLift

#check @TopComb.Smith.exists_tripleIncl_eq

/--
info: 'TopComb.Smith.exists_tripleIncl_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_tripleIncl_eq

#check @TopComb.Smith.prodChainComplex

/--
info: 'TopComb.Smith.prodChainComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplex

#check @TopComb.Smith.prodChainComplex_d

/--
info: 'TopComb.Smith.prodChainComplex_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodChainComplex_d

#check @TopComb.Smith.prodDesc

/--
info: 'TopComb.Smith.prodDesc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodDesc

#check @TopComb.Smith.prodDesc_comp

/--
info: 'TopComb.Smith.prodDesc_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodDesc_comp

#check @TopComb.Smith.prodFst

/--
info: 'TopComb.Smith.prodFst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodFst

#check @TopComb.Smith.prodFst_inl_add_snd_inr

/--
info: 'TopComb.Smith.prodFst_inl_add_snd_inr' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodFst_inl_add_snd_inr

#check @TopComb.Smith.prodInl

/--
info: 'TopComb.Smith.prodInl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInl

#check @TopComb.Smith.prodInl_desc

/--
info: 'TopComb.Smith.prodInl_desc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInl_desc

#check @TopComb.Smith.prodInl_fst

/--
info: 'TopComb.Smith.prodInl_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInl_fst

#check @TopComb.Smith.prodInl_snd

/--
info: 'TopComb.Smith.prodInl_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInl_snd

#check @TopComb.Smith.prodInr

/--
info: 'TopComb.Smith.prodInr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInr

#check @TopComb.Smith.prodInr_desc

/--
info: 'TopComb.Smith.prodInr_desc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInr_desc

#check @TopComb.Smith.prodInr_fst

/--
info: 'TopComb.Smith.prodInr_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInr_fst

#check @TopComb.Smith.prodInr_snd

/--
info: 'TopComb.Smith.prodInr_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodInr_snd

#check @TopComb.Smith.prodLift

/--
info: 'TopComb.Smith.prodLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift

#check @TopComb.Smith.prodLift_comp_prodDesc

/--
info: 'TopComb.Smith.prodLift_comp_prodDesc' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift_comp_prodDesc

#check @TopComb.Smith.prodLift_comp_prodLift

/--
info: 'TopComb.Smith.prodLift_comp_prodLift' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift_comp_prodLift

#check @TopComb.Smith.prodLift_fst

/--
info: 'TopComb.Smith.prodLift_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift_fst

#check @TopComb.Smith.prodLift_snd

/--
info: 'TopComb.Smith.prodLift_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodLift_snd

#check @TopComb.Smith.prodSnd

/--
info: 'TopComb.Smith.prodSnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prodSnd

#check @TopComb.Smith.tripleIncl

/--
info: 'TopComb.Smith.tripleIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleIncl

#check @TopComb.Smith.tripleIncl_injective

/--
info: 'TopComb.Smith.tripleIncl_injective' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleIncl_injective

#check @TopComb.Smith.tripleIncl_ne_zero

/--
info: 'TopComb.Smith.tripleIncl_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleIncl_ne_zero

#check @TopComb.Smith.tripleIncl_tripleChainMap_id

/--
info: 'TopComb.Smith.tripleIncl_tripleChainMap_id' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleIncl_tripleChainMap_id

#check @TopComb.Cech.GCovering.exists_meetRelCell

/--
info: 'TopComb.Cech.GCovering.exists_meetRelCell' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_meetRelCell

#check @TopComb.Cech.GCovering.image_meetInclusion_notMem

/--
info: 'TopComb.Cech.GCovering.image_meetInclusion_notMem' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_meetInclusion_notMem

#check @TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetRelChainMap

/--
info: 'TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetRelChainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_cohomologyMap_traceToMeetRelChainMap

#check @TopComb.Cech.GCovering.isIso_meetInclusionRelChainMap

/--
info: 'TopComb.Cech.GCovering.isIso_meetInclusionRelChainMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_meetInclusionRelChainMap

#check @TopComb.Cech.GCovering.isIso_traceRelCohomologyMap

/--
info: 'TopComb.Cech.GCovering.isIso_traceRelCohomologyMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isIso_traceRelCohomologyMap

#check @TopComb.Cech.GCovering.meetInclusionRelChainMap

/--
info: 'TopComb.Cech.GCovering.meetInclusionRelChainMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetInclusionRelChainMap

#check @TopComb.Cech.GCovering.meetInclusion_mem_rel

/--
info: 'TopComb.Cech.GCovering.meetInclusion_mem_rel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetInclusion_mem_rel

#check @TopComb.Cech.GCovering.meetRel

/--
info: 'TopComb.Cech.GCovering.meetRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetRel

#check @TopComb.Cech.GCovering.meetRelCell

/--
info: 'TopComb.Cech.GCovering.meetRelCell' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetRelCell

#check @TopComb.Cech.GCovering.meetRelCell_injective

/--
info: 'TopComb.Cech.GCovering.meetRelCell_injective' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetRelCell_injective

#check @TopComb.Cech.GCovering.meetRelCell_vertices

/--
info: 'TopComb.Cech.GCovering.meetRelCell_vertices' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetRelCell_vertices

#check @TopComb.Cech.GCovering.meetRel_le

/--
info: 'TopComb.Cech.GCovering.meetRel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetRel_le

#check @TopComb.Cech.GCovering.meetToTraceRelChainMap

/--
info: 'TopComb.Cech.GCovering.meetToTraceRelChainMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetToTraceRelChainMap

#check @TopComb.Cech.GCovering.meetToTrace_mem_rel

/--
info: 'TopComb.Cech.GCovering.meetToTrace_mem_rel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.meetToTrace_mem_rel

#check @TopComb.Cech.GCovering.mem_meetRel

/--
info: 'TopComb.Cech.GCovering.mem_meetRel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_meetRel

#check @TopComb.Cech.GCovering.relChainMap_meetInclusion_rel

/--
info: 'TopComb.Cech.GCovering.relChainMap_meetInclusion_rel' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.relChainMap_meetInclusion_rel

#check @TopComb.Cech.GCovering.traceRelCohomologyMap

/--
info: 'TopComb.Cech.GCovering.traceRelCohomologyMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceRelCohomologyMap

#check @TopComb.Cech.GCovering.traceRelCohomologyMap_eq

/--
info: 'TopComb.Cech.GCovering.traceRelCohomologyMap_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceRelCohomologyMap_eq

#check @TopComb.Cech.GCovering.traceToMeetRelChainMap

/--
info: 'TopComb.Cech.GCovering.traceToMeetRelChainMap' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeetRelChainMap

#check @TopComb.Cech.GCovering.traceToMeet_mem_rel

/--
info: 'TopComb.Cech.GCovering.traceToMeet_mem_rel' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceToMeet_mem_rel

#check @TopComb.Cech.GCovering.union_image_traceToMeet_mem_rel

/--
info: 'TopComb.Cech.GCovering.union_image_traceToMeet_mem_rel' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_traceToMeet_mem_rel

#check @TopComb.Cech.cohomologyInIsoOfClosedPair

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosedPair' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosedPair

#check @TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn

#check @TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn_assoc

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosedPair_hom_cohomologyToIn_assoc

#check @TopComb.Cech.isIso_cohomologyInMap_subtypeVal_pair

/--
info: 'TopComb.Cech.isIso_cohomologyInMap_subtypeVal_pair' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyInMap_subtypeVal_pair

#check @TopComb.Cech.traceRelComparison

/--
info: 'TopComb.Cech.traceRelComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceRelComparison

#check @TopComb.Cech.ClosedNbhd

/--
info: 'TopComb.Cech.ClosedNbhd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ClosedNbhd

#check @TopComb.Cech.GCovering.exists_tautProjection

/--
info: 'TopComb.Cech.GCovering.exists_tautProjection' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_tautProjection

#check @TopComb.Cech.GCovering.exists_tautProjection_abs

/--
info: 'TopComb.Cech.GCovering.exists_tautProjection_abs' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_tautProjection_abs

#check @TopComb.Cech.GCovering.mem_nerveRel_mono

/--
info: 'TopComb.Cech.GCovering.mem_nerveRel_mono' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveRel_mono

#check @TopComb.Cech.TautSystem

/--
info: 'TopComb.Cech.TautSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem

#check @TopComb.Cech.TautSystem.colimitIso

/--
info: 'TopComb.Cech.TautSystem.colimitIso' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.colimitIso

#check @TopComb.Cech.TautSystem.exists_proj

/--
info: 'TopComb.Cech.TautSystem.exists_proj' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.exists_proj

#check @TopComb.Cech.TautSystem.exists_restrictMap_eq

/--
info: 'TopComb.Cech.TautSystem.exists_restrictMap_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.exists_restrictMap_eq

#check @TopComb.Cech.TautSystem.exists_restrictMap_eq_zero

/--
info: 'TopComb.Cech.TautSystem.exists_restrictMap_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.exists_restrictMap_eq_zero

#check @TopComb.Cech.TautSystem.isIso_desc

/--
info: 'TopComb.Cech.TautSystem.isIso_desc' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.isIso_desc

#check @TopComb.Cech.TautSystem.le

/--
info: 'TopComb.Cech.TautSystem.le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.le

#check @TopComb.Cech.TautSystem.mono

/--
info: 'TopComb.Cech.TautSystem.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.mono

#check @TopComb.Cech.TautSystem.ι_colimitIso_hom

/--
info: 'TopComb.Cech.TautSystem.ι_colimitIso_hom' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.ι_colimitIso_hom

#check @TopComb.Cech.TautSystem.ι_colimitIso_hom_assoc

/--
info: 'TopComb.Cech.TautSystem.ι_colimitIso_hom_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TautSystem.ι_colimitIso_hom_assoc

#check @TopComb.Cech.exists_ι_eq_of_isFiltered

/--
info: 'TopComb.Cech.exists_ι_eq_of_isFiltered' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ι_eq_of_isFiltered

#check @TopComb.Cech.instIsDirectedOrderClosedNbhd

/--
info: 'TopComb.Cech.instIsDirectedOrderClosedNbhd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.instIsDirectedOrderClosedNbhd

#check @TopComb.Cech.instNonemptyClosedNbhd

/--
info: 'TopComb.Cech.instNonemptyClosedNbhd' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.instNonemptyClosedNbhd

#check @TopComb.Cech.nerveMap

/--
info: 'TopComb.Cech.nerveMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveMap

#check @TopComb.Cech.nerveMap_toCohomology_restrictMap

/--
info: 'TopComb.Cech.nerveMap_toCohomology_restrictMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveMap_toCohomology_restrictMap

#check @TopComb.Cech.restrictMap

/--
info: 'TopComb.Cech.restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap

#check @TopComb.Cech.restrictMap_comp

/--
info: 'TopComb.Cech.restrictMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_comp

#check @TopComb.Cech.restrictMap_id

/--
info: 'TopComb.Cech.restrictMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_id

#check @TopComb.Cech.tautCocone

/--
info: 'TopComb.Cech.tautCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautCocone

#check @TopComb.Cech.tautDiagram

/--
info: 'TopComb.Cech.tautDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautDiagram

#check @TopComb.Cech.tautIso

/--
info: 'TopComb.Cech.tautIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautIso

#check @TopComb.Cech.tautIsoAbs

/--
info: 'TopComb.Cech.tautIsoAbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautIsoAbs

#check @TopComb.Cech.tautSystem_id

/--
info: 'TopComb.Cech.tautSystem_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautSystem_id

#check @TopComb.Cech.tautSystem_union

/--
info: 'TopComb.Cech.tautSystem_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tautSystem_union

#check @TopComb.Cech.toCohomology_restrictMap_eq

/--
info: 'TopComb.Cech.toCohomology_restrictMap_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_restrictMap_eq
