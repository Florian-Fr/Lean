module

import TopComb.EquivariantHomotopy.FamilyCohomology.CohomologyAnnihilators
import TopComb.EquivariantHomotopy.FamilyCohomology.CohomologyRestriction
import TopComb.EquivariantHomotopy.FamilyCohomology.FamilyAnnihilators
import TopComb.EquivariantHomotopy.RationalFamilies.LocalComparison
import TopComb.EquivariantHomotopy.RationalFamilies.LocalSplitting
import TopComb.EquivariantHomotopy.RationalFamilies.RationalBlocks
import TopComb.EquivariantHomotopy.RationalFamilies.RationalHomology

/-! # Axiom audit of the localization of theories with families at prime ideals

Prints the definitions and main results of `EquivariantHomotopy/RationalFamilies/` (localization at
the prime ideals `q(H, 0)` of the Burnside ring) and of `EquivariantHomotopy/FamilyCohomology/`
(cohomology with families), after T. tom Dieck, *Transformation Groups*, Section IV.10, and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/RationalFamilies.lean`.
-/

#check @TopComb.IsLocalBlock
/--
info: 'TopComb.IsLocalBlock' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock

#check @TopComb.IsLocalBlock.bijective_smul
/--
info: 'TopComb.IsLocalBlock.bijective_smul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.bijective_smul

#check @TopComb.IsLocalBlock.smul_eq_zero_of_smul
/--
info: 'TopComb.IsLocalBlock.smul_eq_zero_of_smul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.smul_eq_zero_of_smul

#check @TopComb.IsLocalBlock.isLocalizedModule_mkLinearMap
/--
info: 'TopComb.IsLocalBlock.isLocalizedModule_mkLinearMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.isLocalizedModule_mkLinearMap

#check @TopComb.IsLocalBlock.apply_eq_zero_iff
/--
info: 'TopComb.IsLocalBlock.apply_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.apply_eq_zero_iff

#check @TopComb.IsLocalBlock.apply_smul
/--
info: 'TopComb.IsLocalBlock.apply_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.apply_smul

#check @TopComb.IsLocalBlock.exists_smul_eq
/--
info: 'TopComb.IsLocalBlock.exists_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.exists_smul_eq

#check @TopComb.IsLocalBlock.summandEquiv
/--
info: 'TopComb.IsLocalBlock.summandEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.summandEquiv

#check @TopComb.IsLocalBlock.summandEquiv_apply
/--
info: 'TopComb.IsLocalBlock.summandEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.summandEquiv_apply

#check @TopComb.IsLocalBlock.«section»
/--
info: 'TopComb.IsLocalBlock.section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.«section»

#check @TopComb.IsLocalBlock.apply_section
/--
info: 'TopComb.IsLocalBlock.apply_section'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.apply_section

#check @TopComb.IsLocalBlock.section_apply
/--
info: 'TopComb.IsLocalBlock.section_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocalBlock.section_apply

#check @TopComb.smul_eq_self_of_torsion
/--
info: 'TopComb.smul_eq_self_of_torsion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_self_of_torsion

#check @TopComb.localBlockProductEquiv
/--
info: 'TopComb.localBlockProductEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localBlockProductEquiv

#check @TopComb.coarsen
/--
info: 'TopComb.coarsen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coarsen

#check @TopComb.coarsen_mk
/--
info: 'TopComb.coarsen_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coarsen_mk

#check @TopComb.isLocalizedModule_coarsen
/--
info: 'TopComb.isLocalizedModule_coarsen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalizedModule_coarsen

#check @TopComb.map_coarsen
/--
info: 'TopComb.map_coarsen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_coarsen

#check @TopComb.bijective_coarsen
/--
info: 'TopComb.bijective_coarsen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coarsen

#check @TopComb.MackeyFunctor.Hom.locAt
/--
info: 'TopComb.MackeyFunctor.Hom.locAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt

#check @TopComb.MackeyFunctor.Hom.locAt_mk
/--
info: 'TopComb.MackeyFunctor.Hom.locAt_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt_mk

#check @TopComb.MackeyFunctor.Hom.locAt_pull
/--
info: 'TopComb.MackeyFunctor.Hom.locAt_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt_pull

#check @TopComb.MackeyFunctor.Hom.locAt_push
/--
info: 'TopComb.MackeyFunctor.Hom.locAt_push'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt_push

#check @TopComb.MackeyFunctor.Hom.locAt_square
/--
info: 'TopComb.MackeyFunctor.Hom.locAt_square'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt_square

#check @TopComb.MackeyFunctor.Hom.IsTorsionIso.bijective_locAt
/--
info: 'TopComb.MackeyFunctor.Hom.IsTorsionIso.bijective_locAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.IsTorsionIso.bijective_locAt

#check @TopComb.MackeyFunctor.LocalEquiv
/--
info: 'TopComb.MackeyFunctor.LocalEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv

#check @TopComb.MackeyFunctor.Hom.IsTorsionIso.localEquiv
/--
info: 'TopComb.MackeyFunctor.Hom.IsTorsionIso.localEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.IsTorsionIso.localEquiv

#check @TopComb.MackeyFunctor.LocalEquiv.symm
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.symm

#check @TopComb.MackeyFunctor.LocalEquiv.trans
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.trans'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.trans

#check @TopComb.MackeyFunctor.LocalEquiv.stable
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.stable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.stable

#check @TopComb.MackeyFunctor.LocalEquiv.coe_stable
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.coe_stable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.coe_stable

#check @TopComb.MackeyFunctor.LocalEquiv.ofSpan
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofSpan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofSpan

#check @TopComb.MackeyFunctor.LocalEquiv.ofSpan_apply
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofSpan_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofSpan_apply

#check @TopComb.MackeyFunctor.LocalEquiv.ofCospan
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofCospan'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofCospan

#check @TopComb.MackeyFunctor.LocalEquiv.ofCospan_apply_eq_iff
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofCospan_apply_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofCospan_apply_eq_iff

#check @TopComb.MackeyFunctor.LocalEquiv.ofSpan_naturality
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofSpan_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofSpan_naturality

#check @TopComb.MackeyFunctor.LocalEquiv.ofCospan_naturality
/--
info: 'TopComb.MackeyFunctor.LocalEquiv.ofCospan_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.LocalEquiv.ofCospan_naturality

#check @TopComb.MackeyFunctor.locPull_coarsen
/--
info: 'TopComb.MackeyFunctor.locPull_coarsen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.locPull_coarsen

#check @TopComb.MackeyFunctor.Hom.locAt_coarsen
/--
info: 'TopComb.MackeyFunctor.Hom.locAt_coarsen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.locAt_coarsen

#check @TopComb.MackeyFunctor.stableCoarsen
/--
info: 'TopComb.MackeyFunctor.stableCoarsen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.stableCoarsen

#check @TopComb.MackeyFunctor.coe_stableCoarsen
/--
info: 'TopComb.MackeyFunctor.coe_stableCoarsen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.coe_stableCoarsen

#check @TopComb.MackeyFunctor.localRestrictionEquiv
/--
info: 'TopComb.MackeyFunctor.localRestrictionEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localRestrictionEquiv

#check @TopComb.MackeyFunctor.localRestriction
/--
info: 'TopComb.MackeyFunctor.localRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localRestriction

#check @TopComb.MackeyFunctor.coarsen_localRestriction
/--
info: 'TopComb.MackeyFunctor.coarsen_localRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.coarsen_localRestriction

#check @TopComb.MackeyFunctor.localRestriction_eq_iff
/--
info: 'TopComb.MackeyFunctor.localRestriction_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localRestriction_eq_iff

#check @TopComb.MackeyFunctor.isLocalizedModule_localRestriction
/--
info: 'TopComb.MackeyFunctor.isLocalizedModule_localRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.isLocalizedModule_localRestriction

#check @TopComb.MackeyFunctor.localRestriction_naturality
/--
info: 'TopComb.MackeyFunctor.localRestriction_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localRestriction_naturality

#check @TopComb.MackeyFunctor.localRestrictionProductEquiv
/--
info: 'TopComb.MackeyFunctor.localRestrictionProductEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.localRestrictionProductEquiv

#check @TopComb.BurnsideRing.primeIdeal_zero_eq_iff
/--
info: 'TopComb.BurnsideRing.primeIdeal_zero_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_zero_eq_iff

#check @TopComb.BurnsideRing.rationalSubmonoid
/--
info: 'TopComb.BurnsideRing.rationalSubmonoid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalSubmonoid

#check @TopComb.BurnsideRing.Rational
/--
info: 'TopComb.BurnsideRing.Rational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.Rational

#check @TopComb.BurnsideRing.rationalSubmonoid_le
/--
info: 'TopComb.BurnsideRing.rationalSubmonoid_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalSubmonoid_le

#check @TopComb.BurnsideRing.localizedMark
/--
info: 'TopComb.BurnsideRing.localizedMark'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizedMark

#check @TopComb.BurnsideRing.localizedMark_algebraMap
/--
info: 'TopComb.BurnsideRing.localizedMark_algebraMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizedMark_algebraMap

#check @TopComb.BurnsideRing.ext_localizedMark
/--
info: 'TopComb.BurnsideRing.ext_localizedMark'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ext_localizedMark

#check @TopComb.BurnsideRing.orbitMultiplier
/--
info: 'TopComb.BurnsideRing.orbitMultiplier'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.orbitMultiplier

#check @TopComb.BurnsideRing.mark_orbitMultiplier
/--
info: 'TopComb.BurnsideRing.mark_orbitMultiplier'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_orbitMultiplier

#check @TopComb.BurnsideRing.mark_orbitMultiplier_of_ne
/--
info: 'TopComb.BurnsideRing.mark_orbitMultiplier_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_orbitMultiplier_of_ne

#check @TopComb.BurnsideRing.orbitMultiplier_notMem
/--
info: 'TopComb.BurnsideRing.orbitMultiplier_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.orbitMultiplier_notMem

#check @TopComb.BurnsideRing.rationalBlock
/--
info: 'TopComb.BurnsideRing.rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalBlock

#check @TopComb.BurnsideRing.card_mul_rationalBlock
/--
info: 'TopComb.BurnsideRing.card_mul_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_mul_rationalBlock

#check @TopComb.BurnsideRing.card_mul_localizedMark_rationalBlock
/--
info: 'TopComb.BurnsideRing.card_mul_localizedMark_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_mul_localizedMark_rationalBlock

#check @TopComb.BurnsideRing.localizedMark_rationalBlock
/--
info: 'TopComb.BurnsideRing.localizedMark_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizedMark_rationalBlock

#check @TopComb.BurnsideRing.isIdempotentElem_rationalBlock
/--
info: 'TopComb.BurnsideRing.isIdempotentElem_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIdempotentElem_rationalBlock

#check @TopComb.BurnsideRing.rationalBlock_mul_eq_zero
/--
info: 'TopComb.BurnsideRing.rationalBlock_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalBlock_mul_eq_zero

#check @TopComb.BurnsideRing.sum_rationalBlock
/--
info: 'TopComb.BurnsideRing.sum_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_rationalBlock

#check @TopComb.BurnsideRing.algebraMap_mul_rationalBlock
/--
info: 'TopComb.BurnsideRing.algebraMap_mul_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.algebraMap_mul_rationalBlock

#check @TopComb.BurnsideRing.isLocalBlock_rationalBlock
/--
info: 'TopComb.BurnsideRing.isLocalBlock_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalBlock_rationalBlock

#check @TopComb.BurnsideRing.sdiff_primeFamily_zero_closed
/--
info: 'TopComb.BurnsideRing.sdiff_primeFamily_zero_closed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sdiff_primeFamily_zero_closed

#check @TopComb.BurnsideRing.orbitClass_notMem_zero
/--
info: 'TopComb.BurnsideRing.orbitClass_notMem_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.orbitClass_notMem_zero

#check @TopComb.BurnsideRing.isLocalBlock_blockIdempotent
/--
info: 'TopComb.BurnsideRing.isLocalBlock_blockIdempotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalBlock_blockIdempotent

#check @TopComb.BurnsideRing.exists_mem_primeCompl_mark_eq_zero_zero
/--
info: 'TopComb.BurnsideRing.exists_mem_primeCompl_mark_eq_zero_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mem_primeCompl_mark_eq_zero_zero

#check @TopComb.BurnsideRing.primeIdeal_zero_ne_of_notMem
/--
info: 'TopComb.BurnsideRing.primeIdeal_zero_ne_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.primeIdeal_zero_ne_of_notMem

#check @TopComb.BurnsideRing.classOf_quotObj_mem_zero
/--
info: 'TopComb.BurnsideRing.classOf_quotObj_mem_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classOf_quotObj_mem_zero

#check @TopComb.BurnsideRing.rationalBlock_smul_eq_self
/--
info: 'TopComb.BurnsideRing.rationalBlock_smul_eq_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalBlock_smul_eq_self

#check @TopComb.StableHomologyTheory.rationalBlock_smul_smashObj
/--
info: 'TopComb.StableHomologyTheory.rationalBlock_smul_smashObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalBlock_smul_smashObj

#check @TopComb.StableHomologyTheory.bijective_smul_smashObj_zero
/--
info: 'TopComb.StableHomologyTheory.bijective_smul_smashObj_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_smul_smashObj_zero

#check @TopComb.StableHomologyTheory.isLocalizedModule_smashObj_zero
/--
info: 'TopComb.StableHomologyTheory.isLocalizedModule_smashObj_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isLocalizedModule_smashObj_zero

#check @TopComb.StableHomologyTheory.isTorsionIso_projHom_zero
/--
info: 'TopComb.StableHomologyTheory.isTorsionIso_projHom_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isTorsionIso_projHom_zero

#check @TopComb.StableHomologyTheory.isTorsionIso_toPairHom_zero
/--
info: 'TopComb.StableHomologyTheory.isTorsionIso_toPairHom_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isTorsionIso_toPairHom_zero

#check @TopComb.StableHomologyTheory.isLocalizedModule_smashObj_subconjFamily_zero
/--
info: 'TopComb.StableHomologyTheory.isLocalizedModule_smashObj_subconjFamily_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isLocalizedModule_smashObj_subconjFamily_zero

#check @TopComb.StableHomologyTheory.rationalFamilyEquiv
/--
info: 'TopComb.StableHomologyTheory.rationalFamilyEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalFamilyEquiv

#check @TopComb.StableHomologyTheory.rationalRestriction
/--
info: 'TopComb.StableHomologyTheory.rationalRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalRestriction

#check @TopComb.StableHomologyTheory.isLocalizedModule_rationalRestriction
/--
info: 'TopComb.StableHomologyTheory.isLocalizedModule_rationalRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isLocalizedModule_rationalRestriction

#check @TopComb.StableHomologyTheory.rationalFamilyEquiv_apply
/--
info: 'TopComb.StableHomologyTheory.rationalFamilyEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalFamilyEquiv_apply

#check @TopComb.StableHomologyTheory.rationalRestriction_apply
/--
info: 'TopComb.StableHomologyTheory.rationalRestriction_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalRestriction_apply

#check @TopComb.StableHomologyTheory.rationalRestriction_naturality
/--
info: 'TopComb.StableHomologyTheory.rationalRestriction_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalRestriction_naturality

#check @TopComb.StableHomologyTheory.rationalRestriction_line
/--
info: 'TopComb.StableHomologyTheory.rationalRestriction_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalRestriction_line

#check @TopComb.StableHomologyTheory.rationalRestrictionProductEquiv
/--
info: 'TopComb.StableHomologyTheory.rationalRestrictionProductEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.rationalRestrictionProductEquiv

#check @TopComb.StableCohomologyTheory.IsAdditive
/--
info: 'TopComb.StableCohomologyTheory.IsAdditive'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAdditive

#check @TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo
/--
info: 'TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo

#check @TopComb.StableCohomologyTheory.cohomologyMap
/--
info: 'TopComb.StableCohomologyTheory.cohomologyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyMap

#check @TopComb.StableCohomologyTheory.cohomologyLine
/--
info: 'TopComb.StableCohomologyTheory.cohomologyLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyLine

#check @TopComb.StableCohomologyTheory.bijective_cohomologyLine
/--
info: 'TopComb.StableCohomologyTheory.bijective_cohomologyLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_cohomologyLine

#check @TopComb.StableCohomologyTheory.cohomologyMap_congr
/--
info: 'TopComb.StableCohomologyTheory.cohomologyMap_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyMap_congr

#check @TopComb.StableCohomologyTheory.cohomologyMap_comp
/--
info: 'TopComb.StableCohomologyTheory.cohomologyMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyMap_comp

#check @TopComb.StableCohomologyTheory.cohomologyMap_id
/--
info: 'TopComb.StableCohomologyTheory.cohomologyMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyMap_id

#check @TopComb.StableCohomologyTheory.cohomologyMap_square
/--
info: 'TopComb.StableCohomologyTheory.cohomologyMap_square'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyMap_square

#check @TopComb.StableCohomologyTheory.cohomologyLine_naturality
/--
info: 'TopComb.StableCohomologyTheory.cohomologyLine_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyLine_naturality

#check @TopComb.MackeyFunctor.Hom.app_smul
/--
info: 'TopComb.MackeyFunctor.Hom.app_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.app_smul

#check @TopComb.StableCohomologyTheory.IsAnnihilated
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated

#check @TopComb.StableCohomologyTheory.IsQuasiIdempotent
/--
info: 'TopComb.StableCohomologyTheory.IsQuasiIdempotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsQuasiIdempotent

#check @TopComb.StableCohomologyTheory.IsQuasiIdempotent.smul_eq_zero
/--
info: 'TopComb.StableCohomologyTheory.IsQuasiIdempotent.smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsQuasiIdempotent.smul_eq_zero

#check @TopComb.StableCohomologyTheory.IsQuasiIdempotent.pow_smul_eq_zero
/--
info: 'TopComb.StableCohomologyTheory.IsQuasiIdempotent.pow_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsQuasiIdempotent.pow_smul_eq_zero

#check @TopComb.StableCohomologyTheory.IsAnnihilated.of_exact
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.of_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.of_exact

#check @TopComb.StableCohomologyTheory.exact_cohomologyMap_inclCone
/--
info: 'TopComb.StableCohomologyTheory.exact_cohomologyMap_inclCone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_cohomologyMap_inclCone

#check @TopComb.StableCohomologyTheory.exact_cohomologyMap_collapseCone
/--
info: 'TopComb.StableCohomologyTheory.exact_cohomologyMap_collapseCone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_cohomologyMap_collapseCone

#check @TopComb.StableCohomologyTheory.exact_cohomologyMap_lineMap
/--
info: 'TopComb.StableCohomologyTheory.exact_cohomologyMap_lineMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exact_cohomologyMap_lineMap

#check @TopComb.StableCohomologyTheory.IsAnnihilated.of_retract
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.of_retract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.of_retract

#check @TopComb.StableCohomologyTheory.IsAnnihilated.line
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.line

#check @TopComb.StableCohomologyTheory.IsAnnihilated.cone
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.cone

#check @TopComb.StableCohomologyTheory.IsAdditive.sigma_ext
/--
info: 'TopComb.StableCohomologyTheory.IsAdditive.sigma_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAdditive.sigma_ext

#check @TopComb.StableCohomologyTheory.IsAnnihilated.sigma
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.sigma'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.sigma

#check @TopComb.StableCohomologyTheory.IsAnnihilated.half_of_retract
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.half_of_retract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.half_of_retract

#check @TopComb.StableCohomologyTheory.IsAnnihilated.slabSum
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.slabSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.slabSum

#check @TopComb.StableCohomologyTheory.IsAnnihilated.of_slabs
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.of_slabs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.of_slabs

#check @TopComb.StableCohomologyTheory.IsAnnihilated.of_finite_functions
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.of_finite_functions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.of_finite_functions

#check @TopComb.StableCohomologyTheory.IsAnnihilated.of_isFamilyNumerable
/--
info: 'TopComb.StableCohomologyTheory.IsAnnihilated.of_isFamilyNumerable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.IsAnnihilated.of_isFamilyNumerable

#check @TopComb.StableCohomologyTheory.cohomology_eq_zero_of_fiberContractible
/--
info: 'TopComb.StableCohomologyTheory.cohomology_eq_zero_of_fiberContractible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomology_eq_zero_of_fiberContractible

#check @TopComb.StableCohomologyTheory.isAnnihilated_smashObj
/--
info: 'TopComb.StableCohomologyTheory.isAnnihilated_smashObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isAnnihilated_smashObj

#check @TopComb.StableCohomologyTheory.isAnnihilated_halfObj
/--
info: 'TopComb.StableCohomologyTheory.isAnnihilated_halfObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isAnnihilated_halfObj

#check @TopComb.StableCohomologyTheory.isTorsionIso_cohomologyMap_of_cone
/--
info: 'TopComb.StableCohomologyTheory.isTorsionIso_cohomologyMap_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isTorsionIso_cohomologyMap_of_cone

#check @TopComb.StableCohomologyTheory.isTorsionIso_cohomologyProjection
/--
info: 'TopComb.StableCohomologyTheory.isTorsionIso_cohomologyProjection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isTorsionIso_cohomologyProjection

#check @TopComb.StableCohomologyTheory.isTorsionIso_cohomologyRelativeMap
/--
info: 'TopComb.StableCohomologyTheory.isTorsionIso_cohomologyRelativeMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isTorsionIso_cohomologyRelativeMap

#check @TopComb.StableCohomologyTheory.bijective_cohomologyProjection
/--
info: 'TopComb.StableCohomologyTheory.bijective_cohomologyProjection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_cohomologyProjection

#check @TopComb.BurnsideRing.IsPrimeBlock
/--
info: 'TopComb.BurnsideRing.IsPrimeBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPrimeBlock

#check @TopComb.BurnsideRing.isPrimeBlock_rationalBlock
/--
info: 'TopComb.BurnsideRing.isPrimeBlock_rationalBlock'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPrimeBlock_rationalBlock

#check @TopComb.BurnsideRing.isPrimeBlock_blockIdempotent
/--
info: 'TopComb.BurnsideRing.isPrimeBlock_blockIdempotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isPrimeBlock_blockIdempotent

#check @TopComb.MackeyFunctor.Hom.inverse
/--
info: 'TopComb.MackeyFunctor.Hom.inverse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.inverse

#check @TopComb.MackeyFunctor.Hom.app_inverse
/--
info: 'TopComb.MackeyFunctor.Hom.app_inverse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.Hom.app_inverse

#check @TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo.isQuasiIdempotent
/--
info: 'TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo.isQuasiIdempotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.HasNoTorsionPrimeTo.isQuasiIdempotent

#check @TopComb.StableCohomologyTheory.bijective_map_op_fold
/--
info: 'TopComb.StableCohomologyTheory.bijective_map_op_fold'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_map_op_fold

#check @TopComb.BurnsideRing.IsPrimeBlock.smul_eq_self
/--
info: 'TopComb.BurnsideRing.IsPrimeBlock.smul_eq_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsPrimeBlock.smul_eq_self

#check @TopComb.StableCohomologyTheory.block_smul_cohomology_smashObj
/--
info: 'TopComb.StableCohomologyTheory.block_smul_cohomology_smashObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.block_smul_cohomology_smashObj

#check @TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_smashObj
/--
info: 'TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_smashObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_smashObj

#check @TopComb.StableCohomologyTheory.bijective_cohomologyProjection_quotObj
/--
info: 'TopComb.StableCohomologyTheory.bijective_cohomologyProjection_quotObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.bijective_cohomologyProjection_quotObj

#check @TopComb.StableCohomologyTheory.cohomologyPassage
/--
info: 'TopComb.StableCohomologyTheory.cohomologyPassage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyPassage

#check @TopComb.StableCohomologyTheory.projection_cohomologyPassage
/--
info: 'TopComb.StableCohomologyTheory.projection_cohomologyPassage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.projection_cohomologyPassage

#check @TopComb.StableCohomologyTheory.locAt_projection_cohomologyPassage
/--
info: 'TopComb.StableCohomologyTheory.locAt_projection_cohomologyPassage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.locAt_projection_cohomologyPassage

#check @TopComb.StableCohomologyTheory.isTorsionIso_cohomology_projHom
/--
info: 'TopComb.StableCohomologyTheory.isTorsionIso_cohomology_projHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isTorsionIso_cohomology_projHom

#check @TopComb.StableCohomologyTheory.isTorsionIso_cohomology_toPairHom
/--
info: 'TopComb.StableCohomologyTheory.isTorsionIso_cohomology_toPairHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isTorsionIso_cohomology_toPairHom

#check @TopComb.StableCohomologyTheory.block_smul_cohomology_subconjFamily
/--
info: 'TopComb.StableCohomologyTheory.block_smul_cohomology_subconjFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.block_smul_cohomology_subconjFamily

#check @TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_subconjFamily
/--
info: 'TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_subconjFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isLocalizedModule_cohomology_subconjFamily

#check @TopComb.StableCohomologyTheory.cohomologyFamilyEquiv
/--
info: 'TopComb.StableCohomologyTheory.cohomologyFamilyEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyFamilyEquiv

#check @TopComb.StableCohomologyTheory.cohomologyRestriction
/--
info: 'TopComb.StableCohomologyTheory.cohomologyRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyRestriction

#check @TopComb.StableCohomologyTheory.isLocalizedModule_cohomologyRestriction
/--
info: 'TopComb.StableCohomologyTheory.isLocalizedModule_cohomologyRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isLocalizedModule_cohomologyRestriction

#check @TopComb.StableCohomologyTheory.locAt_cohomologyRestriction
/--
info: 'TopComb.StableCohomologyTheory.locAt_cohomologyRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.locAt_cohomologyRestriction

#check @TopComb.StableCohomologyTheory.injective_map_cohomologyPassage
/--
info: 'TopComb.StableCohomologyTheory.injective_map_cohomologyPassage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.injective_map_cohomologyPassage

#check @TopComb.StableCohomologyTheory.cohomologyPassage_restriction
/--
info: 'TopComb.StableCohomologyTheory.cohomologyPassage_restriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyPassage_restriction

#check @TopComb.StableCohomologyTheory.cohomologyRestriction_naturality
/--
info: 'TopComb.StableCohomologyTheory.cohomologyRestriction_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyRestriction_naturality

#check @TopComb.StableCohomologyTheory.cohomologyDesuspension
/--
info: 'TopComb.StableCohomologyTheory.cohomologyDesuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyDesuspension

#check @TopComb.StableCohomologyTheory.cohomologySmashDesuspension
/--
info: 'TopComb.StableCohomologyTheory.cohomologySmashDesuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologySmashDesuspension

#check @TopComb.StableCohomologyTheory.cohomologyDesuspension_naturality
/--
info: 'TopComb.StableCohomologyTheory.cohomologyDesuspension_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyDesuspension_naturality

#check @TopComb.StableCohomologyTheory.cohomologyRestriction_line
/--
info: 'TopComb.StableCohomologyTheory.cohomologyRestriction_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyRestriction_line

#check @TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv
/--
info: 'TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv

#check @TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv_apply
/--
info: 'TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomologyRestrictionProductEquiv_apply
