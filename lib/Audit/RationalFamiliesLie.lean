module

import TopComb.EquivariantHomotopy.RationalFamiliesLie.CohomologyTransfers
import TopComb.EquivariantHomotopy.RationalFamiliesLie.CohomologyTransformations
import TopComb.EquivariantHomotopy.RationalFamiliesLie.LocalizedTheory
import TopComb.EquivariantHomotopy.RationalFamiliesLie.NumerableInduction
import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitElements
import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitTransfers
import TopComb.EquivariantHomotopy.RationalFamiliesLie.PrintedConditions
import TopComb.EquivariantHomotopy.RationalFamiliesLie.SeparatingElements
import TopComb.EquivariantHomotopy.RationalFamiliesLie.TorsionTransformations

/-! Localization of homology and cohomology with families for theories with transfers and compact Lie
groups; tom Dieck, *Transformation Groups*, IV.(10.1)–(10.3), pp. 285–287. Each `#print axioms` is
guarded to list only axioms among Lean's three standard axioms. -/

#check @TopComb.GCohomologyTheory.OrbitTransfers
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers

#check @TopComb.GCohomologyTheory.OrbitTransfers.IsRestrictionCompatible
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.IsRestrictionCompatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.IsRestrictionCompatible

#check @TopComb.GCohomologyTheory.OrbitTransfers.smulHom
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.smulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.smulHom

#check @TopComb.GCohomologyTheory.OrbitTransfers.smulHom_app
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.smulHom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.smulHom_app

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_intCast
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_intCast

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_mul
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_mul

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_sub
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_sub

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_act_of_mul_self
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_act_of_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_act_of_mul_self

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_orbitProd_eq_zero
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_orbitProd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_orbitProd_eq_zero

#check @TopComb.GCohomologyTheory.subsingleton_orbitProd_of_isFamilyPair
/--
info: 'TopComb.GCohomologyTheory.subsingleton_orbitProd_of_isFamilyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.subsingleton_orbitProd_of_isFamilyPair

#check @TopComb.GCohomologyTheory.OrbitTransfers.act_prodPair_eq_zero
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.act_prodPair_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.act_prodPair_eq_zero

#check @TopComb.GCohomologyTheory.OrbitTransfers.exists_separating_eq
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.exists_separating_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.exists_separating_eq

#check @TopComb.GCohomologyTheory.OrbitTransfers.bijective_localize_act
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.bijective_localize_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.bijective_localize_act

#check @TopComb.GCohomologyTheory.OrbitTransfers.module
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.module

#check @TopComb.GCohomologyTheory.OrbitTransfers.bijective_localizedToLocalized
/--
info: 'TopComb.GCohomologyTheory.OrbitTransfers.bijective_localizedToLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.OrbitTransfers.bijective_localizedToLocalized

#check @TopComb.GTopPair.sigmaSubTo
/--
info: 'TopComb.GTopPair.sigmaSubTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.sigmaSubTo

#check @TopComb.GTopPair.sigmaSubFrom
/--
info: 'TopComb.GTopPair.sigmaSubFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.sigmaSubFrom

#check @TopComb.GTopPair.prodSigmaTo
/--
info: 'TopComb.GTopPair.prodSigmaTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodSigmaTo

#check @TopComb.GTopPair.prodSigmaFrom
/--
info: 'TopComb.GTopPair.prodSigmaFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodSigmaFrom

#check @TopComb.GCohomologyTheory.exact_d_map
/--
info: 'TopComb.GCohomologyTheory.exact_d_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.exact_d_map

#check @TopComb.GCohomologyTheory.exact_map_map
/--
info: 'TopComb.GCohomologyTheory.exact_map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.exact_map_map

#check @TopComb.GCohomologyTheory.exact_map_d
/--
info: 'TopComb.GCohomologyTheory.exact_map_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.exact_map_d

#check @TopComb.GCohomologyTheory.map_map_of_gHomotopic
/--
info: 'TopComb.GCohomologyTheory.map_map_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.map_map_of_gHomotopic

#check @TopComb.GCohomologyTheory.IsAdditive
/--
info: 'TopComb.GCohomologyTheory.IsAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.IsAdditive

#check @TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_pair
/--
info: 'TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_pair

#check @TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_prodPair
/--
info: 'TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.IsAdditive.eq_zero_of_prodPair

#check @TopComb.GCohomologyTheory.Hom
/--
info: 'TopComb.GCohomologyTheory.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom

#check @TopComb.GCohomologyTheory.Hom.app_map
/--
info: 'TopComb.GCohomologyTheory.Hom.app_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.app_map

#check @TopComb.GCohomologyTheory.Hom.dual
/--
info: 'TopComb.GCohomologyTheory.Hom.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.dual

#check @TopComb.GCohomologyTheory.Hom.dual_app
/--
info: 'TopComb.GCohomologyTheory.Hom.dual_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.dual_app

#check @TopComb.GCohomologyTheory.Hom.VanishesOn
/--
info: 'TopComb.GCohomologyTheory.Hom.VanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.VanishesOn

#check @TopComb.GCohomologyTheory.Hom.VanishesOn.dual
/--
info: 'TopComb.GCohomologyTheory.Hom.VanishesOn.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.VanishesOn.dual

#check @TopComb.GCohomologyTheory.Hom.VanishesOn.of_retract
/--
info: 'TopComb.GCohomologyTheory.Hom.VanishesOn.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.VanishesOn.of_retract

#check @TopComb.GCohomologyTheory.Hom.VanishesOn.pair
/--
info: 'TopComb.GCohomologyTheory.Hom.VanishesOn.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.VanishesOn.pair

#check @TopComb.GCohomologyTheory.Hom.isNumerablyLocal_vanishesOn
/--
info: 'TopComb.GCohomologyTheory.Hom.isNumerablyLocal_vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.Hom.isNumerablyLocal_vanishesOn

#check @TopComb.notDvdSubmonoid
/--
info: 'TopComb.notDvdSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notDvdSubmonoid

#check @TopComb.mem_notDvdSubmonoid
/--
info: 'TopComb.mem_notDvdSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_notDvdSubmonoid

#check @TopComb.neg_mem_notDvdSubmonoid
/--
info: 'TopComb.neg_mem_notDvdSubmonoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_mem_notDvdSubmonoid

#check @TopComb.localizeHom
/--
info: 'TopComb.localizeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizeHom

#check @TopComb.localizeHom_mk
/--
info: 'TopComb.localizeHom_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizeHom_mk

#check @TopComb.localizeHom_id
/--
info: 'TopComb.localizeHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizeHom_id

#check @TopComb.localizeHom_comp
/--
info: 'TopComb.localizeHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizeHom_comp

#check @TopComb.localizeHom_square
/--
info: 'TopComb.localizeHom_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizeHom_square

#check @TopComb.exact_localizeHom
/--
info: 'TopComb.exact_localizeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_localizeHom

#check @TopComb.bijective_localizeHom
/--
info: 'TopComb.bijective_localizeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_localizeHom

#check @TopComb.bijective_localizeHom_of_torsion
/--
info: 'TopComb.bijective_localizeHom_of_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_localizeHom_of_torsion

#check @TopComb.DividesUpToTorsion
/--
info: 'TopComb.DividesUpToTorsion' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DividesUpToTorsion

#check @TopComb.localizedToLocalized
/--
info: 'TopComb.localizedToLocalized' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedToLocalized

#check @TopComb.localizedToLocalized_mk
/--
info: 'TopComb.localizedToLocalized_mk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedToLocalized_mk

#check @TopComb.bijective_localizedToLocalized
/--
info: 'TopComb.bijective_localizedToLocalized' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_localizedToLocalized

#check @TopComb.GHomologyTheory.localize
/--
info: 'TopComb.GHomologyTheory.localize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.localize

#check @TopComb.GHomologyTheory.Hom.localize
/--
info: 'TopComb.GHomologyTheory.Hom.localize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.localize

#check @TopComb.GHomologyTheory.Hom.localize_app_mk
/--
info: 'TopComb.GHomologyTheory.Hom.localize_app_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.localize_app_mk

#check @TopComb.IsNumerablyLocal
/--
info: 'TopComb.IsNumerablyLocal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNumerablyLocal

#check @TopComb.IsPropOver
/--
info: 'TopComb.IsPropOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPropOver

#check @TopComb.IsPropOver.of_map
/--
info: 'TopComb.IsPropOver.of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPropOver.of_map

#check @TopComb.IsPropOver.mono
/--
info: 'TopComb.IsPropOver.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPropOver.mono

#check @TopComb.isPropOver_of_open_cover_two
/--
info: 'TopComb.isPropOver_of_open_cover_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_of_open_cover_two

#check @TopComb.isPropOver_of_disjoint_union
/--
info: 'TopComb.isPropOver_of_disjoint_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_of_disjoint_union

#check @TopComb.isPropOver_iSup_of_disjoint
/--
info: 'TopComb.isPropOver_iSup_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_iSup_of_disjoint

#check @TopComb.isPropOver_sup
/--
info: 'TopComb.isPropOver_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_sup

#check @TopComb.isPropOver_bot
/--
info: 'TopComb.isPropOver_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_bot

#check @TopComb.isPropOver_iSup_lt
/--
info: 'TopComb.isPropOver_iSup_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_iSup_lt

#check @TopComb.isPropOver_of_exhaustion
/--
info: 'TopComb.isPropOver_of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_of_exhaustion

#check @TopComb.isPropOver_of_nat_partition
/--
info: 'TopComb.isPropOver_of_nat_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_of_nat_partition

#check @TopComb.isPropOver_of_isFamilyNumerable
/--
info: 'TopComb.isPropOver_of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPropOver_of_isFamilyNumerable

#check @TopComb.cosetMap
/--
info: 'TopComb.cosetMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetMap

#check @TopComb.cosetMap_mk
/--
info: 'TopComb.cosetMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetMap_mk

#check @TopComb.LieBurnsideRing.resSubgroup
/--
info: 'TopComb.LieBurnsideRing.resSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.resSubgroup

#check @TopComb.continuous_inclusion_subgroup
/--
info: 'TopComb.continuous_inclusion_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_inclusion_subgroup

#check @TopComb.LieBurnsideRing.resOfLE
/--
info: 'TopComb.LieBurnsideRing.resOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.resOfLE

#check @TopComb.LieBurnsideRing.mark_resSubgroup
/--
info: 'TopComb.LieBurnsideRing.mark_resSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_resSubgroup

#check @TopComb.LieBurnsideRing.mark_top_resSubgroup
/--
info: 'TopComb.LieBurnsideRing.mark_top_resSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_top_resSubgroup

#check @TopComb.LieBurnsideRing.resOfLE_resSubgroup
/--
info: 'TopComb.LieBurnsideRing.resOfLE_resSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.resOfLE_resSubgroup

#check @TopComb.LieBurnsideRing.orbitIn
/--
info: 'TopComb.LieBurnsideRing.orbitIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbitIn

#check @TopComb.LieBurnsideRing.mem_closure_orbitIn
/--
info: 'TopComb.LieBurnsideRing.mem_closure_orbitIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_closure_orbitIn

#check @TopComb.LieBurnsideRing.intCast_mem_primeCompl
/--
info: 'TopComb.LieBurnsideRing.intCast_mem_primeCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.intCast_mem_primeCompl

#check @TopComb.GTopPair.orbitProd
/--
info: 'TopComb.GTopPair.orbitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitProd

#check @TopComb.GTopPair.orbitProdMap
/--
info: 'TopComb.GTopPair.orbitProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.orbitProdMap

#check @TopComb.GHomologyTheory.OrbitTransfers
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers

#check @TopComb.GHomologyTheory.OrbitTransfers.IsRestrictionCompatible
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.IsRestrictionCompatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.IsRestrictionCompatible

#check @TopComb.GHomologyTheory.OrbitTransfers.smulHom
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.smulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.smulHom

#check @TopComb.GHomologyTheory.OrbitTransfers.smulHom_app
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.smulHom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.smulHom_app

#check @TopComb.GHomologyTheory.OrbitTransfers.act_intCast
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.act_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.act_intCast

#check @TopComb.GHomologyTheory.OrbitTransfers.act_mul
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.act_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.act_mul

#check @TopComb.GHomologyTheory.OrbitTransfers.act_sub
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.act_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.act_sub

#check @TopComb.GHomologyTheory.OrbitTransfers.orbitAct_zero
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.orbitAct_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.orbitAct_zero

#check @TopComb.GHomologyTheory.OrbitTransfers.orbitAct_add
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.orbitAct_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.orbitAct_add

#check @TopComb.GHomologyTheory.OrbitTransfers.orbitAct_neg
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.orbitAct_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.orbitAct_neg

#check @TopComb.GHomologyTheory.OrbitTransfers.isQuasiIdempotent_smulHom
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.isQuasiIdempotent_smulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.isQuasiIdempotent_smulHom

#check @TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_orbitProd
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_orbitProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_orbitProd

#check @TopComb.GHomologyTheory.subsingleton_orbitProd_of_isFamilyPair
/--
info: 'TopComb.GHomologyTheory.subsingleton_orbitProd_of_isFamilyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_orbitProd_of_isFamilyPair

#check @TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_prodPair
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.isTorsionOn_prodPair

#check @TopComb.GHomologyTheory.OrbitTransfers.exists_separating_torsion
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.exists_separating_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.exists_separating_torsion

#check @TopComb.GHomologyTheory.OrbitTransfers.isIsoOn_localize_smulHom
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.isIsoOn_localize_smulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.isIsoOn_localize_smulHom

#check @TopComb.GHomologyTheory.OrbitTransfers.module
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.module

#check @TopComb.GHomologyTheory.OrbitTransfers.bijective_localizedToLocalized
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.bijective_localizedToLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.bijective_localizedToLocalized

#check @TopComb.isEmpty_fixedPoints_top_quotient
/--
info: 'TopComb.isEmpty_fixedPoints_top_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_fixedPoints_top_quotient

#check @TopComb.fixedEulerChar_eq_zero_of_isEmpty
/--
info: 'TopComb.fixedEulerChar_eq_zero_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_eq_zero_of_isEmpty

#check @TopComb.LieBurnsideRing.mark_top_orbit_of_ne
/--
info: 'TopComb.LieBurnsideRing.mark_top_orbit_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_top_orbit_of_ne

#check @TopComb.LieBurnsideRing.mark_top_orbitIn_of_ne
/--
info: 'TopComb.LieBurnsideRing.mark_top_orbitIn_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_top_orbitIn_of_ne

#check @TopComb.LieBurnsideRing.orbitIn_self
/--
info: 'TopComb.LieBurnsideRing.orbitIn_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbitIn_self

#check @TopComb.LieBurnsideRing.resOfLE_refl
/--
info: 'TopComb.LieBurnsideRing.resOfLE_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.resOfLE_refl

#check @TopComb.GHomologyTheory.topMarkAct
/--
info: 'TopComb.GHomologyTheory.topMarkAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.topMarkAct

#check @TopComb.GHomologyTheory.topMarkAct_apply
/--
info: 'TopComb.GHomologyTheory.topMarkAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.topMarkAct_apply

#check @TopComb.GHomologyTheory.OrbitTransfers.ofTopMark
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.ofTopMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.ofTopMark

#check @TopComb.GHomologyTheory.OrbitTransfers.ofTopMark_act_orbitProd_top
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.ofTopMark_act_orbitProd_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.ofTopMark_act_orbitProd_top

#check @TopComb.GHomologyTheory.OrbitTransfers.isRestrictionCompatible_ofTopMark
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.isRestrictionCompatible_ofTopMark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.isRestrictionCompatible_ofTopMark

#check @TopComb.GHomologyTheory.OrbitTransfers.not_isIsoOn_of_act_eq_zero
/--
info: 'TopComb.GHomologyTheory.OrbitTransfers.not_isIsoOn_of_act_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.OrbitTransfers.not_isIsoOn_of_act_eq_zero

#check @TopComb.surjective_map_fixedPointHomology_zero
/--
info: 'TopComb.surjective_map_fixedPointHomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_map_fixedPointHomology_zero

#check @TopComb.GHomologyTheory.exists_orbitTransfers_not_isIsoOn
/--
info: 'TopComb.GHomologyTheory.exists_orbitTransfers_not_isIsoOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exists_orbitTransfers_not_isIsoOn

#check @TopComb.dvd_prod_sub_prod_sub
/--
info: 'TopComb.dvd_prod_sub_prod_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dvd_prod_sub_prod_sub

#check @TopComb.not_dvd_prod_int
/--
info: 'TopComb.not_dvd_prod_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_dvd_prod_int

#check @TopComb.LieBurnsideRing.finite_range_mark
/--
info: 'TopComb.LieBurnsideRing.finite_range_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finite_range_mark

#check @TopComb.LieBurnsideRing.exists_separating
/--
info: 'TopComb.LieBurnsideRing.exists_separating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_separating

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn

#check @TopComb.GHomologyTheory.Hom.IsQuasiIdempotent
/--
info: 'TopComb.GHomologyTheory.Hom.IsQuasiIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsQuasiIdempotent

#check @TopComb.GHomologyTheory.Hom.IsQuasiIdempotent.isTorsionOn
/--
info: 'TopComb.GHomologyTheory.Hom.IsQuasiIdempotent.isTorsionOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsQuasiIdempotent.isTorsionOn

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.of_retract
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.of_retract

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.of_surjective
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.of_surjective

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_pair
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_pair

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_space
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_space

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_of_isOpen_union
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_of_isOpen_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.comp_of_isOpen_union

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.pair
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.pair

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.space
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.space

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isOpen_union
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isOpen_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isOpen_union

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.sigma
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.sigma

#check @TopComb.GHomologyTheory.Hom.isNumerablyLocal_isTorsionOn
/--
info: 'TopComb.GHomologyTheory.Hom.isNumerablyLocal_isTorsionOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isNumerablyLocal_isTorsionOn

#check @TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isFamilyNumerable
/--
info: 'TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsTorsionOn.of_isFamilyNumerable
