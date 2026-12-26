module

import TopComb.MomentAngleTor.Overview

/-! Moment-angle complexes and Tor: the cohomology ring and the Koszul algebra of the face ring.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.MomentAngleTor.FaceKoszul
/--
info: 'TopComb.MomentAngleTor.FaceKoszul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.FaceKoszul

#check @TopComb.MomentAngleTor.faceKoszulDG
/--
info: 'TopComb.MomentAngleTor.faceKoszulDG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceKoszulDG

#check @TopComb.MomentAngleTor.faceKoszulDG_d_koszulU
/--
info: 'TopComb.MomentAngleTor.faceKoszulDG_d_koszulU' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceKoszulDG_d_koszulU

#check @TopComb.MomentAngleTor.ext_mul_comm
/--
info: 'TopComb.MomentAngleTor.ext_mul_comm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.ext_mul_comm

#check @TopComb.MomentAngleTor.koszulPart
/--
info: 'TopComb.MomentAngleTor.koszulPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulPart

#check @TopComb.MomentAngleTor.monomialDegree
/--
info: 'TopComb.MomentAngleTor.monomialDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.monomialDegree

#check @TopComb.MomentAngleTor.fullExp
/--
info: 'TopComb.MomentAngleTor.fullExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.fullExp

#check @TopComb.MomentAngleTor.exteriorDegree
/--
info: 'TopComb.MomentAngleTor.exteriorDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exteriorDegree

#check @TopComb.MomentAngleTor.mul_mem_koszulPart
/--
info: 'TopComb.MomentAngleTor.mul_mem_koszulPart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.mul_mem_koszulPart

#check @TopComb.MomentAngleTor.isInternal_koszulPart
/--
info: 'TopComb.MomentAngleTor.isInternal_koszulPart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.isInternal_koszulPart

#check @TopComb.MomentAngleTor.torEquivKoszulPart
/--
info: 'TopComb.MomentAngleTor.torEquivKoszulPart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.torEquivKoszulPart

#check @TopComb.MomentAngleTor.faceModelDG
/--
info: 'TopComb.MomentAngleTor.faceModelDG' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceModelDG

#check @TopComb.MomentAngleTor.ker_faceReduction
/--
info: 'TopComb.MomentAngleTor.ker_faceReduction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.ker_faceReduction

#check @TopComb.MomentAngleTor.faceReductionEquiv
/--
info: 'TopComb.MomentAngleTor.faceReductionEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceReductionEquiv

#check @TopComb.MomentAngleTor.koszulCohomologyEquiv
/--
info: 'TopComb.MomentAngleTor.koszulCohomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulCohomologyEquiv

#check @TopComb.MomentAngleTor.map_koszulPart_degree
/--
info: 'TopComb.MomentAngleTor.map_koszulPart_degree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.map_koszulPart_degree

#check @TopComb.MomentAngleTor.map_koszulPart_multidegree
/--
info: 'TopComb.MomentAngleTor.map_koszulPart_multidegree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.map_koszulPart_multidegree

#check @TopComb.MomentAngleTor.faceModelCohomologyEquiv
/--
info: 'TopComb.MomentAngleTor.faceModelCohomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceModelCohomologyEquiv

#check @TopComb.MomentAngleTor.koszulStrandClass
/--
info: 'TopComb.MomentAngleTor.koszulStrandClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandClass

#check @TopComb.MomentAngleTor.koszulStrandClass_eq_cls
/--
info: 'TopComb.MomentAngleTor.koszulStrandClass_eq_cls' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandClass_eq_cls

#check @TopComb.MomentAngleTor.koszulStrandEquiv
/--
info: 'TopComb.MomentAngleTor.koszulStrandEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandEquiv

#check @TopComb.MomentAngleTor.koszulPart_fullExp_eq_bot
/--
info: 'TopComb.MomentAngleTor.koszulPart_fullExp_eq_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulPart_fullExp_eq_bot

#check @TopComb.MomentAngleTor.torEquivStrandSum
/--
info: 'TopComb.MomentAngleTor.torEquivStrandSum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.torEquivStrandSum

#check @TopComb.MomentAngleTor.koszulStrandClass_mul
/--
info: 'TopComb.MomentAngleTor.koszulStrandClass_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandClass_mul

#check @TopComb.MomentAngleTor.joinCochain
/--
info: 'TopComb.MomentAngleTor.joinCochain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.joinCochain

#check @TopComb.MomentAngleTor.joinSign
/--
info: 'TopComb.MomentAngleTor.joinSign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.joinSign

#check @TopComb.MomentAngleTor.strandClass_mul
/--
info: 'TopComb.MomentAngleTor.strandClass_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandClass_mul

#check @TopComb.MomentAngleTor.koszulStrandClass_mul_of_not_disjoint
/--
info: 'TopComb.MomentAngleTor.koszulStrandClass_mul_of_not_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandClass_mul_of_not_disjoint

#check @TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff
/--
info: 'TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff

#check @TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff_join
/--
info: 'TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff_join' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.forall_tor_mul_eq_zero_iff_join

#check @TopComb.MomentAngleTor.exists_tor_mul_ne_zero_polygon
/--
info: 'TopComb.MomentAngleTor.exists_tor_mul_ne_zero_polygon' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_tor_mul_ne_zero_polygon

#check @TopComb.MomentAngleTor.openPart
/--
info: 'TopComb.MomentAngleTor.openPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.openPart

#check @TopComb.MomentAngleTor.puncturedClass
/--
info: 'TopComb.MomentAngleTor.puncturedClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.puncturedClass

#check @TopComb.MomentAngleTor.exists_eq_add_cup_coordClass
/--
info: 'TopComb.MomentAngleTor.exists_eq_add_cup_coordClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_eq_add_cup_coordClass

#check @TopComb.MomentAngleTor.eq_zero_of_add_cup_coordClass_eq_zero
/--
info: 'TopComb.MomentAngleTor.eq_zero_of_add_cup_coordClass_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.eq_zero_of_add_cup_coordClass_eq_zero

#check @TopComb.MomentAngleTor.bijective_cohomologyMap_openPartIncl_zero
/--
info: 'TopComb.MomentAngleTor.bijective_cohomologyMap_openPartIncl_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.bijective_cohomologyMap_openPartIncl_zero

#check @TopComb.MomentAngleTor.cohClass
/--
info: 'TopComb.MomentAngleTor.cohClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cohClass

#check @TopComb.MomentAngleTor.cohClass_mul
/--
info: 'TopComb.MomentAngleTor.cohClass_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cohClass_mul

#check @TopComb.MomentAngleTor.exists_cohClass_eq
/--
info: 'TopComb.MomentAngleTor.exists_cohClass_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_cohClass_eq

#check @TopComb.MomentAngleTor.cohClass_eq_zero_iff
/--
info: 'TopComb.MomentAngleTor.cohClass_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cohClass_eq_zero_iff

#check @TopComb.MomentAngleTor.cohomologyRingMap_cohClass
/--
info: 'TopComb.MomentAngleTor.cohomologyRingMap_cohClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cohomologyRingMap_cohClass

#check @TopComb.MomentAngleTor.Coch
/--
info: 'TopComb.MomentAngleTor.Coch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.Coch

#check @TopComb.MomentAngleTor.CochRing
/--
info: 'TopComb.MomentAngleTor.CochRing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.CochRing

#check @TopComb.MomentAngleTor.cochD
/--
info: 'TopComb.MomentAngleTor.cochD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochD

#check @TopComb.MomentAngleTor.cochEps
/--
info: 'TopComb.MomentAngleTor.cochEps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochEps

#check @TopComb.MomentAngleTor.cochD_mul
/--
info: 'TopComb.MomentAngleTor.cochD_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochD_mul

#check @TopComb.MomentAngleTor.cupOne
/--
info: 'TopComb.MomentAngleTor.cupOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cupOne

#check @TopComb.MomentAngleTor.cochCup_comm
/--
info: 'TopComb.MomentAngleTor.cochCup_comm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochCup_comm

#check @TopComb.MomentAngleTor.cochClass
/--
info: 'TopComb.MomentAngleTor.cochClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochClass

#check @TopComb.MomentAngleTor.DGData
/--
info: 'TopComb.MomentAngleTor.DGData' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.DGData

#check @TopComb.MomentAngleTor.koszulDG
/--
info: 'TopComb.MomentAngleTor.koszulDG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulDG

#check @TopComb.MomentAngleTor.FaceModel
/--
info: 'TopComb.MomentAngleTor.FaceModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.FaceModel

#check @TopComb.MomentAngleTor.faceModelComplementEquiv
/--
info: 'TopComb.MomentAngleTor.faceModelComplementEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceModelComplementEquiv

#check @TopComb.MomentAngleTor.modelMap
/--
info: 'TopComb.MomentAngleTor.modelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelMap

#check @TopComb.MomentAngleTor.cochD_modelMap
/--
info: 'TopComb.MomentAngleTor.cochD_modelMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochD_modelMap

#check @TopComb.MomentAngleTor.famVan
/--
info: 'TopComb.MomentAngleTor.famVan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.famVan

#check @TopComb.MomentAngleTor.IsQuasiIsoFor
/--
info: 'TopComb.MomentAngleTor.IsQuasiIsoFor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.IsQuasiIsoFor

#check @TopComb.MomentAngleTor.isQuasiIsoFor
/--
info: 'TopComb.MomentAngleTor.isQuasiIsoFor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.isQuasiIsoFor

#check @TopComb.MomentAngleTor.map_koszulPart_eq
/--
info: 'TopComb.MomentAngleTor.map_koszulPart_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.map_koszulPart_eq

#check @TopComb.MomentAngleTor.strandPolynomial
/--
info: 'TopComb.MomentAngleTor.strandPolynomial' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandPolynomial

#check @TopComb.MomentAngleTor.koszulStrandClass_eq_zero_iff
/--
info: 'TopComb.MomentAngleTor.koszulStrandClass_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulStrandClass_eq_zero_iff

#check @TopComb.MomentAngleTor.range_koszulStrandClass
/--
info: 'TopComb.MomentAngleTor.range_koszulStrandClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.range_koszulStrandClass

#check @TopComb.MomentAngleTor.coefD_coefH_add
/--
info: 'TopComb.MomentAngleTor.coefD_coefH_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.coefD_coefH_add

#check @TopComb.MomentAngleTor.faceReduction
/--
info: 'TopComb.MomentAngleTor.faceReduction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.faceReduction

#check @TopComb.MomentAngleTor.letterU
/--
info: 'TopComb.MomentAngleTor.letterU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.letterU

#check @TopComb.MomentAngleTor.letterV
/--
info: 'TopComb.MomentAngleTor.letterV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.letterV

#check @TopComb.MomentAngleTor.letters
/--
info: 'TopComb.MomentAngleTor.letters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.letters

#check @TopComb.MomentAngleTor.cochPull_letterU_of_const
/--
info: 'TopComb.MomentAngleTor.cochPull_letterU_of_const' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochPull_letterU_of_const

#check @TopComb.MomentAngleTor.modelClass
/--
info: 'TopComb.MomentAngleTor.modelClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelClass

#check @TopComb.MomentAngleTor.Represents
/--
info: 'TopComb.MomentAngleTor.Represents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.Represents

#check @TopComb.MomentAngleTor.modelClass_eq_zero_iff
/--
info: 'TopComb.MomentAngleTor.modelClass_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelClass_eq_zero_iff

#check @TopComb.MomentAngleTor.exists_modelClass_eq
/--
info: 'TopComb.MomentAngleTor.exists_modelClass_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_modelClass_eq

#check @TopComb.MomentAngleTor.modelClass_mem_cohomologyPart
/--
info: 'TopComb.MomentAngleTor.modelClass_mem_cohomologyPart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelClass_mem_cohomologyPart

#check @TopComb.MomentAngleTor.strand_mul
/--
info: 'TopComb.MomentAngleTor.strand_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strand_mul

#check @TopComb.MomentAngleTor.exists_modelMap_mul_sub
/--
info: 'TopComb.MomentAngleTor.exists_modelMap_mul_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_modelMap_mul_sub

#check @TopComb.MomentAngleTor.modelClass_mul
/--
info: 'TopComb.MomentAngleTor.modelClass_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelClass_mul

#check @TopComb.MomentAngleTor.extSingle
/--
info: 'TopComb.MomentAngleTor.extSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.extSingle

#check @TopComb.MomentAngleTor.koszulU
/--
info: 'TopComb.MomentAngleTor.koszulU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulU

#check @TopComb.MomentAngleTor.koszulV
/--
info: 'TopComb.MomentAngleTor.koszulV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulV

#check @TopComb.MomentAngleTor.cochVan
/--
info: 'TopComb.MomentAngleTor.cochVan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochVan

#check @TopComb.MomentAngleTor.cochMap_subtypeVal_surjective
/--
info: 'TopComb.MomentAngleTor.cochMap_subtypeVal_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochMap_subtypeVal_surjective

#check @TopComb.MomentAngleTor.cochVan_le_sup
/--
info: 'TopComb.MomentAngleTor.cochVan_le_sup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.cochVan_le_sup

#check @TopComb.MomentAngleTor.exists_cochD_eq_of_mem_cochVan
/--
info: 'TopComb.MomentAngleTor.exists_cochD_eq_of_mem_cochVan' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_cochD_eq_of_mem_cochVan

#check @TopComb.MomentAngleTor.KoszulModel
/--
info: 'TopComb.MomentAngleTor.KoszulModel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.KoszulModel

#check @TopComb.MomentAngleTor.modelD
/--
info: 'TopComb.MomentAngleTor.modelD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelD

#check @TopComb.MomentAngleTor.modelIdeal
/--
info: 'TopComb.MomentAngleTor.modelIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelIdeal

#check @TopComb.MomentAngleTor.strandDiff
/--
info: 'TopComb.MomentAngleTor.strandDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandDiff

#check @TopComb.MomentAngleTor.modelD_strand
/--
info: 'TopComb.MomentAngleTor.modelD_strand' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.modelD_strand

#check @TopComb.MomentAngleTor.exists_modelD_sub_mem
/--
info: 'TopComb.MomentAngleTor.exists_modelD_sub_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.exists_modelD_sub_mem

#check @TopComb.MomentAngleTor.strandCochain
/--
info: 'TopComb.MomentAngleTor.strandCochain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandCochain

#check @TopComb.MomentAngleTor.strandClass
/--
info: 'TopComb.MomentAngleTor.strandClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandClass

#check @TopComb.MomentAngleTor.strandClass_eq_zero_iff
/--
info: 'TopComb.MomentAngleTor.strandClass_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandClass_eq_zero_iff

#check @TopComb.MomentAngleTor.range_strandClass
/--
info: 'TopComb.MomentAngleTor.range_strandClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.range_strandClass

#check @TopComb.MomentAngleTor.strandClass_mul_of_not_disjoint
/--
info: 'TopComb.MomentAngleTor.strandClass_mul_of_not_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.strandClass_mul_of_not_disjoint

#check @TopComb.MomentAngleTor.koszulHomologyEquivPart
/--
info: 'TopComb.MomentAngleTor.koszulHomologyEquivPart' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulHomologyEquivPart

#check @TopComb.MomentAngleTor.SignSystem
/--
info: 'TopComb.MomentAngleTor.SignSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.SignSystem

#check @TopComb.MomentAngleTor.TwistedAlgebra
/--
info: 'TopComb.MomentAngleTor.TwistedAlgebra' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.TwistedAlgebra

#check @TopComb.MomentAngleTor.ExtAlgebra
/--
info: 'TopComb.MomentAngleTor.ExtAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.ExtAlgebra

#check @TopComb.MomentAngleTor.SquarefreeAlgebra
/--
info: 'TopComb.MomentAngleTor.SquarefreeAlgebra' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.SquarefreeAlgebra

#check @TopComb.MomentAngleTor.koszulD
/--
info: 'TopComb.MomentAngleTor.koszulD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulD

#check @TopComb.MomentAngleTor.koszulD_mul
/--
info: 'TopComb.MomentAngleTor.koszulD_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulD_mul

#check @TopComb.MomentAngleTor.koszulD_koszulD
/--
info: 'TopComb.MomentAngleTor.koszulD_koszulD' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.koszulD_koszulD

#check @TopComb.MomentAngleTor.iSup_exteriorDegree_eq
/--
info: 'TopComb.MomentAngleTor.iSup_exteriorDegree_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.iSup_exteriorDegree_eq

#check @TopComb.MomentAngleTor.low
/--
info: 'TopComb.MomentAngleTor.low' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.low

#check @TopComb.MomentAngleTor.LetterSystem
/--
info: 'TopComb.MomentAngleTor.LetterSystem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.LetterSystem

#check @TopComb.MomentAngleTor.DGData.Cohomology
/--
info: 'TopComb.MomentAngleTor.DGData.Cohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.DGData.Cohomology

#check @TopComb.MomentAngleTor.DGData.cohomologyEquiv
/--
info: 'TopComb.MomentAngleTor.DGData.cohomologyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.DGData.cohomologyEquiv

#check @TopComb.MomentAngleTor.DGData.lift
/--
info: 'TopComb.MomentAngleTor.DGData.lift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.DGData.lift

#check @TopComb.MomentAngleTor.LetterSystem.exists_homotopy_of_perm
/--
info: 'TopComb.MomentAngleTor.LetterSystem.exists_homotopy_of_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.LetterSystem.exists_homotopy_of_perm

#check @TopComb.MomentAngleTor.LetterSystem.word_append
/--
info: 'TopComb.MomentAngleTor.LetterSystem.word_append' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.LetterSystem.word_append

#check @TopComb.MomentAngleTor.InStrand.modelD_apply_eq_zero
/--
info: 'TopComb.MomentAngleTor.InStrand.modelD_apply_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleTor.InStrand.modelD_apply_eq_zero
