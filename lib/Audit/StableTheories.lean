module

import TopComb.EquivariantHomotopy.StableTheories.CohomologyMackeyStructure
import TopComb.EquivariantHomotopy.StableTheories.IntegerDegrees
import TopComb.EquivariantHomotopy.StableTheories.SuspensionCompatibility

/-! # Axiom audit of stable equivariant theories

Prints the definitions and results of `EquivariantHomotopy/StableTheories/` (stable equivariant
homotopy as an additive stable homology theory, the module structures over `ω₀ᴳ` and the canonical
Mackey structure of a stable equivariant homology or cohomology theory, after T. tom Dieck,
*Transformation Groups*, Sections II.6, II.8 and II.9) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableTheories.lean`.
-/

#check @TopComb.map_op_comp_map_op_eq
/--
info: 'TopComb.map_op_comp_map_op_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_op_comp_map_op_eq

#check @TopComb.IsTransferStable.isIso_exchangeInvHom
/--
info: 'TopComb.IsTransferStable.isIso_exchangeInvHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.isIso_exchangeInvHom

#check @TopComb.IsTransferStable.isIso_lineExchangeInv
/--
info: 'TopComb.IsTransferStable.isIso_lineExchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.isIso_lineExchangeInv

#check @TopComb.StableCohomologyTheory.smash_eqToHom_app
/--
info: 'TopComb.StableCohomologyTheory.smash_eqToHom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smash_eqToHom_app

#check @TopComb.StableCohomologyTheory.smashSet_σRep_prod
/--
info: 'TopComb.StableCohomologyTheory.smashSet_σRep_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smashSet_σRep_prod

#check @TopComb.StableCohomologyTheory.smashSet_σRep_congr
/--
info: 'TopComb.StableCohomologyTheory.smashSet_σRep_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smashSet_σRep_congr

#check @TopComb.StableCohomologyTheory.smashSet_σRep_twist
/--
info: 'TopComb.StableCohomologyTheory.smashSet_σRep_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smashSet_σRep_twist

#check @TopComb.StableCohomologyTheory.smashSet
/--
info: 'TopComb.StableCohomologyTheory.smashSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smashSet

#check @TopComb.StableCohomologyTheory.σRep_comp_transfer
/--
info: 'TopComb.StableCohomologyTheory.σRep_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.σRep_comp_transfer

#check @TopComb.StableCohomologyTheory.σ_comp_transfer
/--
info: 'TopComb.StableCohomologyTheory.σ_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.σ_comp_transfer

#check @TopComb.StableCohomologyTheory.transferTransformation
/--
info: 'TopComb.StableCohomologyTheory.transferTransformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.transferTransformation

#check @TopComb.StableCohomologyTheory.MackeyStructure
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure

#check @TopComb.StableCohomologyTheory.MackeyStructure.transfer
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.transfer

#check @TopComb.StableCohomologyTheory.MackeyStructure.transfer_id
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.transfer_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.transfer_id

#check @TopComb.StableCohomologyTheory.MackeyStructure.transfer_comp
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.transfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.transfer_comp

#check @TopComb.StableCohomologyTheory.MackeyStructure.mackey
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.mackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.mackey

#check @TopComb.StableCohomologyTheory.MackeyStructure.additive
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.additive

#check @TopComb.StableCohomologyTheory.canonicalMackeyStructure
/--
info: 'TopComb.StableCohomologyTheory.canonicalMackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.canonicalMackeyStructure

#check @TopComb.StableCohomologyTheory.MackeyStructure.mackeyFunctor
/--
info: 'TopComb.StableCohomologyTheory.MackeyStructure.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.MackeyStructure.mackeyFunctor

#check @TopComb.CollapseData
/--
info: 'TopComb.CollapseData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData

#check @TopComb.CollapseData.toFun
/--
info: 'TopComb.CollapseData.toFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.toFun

#check @TopComb.CollapseData.continuous
/--
info: 'TopComb.CollapseData.continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.continuous

#check @TopComb.CollapseData.map_infty
/--
info: 'TopComb.CollapseData.map_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.map_infty

#check @TopComb.CollapseData.map_smul
/--
info: 'TopComb.CollapseData.map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.map_smul

#check @TopComb.CollapseData.disjoint
/--
info: 'TopComb.CollapseData.disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.disjoint

#check @TopComb.CollapseData.IsHomotopicId
/--
info: 'TopComb.CollapseData.IsHomotopicId' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.IsHomotopicId

#check @TopComb.CollapseData.transferFun
/--
info: 'TopComb.CollapseData.transferFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun

#check @TopComb.CollapseData.transferFun_eq
/--
info: 'TopComb.CollapseData.transferFun_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun_eq

#check @TopComb.CollapseData.transferFun_of_forall_ne
/--
info: 'TopComb.CollapseData.transferFun_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun_of_forall_ne

#check @TopComb.CollapseData.exists_or_forall_ne
/--
info: 'TopComb.CollapseData.exists_or_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.exists_or_forall_ne

#check @TopComb.CollapseData.continuous_transferFun
/--
info: 'TopComb.CollapseData.continuous_transferFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.continuous_transferFun

#check @TopComb.CollapseData.transferFun_infty
/--
info: 'TopComb.CollapseData.transferFun_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun_infty

#check @TopComb.CollapseData.transferFun_pt
/--
info: 'TopComb.CollapseData.transferFun_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun_pt

#check @TopComb.CollapseData.transferFun_smul
/--
info: 'TopComb.CollapseData.transferFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferFun_smul

#check @TopComb.CollapseData.transferMap
/--
info: 'TopComb.CollapseData.transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap

#check @TopComb.CollapseData.transferMap_mk
/--
info: 'TopComb.CollapseData.transferMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_mk

#check @TopComb.CollapseData.transferMap_homotopic
/--
info: 'TopComb.CollapseData.transferMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_homotopic

#check @TopComb.CollapseData.transferMap_naturality
/--
info: 'TopComb.CollapseData.transferMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_naturality

#check @TopComb.joinCoord
/--
info: 'TopComb.joinCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCoord

#check @TopComb.joinCoord_apply
/--
info: 'TopComb.joinCoord_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCoord_apply

#check @TopComb.joinCoord_assoc
/--
info: 'TopComb.joinCoord_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCoord_assoc

#check @TopComb.homotopic_sphereSumMap
/--
info: 'TopComb.homotopic_sphereSumMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_sphereSumMap

#check @TopComb.GradedRep
/--
info: 'TopComb.GradedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep

#check @TopComb.GradedRep.rep
/--
info: 'TopComb.GradedRep.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep.rep

#check @TopComb.GradedRep.n
/--
info: 'TopComb.GradedRep.n' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep.n

#check @TopComb.GradedRep.Space
/--
info: 'TopComb.GradedRep.Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep.Space

#check @TopComb.SumIso
/--
info: 'TopComb.SumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso

#check @TopComb.SumIso.toEquiv
/--
info: 'TopComb.SumIso.toEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.toEquiv

#check @TopComb.SumIso.map_smul
/--
info: 'TopComb.SumIso.map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.map_smul

#check @TopComb.SumIso.n_eq
/--
info: 'TopComb.SumIso.n_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.n_eq

#check @TopComb.SumIso.lin
/--
info: 'TopComb.SumIso.lin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.lin

#check @TopComb.SumIso.lin_apply
/--
info: 'TopComb.SumIso.lin_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.lin_apply

#check @TopComb.SumIso.lin_smul
/--
info: 'TopComb.SumIso.lin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.lin_smul

#check @TopComb.SumIso.sum
/--
info: 'TopComb.SumIso.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.sum

#check @TopComb.SumIso.toSum
/--
info: 'TopComb.SumIso.toSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.toSum

#check @TopComb.SumIso.nonempty_iff
/--
info: 'TopComb.SumIso.nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.nonempty_iff

#check @TopComb.SumIso.exists_assoc
/--
info: 'TopComb.SumIso.exists_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.exists_assoc

#check @TopComb.SumIso.exists_middle
/--
info: 'TopComb.SumIso.exists_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.exists_middle

#check @TopComb.SumIso.exists_swap
/--
info: 'TopComb.SumIso.exists_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.exists_swap

#check @TopComb.SumIso.exists_path
/--
info: 'TopComb.SumIso.exists_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.exists_path

#check @TopComb.SumIso.homotopic_map
/--
info: 'TopComb.SumIso.homotopic_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.homotopic_map

#check @TopComb.SumIso.homotopic_inv
/--
info: 'TopComb.SumIso.homotopic_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.homotopic_inv

#check @TopComb.integerPair
/--
info: 'TopComb.integerPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integerPair

#check @TopComb.degree_integerPair
/--
info: 'TopComb.degree_integerPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_integerPair

#check @TopComb.integerSum
/--
info: 'TopComb.integerSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integerSum

#check @TopComb.integerSum_smul
/--
info: 'TopComb.integerSum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integerSum_smul

#check @TopComb.zeroSuspend
/--
info: 'TopComb.zeroSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSuspend

#check @TopComb.gradedToClasses
/--
info: 'TopComb.gradedToClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedToClasses

#check @TopComb.bijective_gradedToClasses
/--
info: 'TopComb.bijective_gradedToClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_gradedToClasses

#check @TopComb.gradedToClasses_map
/--
info: 'TopComb.gradedToClasses_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedToClasses_map

#check @TopComb.stableHomotopyTheoryIntEquiv
/--
info: 'TopComb.stableHomotopyTheoryIntEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryIntEquiv

#check @TopComb.stableHomotopyTheoryIntEquiv_map
/--
info: 'TopComb.stableHomotopyTheoryIntEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryIntEquiv_map

#check @TopComb.map_comp_map_eq
/--
info: 'TopComb.map_comp_map_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_comp_map_eq

#check @TopComb.IsTransferStable.smashFunctor
/--
info: 'TopComb.IsTransferStable.smashFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.smashFunctor

#check @TopComb.IsTransferStable.lineExchange
/--
info: 'TopComb.IsTransferStable.lineExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.lineExchange

#check @TopComb.IsTransferStable.lineExchangeInv
/--
info: 'TopComb.IsTransferStable.lineExchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.lineExchangeInv

#check @TopComb.IsTransferStable.isIso_exchangeHom
/--
info: 'TopComb.IsTransferStable.isIso_exchangeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.isIso_exchangeHom

#check @TopComb.IsTransferStable.isIso_lineExchange
/--
info: 'TopComb.IsTransferStable.isIso_lineExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.isIso_lineExchange

#check @TopComb.StableExtension.transfer_eq_prodLeft
/--
info: 'TopComb.StableExtension.transfer_eq_prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_eq_prodLeft

#check @TopComb.StableHomologyTheory.smash_eqToHom_app
/--
info: 'TopComb.StableHomologyTheory.smash_eqToHom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smash_eqToHom_app

#check @TopComb.StableHomologyTheory.smashSet_σRep_prod
/--
info: 'TopComb.StableHomologyTheory.smashSet_σRep_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smashSet_σRep_prod

#check @TopComb.StableHomologyTheory.smashSet_σRep_congr
/--
info: 'TopComb.StableHomologyTheory.smashSet_σRep_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smashSet_σRep_congr

#check @TopComb.StableHomologyTheory.smashSet_σRep_twist
/--
info: 'TopComb.StableHomologyTheory.smashSet_σRep_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smashSet_σRep_twist

#check @TopComb.StableHomologyTheory.smashSet
/--
info: 'TopComb.StableHomologyTheory.smashSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smashSet

#check @TopComb.StableHomologyTheory.σRep_comp_transfer
/--
info: 'TopComb.StableHomologyTheory.σRep_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.σRep_comp_transfer

#check @TopComb.StableHomologyTheory.σ_comp_transfer
/--
info: 'TopComb.StableHomologyTheory.σ_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.σ_comp_transfer

#check @TopComb.StableHomologyTheory.transferTransformation
/--
info: 'TopComb.StableHomologyTheory.transferTransformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.transferTransformation

#check @TopComb.StableHomologyTheory.MackeyStructure
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure

#check @TopComb.StableHomologyTheory.MackeyStructure.transfer
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.transfer

#check @TopComb.StableHomologyTheory.MackeyStructure.transfer_id
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.transfer_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.transfer_id

#check @TopComb.StableHomologyTheory.MackeyStructure.transfer_comp
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.transfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.transfer_comp

#check @TopComb.StableHomologyTheory.MackeyStructure.mackey
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.mackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.mackey

#check @TopComb.StableHomologyTheory.MackeyStructure.additive
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.additive

#check @TopComb.StableHomologyTheory.canonicalMackeyStructure
/--
info: 'TopComb.StableHomologyTheory.canonicalMackeyStructure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.canonicalMackeyStructure

#check @TopComb.StableHomologyTheory.MackeyStructure.mackeyFunctor
/--
info: 'TopComb.StableHomologyTheory.MackeyStructure.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.MackeyStructure.mackeyFunctor

#check @TopComb.DiscreteSet
/--
info: 'TopComb.DiscreteSet' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet

#check @TopComb.DiscreteSet.instTopologicalSpace
/--
info: 'TopComb.DiscreteSet.instTopologicalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.instTopologicalSpace

#check @TopComb.DiscreteSet.instDiscreteTopology
/--
info: 'TopComb.DiscreteSet.instDiscreteTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.instDiscreteTopology

#check @TopComb.DiscreteSet.instFinite
/--
info: 'TopComb.DiscreteSet.instFinite' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.instFinite

#check @TopComb.DiscreteSet.instMulAction
/--
info: 'TopComb.DiscreteSet.instMulAction' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.instMulAction

#check @TopComb.DiscreteSet.instContinuousSMulOfDiscreteTopology
/--
info: 'TopComb.DiscreteSet.instContinuousSMulOfDiscreteTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.instContinuousSMulOfDiscreteTopology

#check @TopComb.DiscreteSet.map
/--
info: 'TopComb.DiscreteSet.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteSet.map

#check @TopComb.PointedGSpace.setSmash
/--
info: 'TopComb.PointedGSpace.setSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.setSmash

#check @TopComb.SetSmash.mk_pt
/--
info: 'TopComb.SetSmash.mk_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.mk_pt

#check @TopComb.SetSmash.smul_mk
/--
info: 'TopComb.SetSmash.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.smul_mk

#check @TopComb.SetSmash.continuous_mk
/--
info: 'TopComb.SetSmash.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.continuous_mk

#check @TopComb.SetSmash.hom_ext
/--
info: 'TopComb.SetSmash.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.hom_ext

#check @TopComb.SetSmash.desc
/--
info: 'TopComb.SetSmash.desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.desc

#check @TopComb.SetSmash.desc_mk
/--
info: 'TopComb.SetSmash.desc_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.desc_mk

#check @TopComb.SetSmash.homotopic_of
/--
info: 'TopComb.SetSmash.homotopic_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.homotopic_of

#check @TopComb.SetSmash.map
/--
info: 'TopComb.SetSmash.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map

#check @TopComb.SetSmash.map_mk
/--
info: 'TopComb.SetSmash.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_mk

#check @TopComb.SetSmash.mapRight
/--
info: 'TopComb.SetSmash.mapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.mapRight

#check @TopComb.SetSmash.mapRight_mk
/--
info: 'TopComb.SetSmash.mapRight_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.mapRight_mk

#check @TopComb.SetSmash.map_naturality
/--
info: 'TopComb.SetSmash.map_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_naturality

#check @TopComb.SetSmash.map_comp
/--
info: 'TopComb.SetSmash.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_comp

#check @TopComb.SetSmash.map_id
/--
info: 'TopComb.SetSmash.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_id

#check @TopComb.SetSmash.projFun
/--
info: 'TopComb.SetSmash.projFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.projFun

#check @TopComb.SetSmash.projFun_of_eq
/--
info: 'TopComb.SetSmash.projFun_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.projFun_of_eq

#check @TopComb.SetSmash.projFun_of_forall_ne
/--
info: 'TopComb.SetSmash.projFun_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.projFun_of_forall_ne

#check @TopComb.SetSmash.proj
/--
info: 'TopComb.SetSmash.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.proj

#check @TopComb.SetSmash.proj_mk
/--
info: 'TopComb.SetSmash.proj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.proj_mk

#check @TopComb.SetSmash.proj_mk_apply
/--
info: 'TopComb.SetSmash.proj_mk_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.proj_mk_apply

#check @TopComb.SetSmash.proj_mk_of_forall_ne
/--
info: 'TopComb.SetSmash.proj_mk_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.proj_mk_of_forall_ne

#check @TopComb.SetSmash.map_comp_proj
/--
info: 'TopComb.SetSmash.map_comp_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_comp_proj

#check @TopComb.SetSmash.map_comp_proj_of_ne
/--
info: 'TopComb.SetSmash.map_comp_proj_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.map_comp_proj_of_ne

#check @TopComb.SetSmash.fold
/--
info: 'TopComb.SetSmash.fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.fold

#check @TopComb.SetSmash.point
/--
info: 'TopComb.SetSmash.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.point

#check @TopComb.SetSmash.point_comp_fold
/--
info: 'TopComb.SetSmash.point_comp_fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.point_comp_fold

#check @TopComb.IsTransferStable
/--
info: 'TopComb.IsTransferStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable

#check @TopComb.IsTransferStable.suspension
/--
info: 'TopComb.IsTransferStable.suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.suspension

#check @TopComb.IsTransferStable.line
/--
info: 'TopComb.IsTransferStable.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.line

#check @TopComb.IsTransferStable.smash
/--
info: 'TopComb.IsTransferStable.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.smash

#check @TopComb.IsTransferStable.cone
/--
info: 'TopComb.IsTransferStable.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.cone

#check @TopComb.IsTransferStable.point
/--
info: 'TopComb.IsTransferStable.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.point

#check @TopComb.IsFamilyStable.isTransferStable
/--
info: 'TopComb.IsFamilyStable.isTransferStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyStable.isTransferStable

#check @TopComb.isTransferStable_top
/--
info: 'TopComb.isTransferStable_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTransferStable_top

#check @TopComb.IsTransferStable.obj
/--
info: 'TopComb.IsTransferStable.obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.obj

#check @TopComb.IsTransferStable.mapHom
/--
info: 'TopComb.IsTransferStable.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.mapHom

#check @TopComb.IsTransferStable.mapRightHom
/--
info: 'TopComb.IsTransferStable.mapRightHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.mapRightHom

#check @TopComb.IsTransferStable.projHom
/--
info: 'TopComb.IsTransferStable.projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.projHom

#check @TopComb.IsHalfExact.map_proj_add_map_proj
/--
info: 'TopComb.IsHalfExact.map_proj_add_map_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.map_proj_add_map_proj

#check @TopComb.SetSmash.exchange
/--
info: 'TopComb.SetSmash.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange

#check @TopComb.SetSmash.exchange_mk
/--
info: 'TopComb.SetSmash.exchange_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_mk

#check @TopComb.SetSmash.exchangeFun
/--
info: 'TopComb.SetSmash.exchangeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeFun

#check @TopComb.SetSmash.exchangeFun_wedge
/--
info: 'TopComb.SetSmash.exchangeFun_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeFun_wedge

#check @TopComb.SetSmash.exchangeFun_mk
/--
info: 'TopComb.SetSmash.exchangeFun_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeFun_mk

#check @TopComb.SetSmash.exchangeInv
/--
info: 'TopComb.SetSmash.exchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv

#check @TopComb.SetSmash.exchangeInv_mk
/--
info: 'TopComb.SetSmash.exchangeInv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_mk

#check @TopComb.SetSmash.hom_ext_suspension
/--
info: 'TopComb.SetSmash.hom_ext_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.hom_ext_suspension

#check @TopComb.SetSmash.exchange_comp_exchangeInv
/--
info: 'TopComb.SetSmash.exchange_comp_exchangeInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_comp_exchangeInv

#check @TopComb.SetSmash.exchangeInv_comp_exchange
/--
info: 'TopComb.SetSmash.exchangeInv_comp_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_comp_exchange

#check @TopComb.SetSmash.exchange_naturality
/--
info: 'TopComb.SetSmash.exchange_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_naturality

#check @TopComb.SetSmash.exchange_prod
/--
info: 'TopComb.SetSmash.exchange_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_prod

#check @TopComb.SetSmash.exchange_congr
/--
info: 'TopComb.SetSmash.exchange_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_congr

#check @TopComb.SetSmash.exchange_twist
/--
info: 'TopComb.SetSmash.exchange_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchange_twist

#check @TopComb.SetSmash.exchangeIso
/--
info: 'TopComb.SetSmash.exchangeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeIso

#check @TopComb.SetSmash.exchangeIso_hom
/--
info: 'TopComb.SetSmash.exchangeIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeIso_hom

#check @TopComb.SetSmash.exchangeIso_inv
/--
info: 'TopComb.SetSmash.exchangeIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeIso_inv

#check @TopComb.SetSmash.exchangeInv_naturality
/--
info: 'TopComb.SetSmash.exchangeInv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_naturality

#check @TopComb.SetSmash.exchangeInv_prod
/--
info: 'TopComb.SetSmash.exchangeInv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_prod

#check @TopComb.SetSmash.exchangeInv_congr
/--
info: 'TopComb.SetSmash.exchangeInv_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_congr

#check @TopComb.SetSmash.exchangeInv_twist
/--
info: 'TopComb.SetSmash.exchangeInv_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.exchangeInv_twist

#check @TopComb.SetSmash.conePath
/--
info: 'TopComb.SetSmash.conePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.conePath

#check @TopComb.SetSmash.ofCone
/--
info: 'TopComb.SetSmash.ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.ofCone

#check @TopComb.SetSmash.coneIncl_comp_ofCone
/--
info: 'TopComb.SetSmash.coneIncl_comp_ofCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.coneIncl_comp_ofCone

#check @TopComb.SetSmash.coneFun
/--
info: 'TopComb.SetSmash.coneFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.coneFun

#check @TopComb.SetSmash.continuous_coneFun
/--
info: 'TopComb.SetSmash.continuous_coneFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.continuous_coneFun

#check @TopComb.SetSmash.coneFun_smul
/--
info: 'TopComb.SetSmash.coneFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.coneFun_smul

#check @TopComb.SetSmash.toCone
/--
info: 'TopComb.SetSmash.toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.toCone

#check @TopComb.SetSmash.mapRight_coneIncl_comp_toCone
/--
info: 'TopComb.SetSmash.mapRight_coneIncl_comp_toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSmash.mapRight_coneIncl_comp_toCone

#check @TopComb.CollapseData.exchangeHom
/--
info: 'TopComb.CollapseData.exchangeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.exchangeHom

#check @TopComb.CollapseData.exchangeInvHom
/--
info: 'TopComb.CollapseData.exchangeInvHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.exchangeInvHom

#check @TopComb.CollapseData.sumHom_comp_prodLeft_exchange
/--
info: 'TopComb.CollapseData.sumHom_comp_prodLeft_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sumHom_comp_prodLeft_exchange

#check @TopComb.CollapseData.suspensionTwist_comp_exchange
/--
info: 'TopComb.CollapseData.suspensionTwist_comp_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.suspensionTwist_comp_exchange

#check @TopComb.SetSuspension.mk_infty
/--
info: 'TopComb.SetSuspension.mk_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.mk_infty

#check @TopComb.SetSuspension.mk_pt
/--
info: 'TopComb.SetSuspension.mk_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.mk_pt

#check @TopComb.SetSuspension.smul_mk
/--
info: 'TopComb.SetSuspension.smul_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.smul_mk

#check @TopComb.SetSuspension.continuous_mk_comp
/--
info: 'TopComb.SetSuspension.continuous_mk_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.continuous_mk_comp

#check @TopComb.SetSuspension.induction
/--
info: 'TopComb.SetSuspension.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.induction

#check @TopComb.SetSuspension.hom_ext
/--
info: 'TopComb.SetSuspension.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.hom_ext

#check @TopComb.SetSuspension.setLift
/--
info: 'TopComb.SetSuspension.setLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.setLift

#check @TopComb.SetSuspension.setLift_mk
/--
info: 'TopComb.SetSuspension.setLift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.setLift_mk

#check @TopComb.SetSuspension.setLift_pt
/--
info: 'TopComb.SetSuspension.setLift_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.setLift_pt

#check @TopComb.SetSuspension.lift
/--
info: 'TopComb.SetSuspension.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.lift

#check @TopComb.SetSuspension.setLift_eq_pt
/--
info: 'TopComb.SetSuspension.setLift_eq_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.setLift_eq_pt

#check @TopComb.SetSuspension.lift_mk
/--
info: 'TopComb.SetSuspension.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.lift_mk

#check @TopComb.SetSuspension.lift_pt
/--
info: 'TopComb.SetSuspension.lift_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.lift_pt

#check @TopComb.SetSuspension.continuous_lift
/--
info: 'TopComb.SetSuspension.continuous_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.continuous_lift

#check @TopComb.SetSuspension.desc
/--
info: 'TopComb.SetSuspension.desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.desc

#check @TopComb.SetSuspension.desc_mk
/--
info: 'TopComb.SetSuspension.desc_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.desc_mk

#check @TopComb.SetSuspension.homotopic_of
/--
info: 'TopComb.SetSuspension.homotopic_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.homotopic_of

#check @TopComb.insShift
/--
info: 'TopComb.insShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insShift

#check @TopComb.insShift_mk
/--
info: 'TopComb.insShift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insShift_mk

#check @TopComb.exists_insShift_eq
/--
info: 'TopComb.exists_insShift_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_insShift_eq

#check @TopComb.insShift_insShift
/--
info: 'TopComb.insShift_insShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insShift_insShift

#check @TopComb.insShift_congr
/--
info: 'TopComb.insShift_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.insShift_congr

#check @TopComb.repShiftMap
/--
info: 'TopComb.repShiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repShiftMap

#check @TopComb.repShiftMap_insShift
/--
info: 'TopComb.repShiftMap_insShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repShiftMap_insShift

#check @TopComb.eq_repShiftMap
/--
info: 'TopComb.eq_repShiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_repShiftMap

#check @TopComb.StableClasses.shift
/--
info: 'TopComb.StableClasses.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift

#check @TopComb.StableClasses.shift_apply
/--
info: 'TopComb.StableClasses.shift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_apply

#check @TopComb.StableClasses.bijective_shift
/--
info: 'TopComb.StableClasses.bijective_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.bijective_shift

#check @TopComb.StableClasses.shift_stableClass
/--
info: 'TopComb.StableClasses.shift_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_stableClass

#check @TopComb.StableClasses.shift_shift
/--
info: 'TopComb.StableClasses.shift_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_shift

#check @TopComb.StableClasses.shift_congr
/--
info: 'TopComb.StableClasses.shift_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_congr

#check @TopComb.StableClasses.shift_eq_of_homotopic
/--
info: 'TopComb.StableClasses.shift_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_eq_of_homotopic

#check @TopComb.StableClasses.shift_map
/--
info: 'TopComb.StableClasses.shift_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.shift_map

#check @TopComb.StableClasses.map_sphereSumMap_shift
/--
info: 'TopComb.StableClasses.map_sphereSumMap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_sphereSumMap_shift

#check @TopComb.IsHalfExact
/--
info: 'TopComb.IsHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact

#check @TopComb.IsHalfExact.map_congr
/--
info: 'TopComb.IsHalfExact.map_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.map_congr

#check @TopComb.IsHalfExact.map_const
/--
info: 'TopComb.IsHalfExact.map_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.map_const

#check @TopComb.IsHalfExact.factor
/--
info: 'TopComb.IsHalfExact.factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.factor

#check @TopComb.IsHalfExact.map_eq_add
/--
info: 'TopComb.IsHalfExact.map_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHalfExact.map_eq_add

#check @TopComb.StableHomologyTheory.isHalfExact
/--
info: 'TopComb.StableHomologyTheory.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isHalfExact

#check @TopComb.StableCohomologyTheory.isHalfExact
/--
info: 'TopComb.StableCohomologyTheory.isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.isHalfExact

#check @TopComb.PointedGSpace.sumHom
/--
info: 'TopComb.PointedGSpace.sumHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumHom

#check @TopComb.PointedGSpace.isIso_sumHom
/--
info: 'TopComb.PointedGSpace.isIso_sumHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isIso_sumHom

#check @TopComb.PointedGSpace.prodHom_comp_congrHom
/--
info: 'TopComb.PointedGSpace.prodHom_comp_congrHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.prodHom_comp_congrHom

#check @TopComb.PointedGSpace.congrHom_symm_comp
/--
info: 'TopComb.PointedGSpace.congrHom_symm_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.congrHom_symm_comp

#check @TopComb.PointedGSpace.congrHom_comp_symm
/--
info: 'TopComb.PointedGSpace.congrHom_comp_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.congrHom_comp_symm

#check @TopComb.PointedGSpace.suspHom_comp
/--
info: 'TopComb.PointedGSpace.suspHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspHom_comp

#check @TopComb.PointedGSpace.suspHom_id
/--
info: 'TopComb.PointedGSpace.suspHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspHom_id

#check @TopComb.StableExtension
/--
info: 'TopComb.StableExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension

#check @TopComb.StableExtension.act
/--
info: 'TopComb.StableExtension.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act

#check @TopComb.StableExtension.act_comp
/--
info: 'TopComb.StableExtension.act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_comp

#check @TopComb.StableExtension.act_suspHom
/--
info: 'TopComb.StableExtension.act_suspHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_suspHom

#check @TopComb.StableExtension.act_congr
/--
info: 'TopComb.StableExtension.act_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_congr

#check @TopComb.StableExtension.act_sum
/--
info: 'TopComb.StableExtension.act_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_sum

#check @TopComb.StableExtension.act_id
/--
info: 'TopComb.StableExtension.act_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_id

#check @TopComb.StableExtension.act_iso
/--
info: 'TopComb.StableExtension.act_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.act_iso

#check @TopComb.StableExtension.onClasses
/--
info: 'TopComb.StableExtension.onClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onClasses

#check @TopComb.StableExtension.onClasses_stab
/--
info: 'TopComb.StableExtension.onClasses_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onClasses_stab

#check @TopComb.ComplexModule.rep
/--
info: 'TopComb.ComplexModule.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexModule.rep

#check @TopComb.StableExtension.onStable
/--
info: 'TopComb.StableExtension.onStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable

#check @TopComb.StableExtension.onStable_stableClass
/--
info: 'TopComb.StableExtension.onStable_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_stableClass

#check @TopComb.StableExtension.onStable_mk
/--
info: 'TopComb.StableExtension.onStable_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_mk

#check @TopComb.map_degree_sum
/--
info: 'TopComb.map_degree_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_degree_sum

#check @TopComb.StableHomologyTheory.σRep_sum
/--
info: 'TopComb.StableHomologyTheory.σRep_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.σRep_sum

#check @TopComb.StableHomologyTheory.extension
/--
info: 'TopComb.StableHomologyTheory.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.extension

#check @TopComb.StableCohomologyTheory.σRep_sum
/--
info: 'TopComb.StableCohomologyTheory.σRep_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.σRep_sum

#check @TopComb.StableCohomologyTheory.extension
/--
info: 'TopComb.StableCohomologyTheory.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.extension

#check @TopComb.pairOf
/--
info: 'TopComb.pairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairOf

#check @TopComb.degree_pairOf
/--
info: 'TopComb.degree_pairOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pairOf

#check @TopComb.degree_pushSum
/--
info: 'TopComb.degree_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pushSum

#check @TopComb.degreeSuspend
/--
info: 'TopComb.degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSuspend

#check @TopComb.pushSum_degreeSuspend
/--
info: 'TopComb.pushSum_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSum_degreeSuspend

#check @TopComb.pushSum_pushSum_degreeSuspend
/--
info: 'TopComb.pushSum_pushSum_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSum_pushSum_degreeSuspend

#check @TopComb.degreeSuspend_naturality
/--
info: 'TopComb.degreeSuspend_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSuspend_naturality

#check @TopComb.pushSum_pushSum
/--
info: 'TopComb.pushSum_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSum_pushSum

#check @TopComb.repMarking
/--
info: 'TopComb.repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repMarking

#check @TopComb.lineMarking
/--
info: 'TopComb.lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineMarking

#check @TopComb.degree_repMarking
/--
info: 'TopComb.degree_repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_repMarking

#check @TopComb.degree_lineMarking
/--
info: 'TopComb.degree_lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_lineMarking

#check @TopComb.classesMap
/--
info: 'TopComb.classesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesMap

#check @TopComb.classesMap_id
/--
info: 'TopComb.classesMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesMap_id

#check @TopComb.classesMap_comp
/--
info: 'TopComb.classesMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classesMap_comp

#check @TopComb.sphereAdd_assoc
/--
info: 'TopComb.sphereAdd_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereAdd_assoc

#check @TopComb.transition_eq_of_pushSum
/--
info: 'TopComb.transition_eq_of_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transition_eq_of_pushSum

#check @TopComb.degreeSuspend_prod
/--
info: 'TopComb.degreeSuspend_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSuspend_prod

#check @TopComb.degreeSuspend_twist
/--
info: 'TopComb.degreeSuspend_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSuspend_twist

#check @TopComb.degreeSuspend_congr
/--
info: 'TopComb.degreeSuspend_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeSuspend_congr

#check @TopComb.degreeFunctor
/--
info: 'TopComb.degreeFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeFunctor

#check @TopComb.degreeFunctor_map_apply
/--
info: 'TopComb.degreeFunctor_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeFunctor_map_apply

#check @TopComb.eqToHom_degreeFunctor_apply
/--
info: 'TopComb.eqToHom_degreeFunctor_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eqToHom_degreeFunctor_apply

#check @TopComb.degree_add_repMarking
/--
info: 'TopComb.degree_add_repMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_add_repMarking

#check @TopComb.degree_add_lineMarking
/--
info: 'TopComb.degree_add_lineMarking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_add_lineMarking

#check @TopComb.isIso_ofHom_degreeSuspend
/--
info: 'TopComb.isIso_ofHom_degreeSuspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_ofHom_degreeSuspend

#check @TopComb.degree_pairOf_eq
/--
info: 'TopComb.degree_pairOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_pairOf_eq

#check @TopComb.suspendHom
/--
info: 'TopComb.suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendHom

#check @TopComb.suspendHom_naturality
/--
info: 'TopComb.suspendHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendHom_naturality

#check @TopComb.suspendHom_prod
/--
info: 'TopComb.suspendHom_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendHom_prod

#check @TopComb.suspendHom_twist
/--
info: 'TopComb.suspendHom_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendHom_twist

#check @TopComb.suspendHom_congr
/--
info: 'TopComb.suspendHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendHom_congr

#check @TopComb.degreeFunctor_exact
/--
info: 'TopComb.degreeFunctor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeFunctor_exact

#check @TopComb.stableHomotopyTheory
/--
info: 'TopComb.stableHomotopyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheory

#check @TopComb.stableHomotopyTheoryEquiv
/--
info: 'TopComb.stableHomotopyTheoryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopyTheoryEquiv

#check @TopComb.compactSpace_repSuspension
/--
info: 'TopComb.compactSpace_repSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_repSuspension

#check @TopComb.exists_finiteRetract_eq
/--
info: 'TopComb.exists_finiteRetract_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finiteRetract_eq

#check @TopComb.isAdditive_stableHomotopyTheory
/--
info: 'TopComb.isAdditive_stableHomotopyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomotopyTheory

#check @TopComb.pointedZeroSphere
/--
info: 'TopComb.pointedZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedZeroSphere

#check @TopComb.instCompactSpaceCarrierPointedZeroSphere
/--
info: 'TopComb.instCompactSpaceCarrierPointedZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instCompactSpaceCarrierPointedZeroSphere

#check @TopComb.stableHomotopy
/--
info: 'TopComb.stableHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableHomotopy

#check @TopComb.isAdditive_stableHomotopy
/--
info: 'TopComb.isAdditive_stableHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_stableHomotopy

#check @TopComb.StableExtension.onStable_map
/--
info: 'TopComb.StableExtension.onStable_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_map

#check @TopComb.StableExtension.onStable_classOfMap
/--
info: 'TopComb.StableExtension.onStable_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_classOfMap

#check @TopComb.StableExtension.TwoPoints
/--
info: 'TopComb.StableExtension.TwoPoints' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.TwoPoints

#check @TopComb.StableExtension.instFiniteTwoPoints
/--
info: 'TopComb.StableExtension.instFiniteTwoPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.instFiniteTwoPoints

#check @TopComb.StableExtension.instMulActionTwoPoints
/--
info: 'TopComb.StableExtension.instMulActionTwoPoints' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.instMulActionTwoPoints

#check @TopComb.StableExtension.pointIncl
/--
info: 'TopComb.StableExtension.pointIncl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.pointIncl

#check @TopComb.StableExtension.pointIncl_injective
/--
info: 'TopComb.StableExtension.pointIncl_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.pointIncl_injective

#check @TopComb.StableExtension.isCompl_range_pointIncl
/--
info: 'TopComb.StableExtension.isCompl_range_pointIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.isCompl_range_pointIncl

#check @TopComb.StableExtension.onStable_add
/--
info: 'TopComb.StableExtension.onStable_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_add

#check @TopComb.StableExtension.smashHom
/--
info: 'TopComb.StableExtension.smashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.smashHom

#check @TopComb.StableExtension.stemMap
/--
info: 'TopComb.StableExtension.stemMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap

#check @TopComb.StableExtension.stemMap_stemClass
/--
info: 'TopComb.StableExtension.stemMap_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_stemClass

#check @TopComb.StableExtension.onStable_stemSMul
/--
info: 'TopComb.StableExtension.onStable_stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_stemSMul

#check @TopComb.StableExtension.onStable_stemSMul'
/--
info: 'TopComb.StableExtension.onStable_stemSMul'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.onStable_stemSMul'

#check @TopComb.StableExtension.stemMap_one
/--
info: 'TopComb.StableExtension.stemMap_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_one

#check @TopComb.StableExtension.stemMap_mul
/--
info: 'TopComb.StableExtension.stemMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_mul

#check @TopComb.StableExtension.stemMap_naturality
/--
info: 'TopComb.StableExtension.stemMap_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_naturality

#check @TopComb.StableExtension.stemMap_comp_map
/--
info: 'TopComb.StableExtension.stemMap_comp_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_comp_map

#check @TopComb.StableExtension.stemMap_add
/--
info: 'TopComb.StableExtension.stemMap_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.stemMap_add

#check @TopComb.StableHomologyTheory.stemModule
/--
info: 'TopComb.StableHomologyTheory.stemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemModule

#check @TopComb.StableHomologyTheory.stem_smul_stemClass
/--
info: 'TopComb.StableHomologyTheory.stem_smul_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stem_smul_stemClass

#check @TopComb.StableHomologyTheory.map_stem_smul
/--
info: 'TopComb.StableHomologyTheory.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.map_stem_smul

#check @TopComb.StableCohomologyTheory.stemModule
/--
info: 'TopComb.StableCohomologyTheory.stemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stemModule

#check @TopComb.StableCohomologyTheory.stem_smul_stemClass
/--
info: 'TopComb.StableCohomologyTheory.stem_smul_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stem_smul_stemClass

#check @TopComb.StableCohomologyTheory.map_stem_smul
/--
info: 'TopComb.StableCohomologyTheory.map_stem_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.map_stem_smul

#check @TopComb.PointedGSpace.sumHom_comp_smashHom
/--
info: 'TopComb.PointedGSpace.sumHom_comp_smashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.sumHom_comp_smashHom

#check @TopComb.PointedGSpace.suspensionTwist_comp_smashHom
/--
info: 'TopComb.PointedGSpace.suspensionTwist_comp_smashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspensionTwist_comp_smashHom

#check @TopComb.PointedGSpace.isIso_suspensionTwist
/--
info: 'TopComb.PointedGSpace.isIso_suspensionTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isIso_suspensionTwist

#check @TopComb.StableHomologyTheory.extension_act_comp
/--
info: 'TopComb.StableHomologyTheory.extension_act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.extension_act_comp

#check @TopComb.StableHomologyTheory.extension_σRep
/--
info: 'TopComb.StableHomologyTheory.extension_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.extension_σRep

#check @TopComb.StableHomologyTheory.extension_σ
/--
info: 'TopComb.StableHomologyTheory.extension_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.extension_σ

#check @TopComb.StableHomologyTheory.stemMap_σRep_stemClass
/--
info: 'TopComb.StableHomologyTheory.stemMap_σRep_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemMap_σRep_stemClass

#check @TopComb.StableHomologyTheory.stemMap_σRep
/--
info: 'TopComb.StableHomologyTheory.stemMap_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemMap_σRep

#check @TopComb.StableHomologyTheory.stemMap_σ_stemClass
/--
info: 'TopComb.StableHomologyTheory.stemMap_σ_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemMap_σ_stemClass

#check @TopComb.StableHomologyTheory.stemMap_σ
/--
info: 'TopComb.StableHomologyTheory.stemMap_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.stemMap_σ

#check @TopComb.StableCohomologyTheory.extension_act_comp
/--
info: 'TopComb.StableCohomologyTheory.extension_act_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.extension_act_comp

#check @TopComb.StableCohomologyTheory.extension_σRep
/--
info: 'TopComb.StableCohomologyTheory.extension_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.extension_σRep

#check @TopComb.StableCohomologyTheory.extension_σ
/--
info: 'TopComb.StableCohomologyTheory.extension_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.extension_σ

#check @TopComb.StableCohomologyTheory.stemMap_σRep_stemClass
/--
info: 'TopComb.StableCohomologyTheory.stemMap_σRep_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stemMap_σRep_stemClass

#check @TopComb.StableCohomologyTheory.stemMap_σRep
/--
info: 'TopComb.StableCohomologyTheory.stemMap_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stemMap_σRep

#check @TopComb.StableCohomologyTheory.stemMap_σ_stemClass
/--
info: 'TopComb.StableCohomologyTheory.stemMap_σ_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stemMap_σ_stemClass

#check @TopComb.StableCohomologyTheory.stemMap_σ
/--
info: 'TopComb.StableCohomologyTheory.stemMap_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.stemMap_σ

#check @TopComb.StableExtension.transfer
/--
info: 'TopComb.StableExtension.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer

#check @TopComb.StableExtension.transfer_eq
/--
info: 'TopComb.StableExtension.transfer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_eq

#check @TopComb.StableExtension.transfer_of_injective
/--
info: 'TopComb.StableExtension.transfer_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_of_injective

#check @TopComb.StableExtension.transfer_id
/--
info: 'TopComb.StableExtension.transfer_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_id

#check @TopComb.CollapseData.exists_common
/--
info: 'TopComb.CollapseData.exists_common' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.exists_common

#check @TopComb.StableExtension.transfer_comp
/--
info: 'TopComb.StableExtension.transfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_comp

#check @TopComb.StableExtension.transfer_naturality
/--
info: 'TopComb.StableExtension.transfer_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_naturality

#check @TopComb.StableExtension.map_comp_transfer
/--
info: 'TopComb.StableExtension.map_comp_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.map_comp_transfer

#check @TopComb.StableExtension.map_comp_transfer_of_injective
/--
info: 'TopComb.StableExtension.map_comp_transfer_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.map_comp_transfer_of_injective

#check @TopComb.StableExtension.map_comp_transfer_of_disjoint
/--
info: 'TopComb.StableExtension.map_comp_transfer_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.map_comp_transfer_of_disjoint

#check @TopComb.StableExtension.transfer_comp_map_add
/--
info: 'TopComb.StableExtension.transfer_comp_map_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableExtension.transfer_comp_map_add

#check @TopComb.elementary_of_isPullback
/--
info: 'TopComb.elementary_of_isPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.elementary_of_isPullback

#check @TopComb.bijective_prod_of_relations
/--
info: 'TopComb.bijective_prod_of_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_prod_of_relations

#check @TopComb.StableHomologyTheory.mackeyFunctor
/--
info: 'TopComb.StableHomologyTheory.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.mackeyFunctor

#check @TopComb.StableCohomologyTheory.mackeyFunctor
/--
info: 'TopComb.StableCohomologyTheory.mackeyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.mackeyFunctor

#check @TopComb.CollapseData.ofPoints
/--
info: 'TopComb.CollapseData.ofPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.ofPoints

#check @TopComb.CollapseData.isHomotopicId_ofPoints
/--
info: 'TopComb.CollapseData.isHomotopicId_ofPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.isHomotopicId_ofPoints

#check @TopComb.CollapseData.SmallCopy
/--
info: 'TopComb.CollapseData.SmallCopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.SmallCopy

#check @TopComb.CollapseData.instFiniteSmallCopy
/--
info: 'TopComb.CollapseData.instFiniteSmallCopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.instFiniteSmallCopy

#check @TopComb.CollapseData.smallCopyEquiv
/--
info: 'TopComb.CollapseData.smallCopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.smallCopyEquiv

#check @TopComb.CollapseData.instMulActionSmallCopyOfFinite
/--
info: 'TopComb.CollapseData.instMulActionSmallCopyOfFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.instMulActionSmallCopyOfFinite

#check @TopComb.CollapseData.smallCopyEquiv_symm_smul
/--
info: 'TopComb.CollapseData.smallCopyEquiv_symm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.smallCopyEquiv_symm_smul

#check @TopComb.CollapseData.permRep
/--
info: 'TopComb.CollapseData.permRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.permRep

#check @TopComb.CollapseData.permPoints
/--
info: 'TopComb.CollapseData.permPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.permPoints

#check @TopComb.CollapseData.idData
/--
info: 'TopComb.CollapseData.idData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.idData

#check @TopComb.CollapseData.isHomotopicId_idData
/--
info: 'TopComb.CollapseData.isHomotopicId_idData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.isHomotopicId_idData

#check @TopComb.CollapseData.comp
/--
info: 'TopComb.CollapseData.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.comp

#check @TopComb.CollapseData.IsHomotopicId.comp
/--
info: 'TopComb.CollapseData.IsHomotopicId.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.IsHomotopicId.comp

#check @TopComb.CollapseData.pullback
/--
info: 'TopComb.CollapseData.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.pullback

#check @TopComb.CollapseData.IsHomotopicId.pullback
/--
info: 'TopComb.CollapseData.IsHomotopicId.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.IsHomotopicId.pullback

#check @TopComb.CollapseData.transferMap_idData
/--
info: 'TopComb.CollapseData.transferMap_idData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_idData

#check @TopComb.CollapseData.transferMap_comp
/--
info: 'TopComb.CollapseData.transferMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_comp

#check @TopComb.CollapseData.map_comp_transferMap
/--
info: 'TopComb.CollapseData.map_comp_transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.map_comp_transferMap

#check @TopComb.CollapseData.sphereProd
/--
info: 'TopComb.CollapseData.sphereProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd

#check @TopComb.CollapseData.sphereProd_wedge
/--
info: 'TopComb.CollapseData.sphereProd_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_wedge

#check @TopComb.CollapseData.sphereProd_sphereAdd
/--
info: 'TopComb.CollapseData.sphereProd_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_sphereAdd

#check @TopComb.CollapseData.sphereProd_infty
/--
info: 'TopComb.CollapseData.sphereProd_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_infty

#check @TopComb.CollapseData.continuous_sphereProd
/--
info: 'TopComb.CollapseData.continuous_sphereProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.continuous_sphereProd

#check @TopComb.CollapseData.sphereProd_smul
/--
info: 'TopComb.CollapseData.sphereProd_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_smul

#check @TopComb.CollapseData.sphereProd_id
/--
info: 'TopComb.CollapseData.sphereProd_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_id

#check @TopComb.CollapseData.sphereProd_disjoint
/--
info: 'TopComb.CollapseData.sphereProd_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sphereProd_disjoint

#check @TopComb.CollapseData.prodRight
/--
info: 'TopComb.CollapseData.prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.prodRight

#check @TopComb.CollapseData.prodLeft
/--
info: 'TopComb.CollapseData.prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.prodLeft

#check @TopComb.CollapseData.IsHomotopicId.prodRight
/--
info: 'TopComb.CollapseData.IsHomotopicId.prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.IsHomotopicId.prodRight

#check @TopComb.CollapseData.transferMap_prodLeft_homotopic
/--
info: 'TopComb.CollapseData.transferMap_prodLeft_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferMap_prodLeft_homotopic

#check @TopComb.SetSuspension.hom_ext₂
/--
info: 'TopComb.SetSuspension.hom_ext₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetSuspension.hom_ext₂

#check @TopComb.CollapseData.transferHom
/--
info: 'TopComb.CollapseData.transferHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.transferHom

#check @TopComb.CollapseData.sumHom_comp_transferHom
/--
info: 'TopComb.CollapseData.sumHom_comp_transferHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sumHom_comp_transferHom

#check @TopComb.CollapseData.sumHom_comp_prodRight
/--
info: 'TopComb.CollapseData.sumHom_comp_prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sumHom_comp_prodRight

#check @TopComb.CollapseData.sumHom_comp_prodLeft
/--
info: 'TopComb.CollapseData.sumHom_comp_prodLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CollapseData.sumHom_comp_prodLeft

#check @TopComb.DegreePair
/--
info: 'TopComb.DegreePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair

#check @TopComb.DegreePair.Classes
/--
info: 'TopComb.DegreePair.Classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.Classes

#check @TopComb.DegreeHom
/--
info: 'TopComb.DegreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom

#check @TopComb.DegreeHom.A
/--
info: 'TopComb.DegreeHom.A' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.A

#check @TopComb.DegreeHom.φ
/--
info: 'TopComb.DegreeHom.φ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.φ

#check @TopComb.DegreeHom.ψ
/--
info: 'TopComb.DegreeHom.ψ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.ψ

#check @TopComb.GradedRep.smulCommClass
/--
info: 'TopComb.GradedRep.smulCommClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep.smulCommClass

#check @TopComb.SumIso.precomp
/--
info: 'TopComb.SumIso.precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.precomp

#check @TopComb.SumIso.precomp_lin
/--
info: 'TopComb.SumIso.precomp_lin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.precomp_lin

#check @TopComb.SumIso.precompRight
/--
info: 'TopComb.SumIso.precompRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.precompRight

#check @TopComb.SumIso.exists_congr
/--
info: 'TopComb.SumIso.exists_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.exists_congr

#check @TopComb.DegreeHom.shift
/--
info: 'TopComb.DegreeHom.shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.shift

#check @TopComb.DegreeHom.bijective_shift
/--
info: 'TopComb.DegreeHom.bijective_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.bijective_shift

#check @TopComb.DegreeHom.shift_eq
/--
info: 'TopComb.DegreeHom.shift_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.shift_eq

#check @TopComb.DegreeHom.exists_comp
/--
info: 'TopComb.DegreeHom.exists_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.exists_comp

#check @TopComb.GradedRep.degree
/--
info: 'TopComb.GradedRep.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRep.degree

#check @TopComb.SumIso.degree_add
/--
info: 'TopComb.SumIso.degree_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.degree_add

#check @TopComb.SumIso.nonempty_of_degree
/--
info: 'TopComb.SumIso.nonempty_of_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SumIso.nonempty_of_degree

#check @TopComb.DegreePair.degree
/--
info: 'TopComb.DegreePair.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.degree

#check @TopComb.DegreePair.exists_degree_eq
/--
info: 'TopComb.DegreePair.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.exists_degree_eq

#check @TopComb.DegreePair.exists_common
/--
info: 'TopComb.DegreePair.exists_common' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.exists_common

#check @TopComb.DegreePair.transition
/--
info: 'TopComb.DegreePair.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.transition

#check @TopComb.DegreeHom.degree_eq
/--
info: 'TopComb.DegreeHom.degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHom.degree_eq

#check @TopComb.DegreePair.transition_spec
/--
info: 'TopComb.DegreePair.transition_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.transition_spec

#check @TopComb.DegreePair.eq_transition
/--
info: 'TopComb.DegreePair.eq_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.eq_transition

#check @TopComb.DegreePair.transition_refl
/--
info: 'TopComb.DegreePair.transition_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.transition_refl

#check @TopComb.DegreePair.transition_trans
/--
info: 'TopComb.DegreePair.transition_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.transition_trans

#check @TopComb.DegreePair.transition_map
/--
info: 'TopComb.DegreePair.transition_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.transition_map

#check @TopComb.Marking
/--
info: 'TopComb.Marking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking

#check @TopComb.Marking.rep
/--
info: 'TopComb.Marking.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking.rep

#check @TopComb.Marking.iso
/--
info: 'TopComb.Marking.iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking.iso

#check @TopComb.Marking.map_smul
/--
info: 'TopComb.Marking.map_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking.map_smul

#check @TopComb.Marking.lin
/--
info: 'TopComb.Marking.lin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking.lin

#check @TopComb.Marking.lin_smul
/--
info: 'TopComb.Marking.lin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Marking.lin_smul

#check @TopComb.DegreePair.pushSum
/--
info: 'TopComb.DegreePair.pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pushSum

#check @TopComb.DegreePair.pushSum_apply
/--
info: 'TopComb.DegreePair.pushSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pushSum_apply

#check @TopComb.DegreePair.pushSum_transition
/--
info: 'TopComb.DegreePair.pushSum_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.pushSum_transition

#check @TopComb.IsWedgeTopology
/--
info: 'TopComb.IsWedgeTopology' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology

#check @TopComb.IsWedgeTopology.continuous
/--
info: 'TopComb.IsWedgeTopology.continuous' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.continuous

#check @TopComb.IsWedgeTopology.exists_eq
/--
info: 'TopComb.IsWedgeTopology.exists_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.exists_eq

#check @TopComb.IsWedgeTopology.isOpen
/--
info: 'TopComb.IsWedgeTopology.isOpen' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.isOpen

#check @TopComb.IsWedgeTopology.isQuotientMap
/--
info: 'TopComb.IsWedgeTopology.isQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.isQuotientMap

#check @TopComb.IsWedgeTopology.smash
/--
info: 'TopComb.IsWedgeTopology.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.smash

#check @TopComb.IsWedgeTopology.exists_finite
/--
info: 'TopComb.IsWedgeTopology.exists_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWedgeTopology.exists_finite

#check @TopComb.PointedEquivariantHomotopic.of_specializes
/--
info: 'TopComb.PointedEquivariantHomotopic.of_specializes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantHomotopic.of_specializes

#check @TopComb.PointedGSpace.isWedgeTopology_wedge
/--
info: 'TopComb.PointedGSpace.isWedgeTopology_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isWedgeTopology_wedge

#check @TopComb.PointedGSpace.isWedgeTopology_suspension
/--
info: 'TopComb.PointedGSpace.isWedgeTopology_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isWedgeTopology_suspension

#check @TopComb.PointedGSpace.wedge_hom_ext
/--
info: 'TopComb.PointedGSpace.wedge_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedge_hom_ext

#check @TopComb.PointedGSpace.wedge_homotopic
/--
info: 'TopComb.PointedGSpace.wedge_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedge_homotopic

#check @TopComb.PointedGSpace.finiteRetract
/--
info: 'TopComb.PointedGSpace.finiteRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract

#check @TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_mem
/--
info: 'TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_mem

#check @TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_notMem
/--
info: 'TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeIncl_comp_finiteRetract_of_notMem

#check @TopComb.PointedGSpace.wedgeProj
/--
info: 'TopComb.PointedGSpace.wedgeProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeProj

#check @TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_self
/--
info: 'TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_self

#check @TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_of_ne
/--
info: 'TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.wedgeIncl_comp_wedgeProj_of_ne

#check @TopComb.PointedGSpace.finiteRetract_insert_homotopic
/--
info: 'TopComb.PointedGSpace.finiteRetract_insert_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_insert_homotopic

#check @TopComb.PointedGSpace.constHom_comp
/--
info: 'TopComb.PointedGSpace.constHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.constHom_comp

#check @TopComb.PointedGSpace.finiteRetract_empty
/--
info: 'TopComb.PointedGSpace.finiteRetract_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_empty

#check @TopComb.PointedGSpace.finiteRetract_comp_wedgeProj
/--
info: 'TopComb.PointedGSpace.finiteRetract_comp_wedgeProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_comp_wedgeProj

#check @TopComb.PointedGSpace.finiteRetract_comp_wedgeProj_of_mem
/--
info: 'TopComb.PointedGSpace.finiteRetract_comp_wedgeProj_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.finiteRetract_comp_wedgeProj_of_mem

#check @TopComb.StableHomologyTheory.isAdditive_of_finiteRetract
/--
info: 'TopComb.StableHomologyTheory.isAdditive_of_finiteRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isAdditive_of_finiteRetract
