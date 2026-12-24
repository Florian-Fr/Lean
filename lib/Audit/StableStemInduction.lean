module

import TopComb.EquivariantHomotopy.StableStemInduction.EulerMarks
import TopComb.EquivariantHomotopy.StableStemInduction.ProductIndex
import TopComb.EquivariantHomotopy.StableStemInduction.StemInduction
import TopComb.EquivariantHomotopy.StableStemInduction.SubgroupRestriction

/-! # Axiom audit of restriction and induction for stable self-maps of `S⁰`

Prints the definitions and results of `EquivariantHomotopy/StableStemInduction/` (the marks of the
class of a compact `G`-ENR, the extension homomorphism `ω₀ᴴ → ω₀ᴳ`, and the restriction
`ω₀ᴳ → ω₀ᴴ`, after T. tom Dieck, *Transformation Groups*, Sections II.8 and IV.2) and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableStemInduction.lean`.
-/

#check @TopComb.EulerClassGroup.fixedEulerHom
/--
info: 'TopComb.EulerClassGroup.fixedEulerHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedEulerHom

#check @TopComb.EulerClassGroup.fixedEulerHom_of
/--
info: 'TopComb.EulerClassGroup.fixedEulerHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedEulerHom_of

#check @TopComb.EulerClassGroup.eulerChar_fixedPoints_eq_of_of_eq
/--
info: 'TopComb.EulerClassGroup.eulerChar_fixedPoints_eq_of_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerChar_fixedPoints_eq_of_of_eq

#check @TopComb.EulerClassGroup.burnsideEquiv
/--
info: 'TopComb.EulerClassGroup.burnsideEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.burnsideEquiv

#check @TopComb.EulerClassGroup.burnsideEquiv_orbitClass
/--
info: 'TopComb.EulerClassGroup.burnsideEquiv_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.burnsideEquiv_orbitClass

#check @TopComb.EulerClassGroup.eulerChar_fixedPoints_quotient
/--
info: 'TopComb.EulerClassGroup.eulerChar_fixedPoints_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.eulerChar_fixedPoints_quotient

#check @TopComb.EulerClassGroup.mark_burnsideEquiv_of
/--
info: 'TopComb.EulerClassGroup.mark_burnsideEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mark_burnsideEquiv_of

#check @TopComb.EulerClassGroup.of_eq_of_iff_fixedPoints
/--
info: 'TopComb.EulerClassGroup.of_eq_of_iff_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.of_eq_of_iff_fixedPoints

#check @TopComb.EulerClassGroup.burnsideEquiv_of
/--
info: 'TopComb.EulerClassGroup.burnsideEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.burnsideEquiv_of

#check @TopComb.stemDegree_retractStemEquiv_of
/--
info: 'TopComb.stemDegree_retractStemEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_retractStemEquiv_of

#check @TopComb.retractStemEquiv_of_eq_iff
/--
info: 'TopComb.retractStemEquiv_of_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractStemEquiv_of_eq_iff

#check @TopComb.subgroupFixedMap
/--
info: 'TopComb.subgroupFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupFixedMap

#check @TopComb.selfMapDegree_subgroupFixedMap_congr
/--
info: 'TopComb.selfMapDegree_subgroupFixedMap_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_subgroupFixedMap_congr

#check @TopComb.SeparatedPoints.collapseMap
/--
info: 'TopComb.SeparatedPoints.collapseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.collapseMap

#check @TopComb.SeparatedPoints.collapseMap_homotopic
/--
info: 'TopComb.SeparatedPoints.collapseMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.collapseMap_homotopic

#check @TopComb.sphereFixedDegree_eq_card_of_collapse
/--
info: 'TopComb.sphereFixedDegree_eq_card_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_card_of_collapse

#check @TopComb.sphereZeroToGroup
/--
info: 'TopComb.sphereZeroToGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereZeroToGroup

#check @TopComb.sphereZeroToSubgroup
/--
info: 'TopComb.sphereZeroToSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereZeroToSubgroup

#check @TopComb.subgroupStemEquiv
/--
info: 'TopComb.subgroupStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupStemEquiv

#check @TopComb.subgroupSmashMap
/--
info: 'TopComb.subgroupSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupSmashMap

#check @TopComb.subgroupStemEquiv_stemClass
/--
info: 'TopComb.subgroupStemEquiv_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupStemEquiv_stemClass

#check @TopComb.stemInduction
/--
info: 'TopComb.stemInduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction

#check @TopComb.stemInduction_symm_res
/--
info: 'TopComb.stemInduction_symm_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_symm_res

#check @TopComb.inducedSuspensionMap
/--
info: 'TopComb.inducedSuspensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSuspensionMap

#check @TopComb.stemTransfer_stableClass
/--
info: 'TopComb.stemTransfer_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemTransfer_stableClass

#check @TopComb.inducedSuspensionMap_of_mem
/--
info: 'TopComb.inducedSuspensionMap_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSuspensionMap_of_mem

#check @TopComb.inducedSuspensionMap_of_forall_notMem
/--
info: 'TopComb.inducedSuspensionMap_of_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSuspensionMap_of_forall_notMem

#check @TopComb.inducedSphereMap
/--
info: 'TopComb.inducedSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereMap

#check @TopComb.inducedSphereMap_of_mem
/--
info: 'TopComb.inducedSphereMap_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereMap_of_mem

#check @TopComb.inducedSphereMap_of_forall_notMem
/--
info: 'TopComb.inducedSphereMap_of_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereMap_of_forall_notMem

#check @TopComb.stemInduction_stemClass
/--
info: 'TopComb.stemInduction_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_stemClass

#check @TopComb.orbitTransferMap
/--
info: 'TopComb.orbitTransferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTransferMap

#check @TopComb.stemResAddHom
/--
info: 'TopComb.stemResAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemResAddHom

#check @TopComb.stemResAddHom_stemClass
/--
info: 'TopComb.stemResAddHom_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemResAddHom_stemClass

#check @TopComb.sphereFixedDegree_res
/--
info: 'TopComb.sphereFixedDegree_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_res

#check @TopComb.stemDegree_stemResAddHom
/--
info: 'TopComb.stemDegree_stemResAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemResAddHom

#check @TopComb.stemRes
/--
info: 'TopComb.stemRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemRes

#check @TopComb.stemRes_stemClass
/--
info: 'TopComb.stemRes_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemRes_stemClass

#check @TopComb.stemDegree_stemRes
/--
info: 'TopComb.stemDegree_stemRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemRes

#check @TopComb.stemRes_stemIndex
/--
info: 'TopComb.stemRes_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemRes_stemIndex

#check @TopComb.stemRes_burnsideStemEquiv
/--
info: 'TopComb.stemRes_burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemRes_burnsideStemEquiv

#check @TopComb.stemInduction_stemRes
/--
info: 'TopComb.stemInduction_stemRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInduction_stemRes
