module

import TopComb.EquivariantHomotopy.LocalizationFamilies.CofinalExistence
import TopComb.EquivariantHomotopy.LocalizationFamilies.InfiniteSphere
import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationExcision
import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationPairs

/-! The localization of additive stable equivariant homology theories at Euler classes and homology
with families: each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check TopComb.StableHomologyTheory.IsAdditive.sigma_induction
/--
info: 'TopComb.StableHomologyTheory.IsAdditive.sigma_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsAdditive.sigma_induction

#check TopComb.StableHomologyTheory.exact_map_coneIncl
/--
info: 'TopComb.StableHomologyTheory.exact_map_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_map_coneIncl

#check TopComb.StableHomologyTheory.exact_coneIncl_collapse
/--
info: 'TopComb.StableHomologyTheory.exact_coneIncl_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_coneIncl_collapse

#check TopComb.StableHomologyTheory.exact_collapse_suspension
/--
info: 'TopComb.StableHomologyTheory.exact_collapse_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_collapse_suspension

#check TopComb.StableHomologyTheory.IsEulerAcyclic.of_exhaustion
/--
info: 'TopComb.StableHomologyTheory.IsEulerAcyclic.of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsEulerAcyclic.of_exhaustion

#check TopComb.StableHomologyTheory.IsEulerAcyclic.of_isFamilyNumerable
/--
info: 'TopComb.StableHomologyTheory.IsEulerAcyclic.of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.IsEulerAcyclic.of_isFamilyNumerable

#check TopComb.StableHomologyTheory.bijective_euler_relSmash
/--
info: 'TopComb.StableHomologyTheory.bijective_euler_relSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_euler_relSmash

#check TopComb.StableHomologyTheory.exact_proj_point
/--
info: 'TopComb.StableHomologyTheory.exact_proj_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_proj_point

#check TopComb.StableHomologyTheory.exact_point_familyBoundary
/--
info: 'TopComb.StableHomologyTheory.exact_point_familyBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_point_familyBoundary

#check TopComb.StableHomologyTheory.exact_familyBoundary_lineProj
/--
info: 'TopComb.StableHomologyTheory.exact_familyBoundary_lineProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_familyBoundary_lineProj

#check TopComb.StableHomologyTheory.isEulerAcyclic_sub
/--
info: 'TopComb.StableHomologyTheory.isEulerAcyclic_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.isEulerAcyclic_sub

#check TopComb.StableHomologyTheory.localizationFamilyEquiv
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_toLocalizedPiece

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_naturality
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_naturality

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_congr
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_congr

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_unique
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_unique

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_susp
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_susp

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_lineSusp
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_lineSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_lineSusp

#check TopComb.StableHomologyTheory.exact_localizedPieceMap
/--
info: 'TopComb.StableHomologyTheory.exact_localizedPieceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_localizedPieceMap

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_pairBoundary
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_pairBoundary

#check TopComb.StableHomologyTheory.localizedPairBoundary_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheory.localizedPairBoundary_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizedPairBoundary_toLocalizedPiece

#check TopComb.StableHomologyTheory.exact_localized_coneIncl
/--
info: 'TopComb.StableHomologyTheory.exact_localized_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_localized_coneIncl

#check TopComb.StableHomologyTheory.exact_localized_pairBoundary
/--
info: 'TopComb.StableHomologyTheory.exact_localized_pairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_localized_pairBoundary

#check TopComb.StableHomologyTheory.exact_localizedPairBoundary_map
/--
info: 'TopComb.StableHomologyTheory.exact_localizedPairBoundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_localizedPairBoundary_map

#check TopComb.StableHomologyTheory.exact_family_coneIncl
/--
info: 'TopComb.StableHomologyTheory.exact_family_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_family_coneIncl

#check TopComb.StableHomologyTheory.exact_familyPairBoundary
/--
info: 'TopComb.StableHomologyTheory.exact_familyPairBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_familyPairBoundary

#check TopComb.StableHomologyTheory.exact_familyPairBoundary_map
/--
info: 'TopComb.StableHomologyTheory.exact_familyPairBoundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_familyPairBoundary_map

#check TopComb.StableHomologyTheory.exact_proj_toLocalizedPiece
/--
info: 'TopComb.StableHomologyTheory.exact_proj_toLocalizedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_proj_toLocalizedPiece

#check TopComb.StableHomologyTheory.exact_toLocalizedPiece_boundary
/--
info: 'TopComb.StableHomologyTheory.exact_toLocalizedPiece_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_toLocalizedPiece_boundary

#check TopComb.StableHomologyTheory.exact_boundary_proj
/--
info: 'TopComb.StableHomologyTheory.exact_boundary_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exact_boundary_proj

#check TopComb.StableHomologyTheory.localizationBoundary_naturality
/--
info: 'TopComb.StableHomologyTheory.localizationBoundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationBoundary_naturality

#check TopComb.StableHomologyTheory.localizationFamilyEquiv_frac
/--
info: 'TopComb.StableHomologyTheory.localizationFamilyEquiv_frac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.localizationFamilyEquiv_frac

#check TopComb.StableHomologyTheory.sphereFamilyEquiv
/--
info: 'TopComb.StableHomologyTheory.sphereFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereFamilyEquiv

#check TopComb.StableHomologyTheory.sphereFamilyEquiv_of
/--
info: 'TopComb.StableHomologyTheory.sphereFamilyEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereFamilyEquiv_of

#check TopComb.StableHomologyTheory.sphereUnionEquiv
/--
info: 'TopComb.StableHomologyTheory.sphereUnionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereUnionEquiv

#check TopComb.StableHomologyTheory.sphereUnionEquiv_of
/--
info: 'TopComb.StableHomologyTheory.sphereUnionEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.sphereUnionEquiv_of

#check TopComb.StableHomologyTheory.bijective_map_smashHom_of_isFamilyExcisive
/--
info: 'TopComb.StableHomologyTheory.bijective_map_smashHom_of_isFamilyExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_map_smashHom_of_isFamilyExcisive

#check TopComb.StableHomologyTheory.bijective_map_smashHom_localizedSub
/--
info: 'TopComb.StableHomologyTheory.bijective_map_smashHom_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_map_smashHom_localizedSub

#check TopComb.StableHomologyTheory.bijective_localizedPieceMap_localizedSub
/--
info: 'TopComb.StableHomologyTheory.bijective_localizedPieceMap_localizedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.bijective_localizedPieceMap_localizedSub

#check TopComb.isFamilyStable_top
/--
info: 'TopComb.isFamilyStable_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyStable_top

#check TopComb.IsFamilyNumerable.exists_exhaustion
/--
info: 'TopComb.IsFamilyNumerable.exists_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.exists_exhaustion

#check TopComb.RelSmash.homotopic_of
/--
info: 'TopComb.RelSmash.homotopic_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelSmash.homotopic_of

#check TopComb.GHomologyTheory.bijective_relative_of_isFamilyExcisive
/--
info: 'TopComb.GHomologyTheory.bijective_relative_of_isFamilyExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_relative_of_isFamilyExcisive

#check TopComb.GHomologyTheory.bijective_relative_isotropyComplement
/--
info: 'TopComb.GHomologyTheory.bijective_relative_isotropyComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_relative_isotropyComplement

#check TopComb.RelGCWComplex.nonempty_relGCWComplex_skeletonLT
/--
info: 'TopComb.RelGCWComplex.nonempty_relGCWComplex_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.nonempty_relGCWComplex_skeletonLT

#check TopComb.RelGCWComplex.isFamilyNumerable_compl
/--
info: 'TopComb.RelGCWComplex.isFamilyNumerable_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFamilyNumerable_compl

#check TopComb.RelGCWComplex.isFamilyExcisive_base
/--
info: 'TopComb.RelGCWComplex.isFamilyExcisive_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFamilyExcisive_base

#check TopComb.BorelSmith.Adams.linearIndependent_character_cls
/--
info: 'TopComb.BorelSmith.Adams.linearIndependent_character_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelSmith.Adams.linearIndependent_character_cls

#check TopComb.ComplexRep.exists_isIsomorphic_prod_of_injective
/--
info: 'TopComb.ComplexRep.exists_isIsomorphic_prod_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.exists_isIsomorphic_prod_of_injective

#check TopComb.CofinalSequence.nonempty
/--
info: 'TopComb.CofinalSequence.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.nonempty

#check TopComb.CofinalSequence.isQuotientMap_incl
/--
info: 'TopComb.CofinalSequence.isQuotientMap_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isQuotientMap_incl

#check TopComb.CofinalSequence.continuous_prod_iff
/--
info: 'TopComb.CofinalSequence.continuous_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.continuous_prod_iff

#check TopComb.CofinalSequence.subgroupContractible_sphere
/--
info: 'TopComb.CofinalSequence.subgroupContractible_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.subgroupContractible_sphere

#check TopComb.CofinalSequence.isFamilyNumerable_sphere
/--
info: 'TopComb.CofinalSequence.isFamilyNumerable_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyNumerable_sphere

#check TopComb.CofinalSequence.isFamilyClassifying_disk
/--
info: 'TopComb.CofinalSequence.isFamilyClassifying_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyClassifying_disk

#check TopComb.CofinalSequence.isFamilyClassifying_sphere
/--
info: 'TopComb.CofinalSequence.isFamilyClassifying_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyClassifying_sphere

#check TopComb.CofinalSequence.isGCofibration_unionPair
/--
info: 'TopComb.CofinalSequence.isGCofibration_unionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isGCofibration_unionPair

#check TopComb.CofinalSequence.isFamilyPair_unionPair
/--
info: 'TopComb.CofinalSequence.isFamilyPair_unionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CofinalSequence.isFamilyPair_unionPair
