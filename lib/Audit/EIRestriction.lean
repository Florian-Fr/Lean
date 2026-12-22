module

import TopComb.Algebra.CategoryModules.EIRestrictionFinite
import TopComb.Algebra.CategoryModules.EIRestrictionKTheory

/-! Admissible restriction, Whitehead classes and the restriction matrix. -/

#check @TopComb.irrIndices
/--
info: 'TopComb.irrIndices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irrIndices

#check @TopComb.KAdmissible
/--
info: 'TopComb.KAdmissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible

#check @TopComb.restrictionBasisMap
/--
info: 'TopComb.restrictionBasisMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasisMap

#check @TopComb.HasRestrictionBasis
/--
info: 'TopComb.HasRestrictionBasis' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasRestrictionBasis

#check @TopComb.irrTransport
/--
info: 'TopComb.irrTransport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.irrTransport

#check @TopComb.KAdmissible.finite_orbits
/--
info: 'TopComb.KAdmissible.finite_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.finite_orbits

#check @TopComb.KAdmissible.orbit_bijective
/--
info: 'TopComb.KAdmissible.orbit_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.orbit_bijective

#check @TopComb.KAdmissible.basis_bijective
/--
info: 'TopComb.KAdmissible.basis_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.basis_bijective

#check @TopComb.KAdmissible.hasRestrictionBasis
/--
info: 'TopComb.KAdmissible.hasRestrictionBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.hasRestrictionBasis

#check @TopComb.restrictionBasis_irreducible
/--
info: 'TopComb.restrictionBasis_irreducible' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_irreducible

#check @TopComb.restrictionBasis_irr_cases
/--
info: 'TopComb.restrictionBasis_irr_cases' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_irr_cases

#check @TopComb.restrictionBasis_free
/--
info: 'TopComb.restrictionBasis_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_free

#check @TopComb.restrictionBasis_unique
/--
info: 'TopComb.restrictionBasis_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_unique

#check @TopComb.restrictionBasis_finite
/--
info: 'TopComb.restrictionBasis_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionBasis_finite

#check @TopComb.kAdmissible_iff_restrictionBasis
/--
info: 'TopComb.kAdmissible_iff_restrictionBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_restrictionBasis

#check @TopComb.familyModule
/--
info: 'TopComb.familyModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyModule

#check @TopComb.familyInclusion
/--
info: 'TopComb.familyInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyInclusion

#check @TopComb.familyDesc
/--
info: 'TopComb.familyDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyDesc

#check @TopComb.familyInclusion_desc
/--
info: 'TopComb.familyInclusion_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyInclusion_desc

#check @TopComb.family_hom_ext
/--
info: 'TopComb.family_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.family_hom_ext

#check @TopComb.familySumIso
/--
info: 'TopComb.familySumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySumIso

#check @TopComb.restrictionEvaluation
/--
info: 'TopComb.restrictionEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionEvaluation

#check @TopComb.restrictionEvaluation_isIso
/--
info: 'TopComb.restrictionEvaluation_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionEvaluation_isIso

#check @TopComb.restrictionEvaluation_iff
/--
info: 'TopComb.restrictionEvaluation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictionEvaluation_iff

#check @TopComb.kAdmissible_iff_evaluation
/--
info: 'TopComb.kAdmissible_iff_evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_evaluation

#check @TopComb.KAdmissible.restrictionIso
/--
info: 'TopComb.KAdmissible.restrictionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.restrictionIso

#check @TopComb.KAdmissible.restricted_summand
/--
info: 'TopComb.KAdmissible.restricted_summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.restricted_summand

#check @TopComb.KAdmissible.restriction_free
/--
info: 'TopComb.KAdmissible.restriction_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.restriction_free

#check @TopComb.KAdmissible.restriction_finitelyGenerated
/--
info: 'TopComb.KAdmissible.restriction_finitelyGenerated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.restriction_finitelyGenerated

#check @TopComb.KAdmissible.restriction_projective
/--
info: 'TopComb.KAdmissible.restriction_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.restriction_projective

#check @TopComb.RestrictionCover.factors
/--
info: 'TopComb.RestrictionCover.factors' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.factors

#check @TopComb.RestrictionCover.single_support
/--
info: 'TopComb.RestrictionCover.single_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.single_support

#check @TopComb.RestrictionCover.finite_support
/--
info: 'TopComb.RestrictionCover.finite_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.finite_support

#check @TopComb.RestrictionCover.irreducible_cover
/--
info: 'TopComb.RestrictionCover.irreducible_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.irreducible_cover

#check @TopComb.RestrictionCover.sameOrbit
/--
info: 'TopComb.RestrictionCover.sameOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.sameOrbit

#check @TopComb.RestrictionCover
/--
info: 'TopComb.RestrictionCover' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover

#check @TopComb.RestrictionCover.exists_cover
/--
info: 'TopComb.RestrictionCover.exists_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.exists_cover

#check @TopComb.NoNontrivialUnitNat
/--
info: 'TopComb.NoNontrivialUnitNat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NoNontrivialUnitNat

#check @TopComb.RestrictionCover.At
/--
info: 'TopComb.RestrictionCover.At' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.At

#check @TopComb.RestrictionCover.eval
/--
info: 'TopComb.RestrictionCover.eval' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.eval

#check @TopComb.RestrictionCover.base
/--
info: 'TopComb.RestrictionCover.base' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.base

#check @TopComb.RestrictionCover.pre
/--
info: 'TopComb.RestrictionCover.pre' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.pre

#check @TopComb.RestrictionCover.pre_injective
/--
info: 'TopComb.RestrictionCover.pre_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.pre_injective

#check @TopComb.RestrictionCover.SectionData
/--
info: 'TopComb.RestrictionCover.SectionData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData

#check @TopComb.RestrictionCover.sectionData_nonempty
/--
info: 'TopComb.RestrictionCover.sectionData_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.sectionData_nonempty

#check @TopComb.RestrictionCover.SectionData.fixed
/--
info: 'TopComb.RestrictionCover.SectionData.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.fixed

#check @TopComb.RestrictionCover.SectionData.on_fiber
/--
info: 'TopComb.RestrictionCover.SectionData.on_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.on_fiber

#check @TopComb.RestrictionCover.SectionData.stabilizer
/--
info: 'TopComb.RestrictionCover.SectionData.stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.stabilizer

#check @TopComb.RestrictionCover.TrivialStabilizers
/--
info: 'TopComb.RestrictionCover.TrivialStabilizers' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.TrivialStabilizers

#check @TopComb.RestrictionCover.TrivialStabilizers.unique
/--
info: 'TopComb.RestrictionCover.TrivialStabilizers.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.TrivialStabilizers.unique

#check @TopComb.RestrictionCover.SectionData.base_coeff
/--
info: 'TopComb.RestrictionCover.SectionData.base_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.base_coeff

#check @TopComb.RestrictionCover.SectionData.leading
/--
info: 'TopComb.RestrictionCover.SectionData.leading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.leading

#check @TopComb.RestrictionCover.SectionData.pre_coeff
/--
info: 'TopComb.RestrictionCover.SectionData.pre_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.pre_coeff

#check @TopComb.RestrictionCover.SectionData.intermediate
/--
info: 'TopComb.RestrictionCover.SectionData.intermediate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.intermediate

#check @TopComb.RestrictionCover.SectionData.bijective
/--
info: 'TopComb.RestrictionCover.SectionData.bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.SectionData.bijective

#check @TopComb.kAdmissible_of_projective_restriction
/--
info: 'TopComb.kAdmissible_of_projective_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_of_projective_restriction

#check @TopComb.kAdmissible_of_integral_projective_restriction
/--
info: 'TopComb.kAdmissible_of_integral_projective_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_of_integral_projective_restriction

#check @TopComb.PreservesFiniteFreeRestriction
/--
info: 'TopComb.PreservesFiniteFreeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFiniteFreeRestriction

#check @TopComb.KAdmissible.preservesFiniteFreeRestriction
/--
info: 'TopComb.KAdmissible.preservesFiniteFreeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.preservesFiniteFreeRestriction

#check @TopComb.PreservesFiniteFreeRestriction.representable
/--
info: 'TopComb.PreservesFiniteFreeRestriction.representable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesFiniteFreeRestriction.representable

#check @TopComb.kAdmissible_iff_integral_restriction
/--
info: 'TopComb.kAdmissible_iff_integral_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_integral_restriction

#check @TopComb.noNontrivialUnitNat_int
/--
info: 'TopComb.noNontrivialUnitNat_int' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.noNontrivialUnitNat_int

#check @TopComb.kAdmissible_iff_preservesFiniteFreeRestriction
/--
info: 'TopComb.kAdmissible_iff_preservesFiniteFreeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_preservesFiniteFreeRestriction

#check @TopComb.point_free_family
/--
info: 'TopComb.point_free_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.point_free_family

#check @TopComb.RestrictionCover.finite_irreducibles
/--
info: 'TopComb.RestrictionCover.finite_irreducibles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionCover.finite_irreducibles

#check @TopComb.IrrRank.Arrows
/--
info: 'TopComb.IrrRank.Arrows' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.Arrows

#check @TopComb.IrrRank.toOrbits
/--
info: 'TopComb.IrrRank.toOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.toOrbits

#check @TopComb.IrrRank.toOrbits_single
/--
info: 'TopComb.IrrRank.toOrbits_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.toOrbits_single

#check @TopComb.IrrRank.toOrbits_surjective
/--
info: 'TopComb.IrrRank.toOrbits_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.toOrbits_surjective

#check @TopComb.IrrRank.orbit_le
/--
info: 'TopComb.IrrRank.orbit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.orbit_le

#check @TopComb.IrrRank.rank_eq
/--
info: 'TopComb.IrrRank.rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.rank_eq

#check @TopComb.IrrRank.orbit_injective
/--
info: 'TopComb.IrrRank.orbit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.orbit_injective

#check @TopComb.IrrRank.stabilizer
/--
info: 'TopComb.IrrRank.stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IrrRank.stabilizer

#check @TopComb.kAdmissible_iff_finite_irreducibles
/--
info: 'TopComb.kAdmissible_iff_finite_irreducibles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_finite_irreducibles

#check @TopComb.kAdmissible_iff_finite_automorphisms
/--
info: 'TopComb.kAdmissible_iff_finite_automorphisms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kAdmissible_iff_finite_automorphisms

#check @TopComb.BasisSum.copies
/--
info: 'TopComb.BasisSum.copies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.copies

#check @TopComb.BasisSum.ins
/--
info: 'TopComb.BasisSum.ins' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.ins

#check @TopComb.BasisSum.perm
/--
info: 'TopComb.BasisSum.perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.perm

#check @TopComb.BasisSum.ins_perm
/--
info: 'TopComb.BasisSum.ins_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.ins_perm

#check @TopComb.BasisSum.perm_mul
/--
info: 'TopComb.BasisSum.perm_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.perm_mul

#check @TopComb.BasisSum.tailIn
/--
info: 'TopComb.BasisSum.tailIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.tailIn

#check @TopComb.BasisSum.ins_tailIn
/--
info: 'TopComb.BasisSum.ins_tailIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.ins_tailIn

#check @TopComb.BasisSum.delete
/--
info: 'TopComb.BasisSum.delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.delete

#check @TopComb.BasisSum.ins_delete
/--
info: 'TopComb.BasisSum.ins_delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.ins_delete

#check @TopComb.BasisSum.other_delete
/--
info: 'TopComb.BasisSum.other_delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.other_delete

#check @TopComb.BasisSum.tailIn_delete
/--
info: 'TopComb.BasisSum.tailIn_delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.tailIn_delete

#check @TopComb.BasisSum.difference
/--
info: 'TopComb.BasisSum.difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.difference

#check @TopComb.BasisSum.difference_delete
/--
info: 'TopComb.BasisSum.difference_delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.difference_delete

#check @TopComb.BasisSum.deleteSplitting
/--
info: 'TopComb.BasisSum.deleteSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasisSum.deleteSplitting

#check @TopComb.EIKGroup.copiesGen
/--
info: 'TopComb.EIKGroup.copiesGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.copiesGen

#check @TopComb.EIKGroup.singleGen
/--
info: 'TopComb.EIKGroup.singleGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.singleGen

#check @TopComb.EIKGroup.degreeOne_of_whitehead
/--
info: 'TopComb.EIKGroup.degreeOne_of_whitehead' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.degreeOne_of_whitehead

#check @TopComb.EIKGroup.cls_delete
/--
info: 'TopComb.EIKGroup.cls_delete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_delete

#check @TopComb.EIKGroup.cls_swap
/--
info: 'TopComb.EIKGroup.cls_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_swap

#check @TopComb.EIKGroup.cls_perm
/--
info: 'TopComb.EIKGroup.cls_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_perm

#check @TopComb.EIKGroup.cls_diagonal
/--
info: 'TopComb.EIKGroup.cls_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_diagonal

#check @TopComb.EIKGroup.cls_monomial
/--
info: 'TopComb.EIKGroup.cls_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_monomial

#check @TopComb.KAdmissible.orbitEquiv
/--
info: 'TopComb.KAdmissible.orbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.orbitEquiv

#check @TopComb.KAdmissible.orbitFamilyIso
/--
info: 'TopComb.KAdmissible.orbitFamilyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.orbitFamilyIso

#check @TopComb.KAdmissible.orbitSumIso
/--
info: 'TopComb.KAdmissible.orbitSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.orbitSumIso

#check @TopComb.KAdmissible.irreducibleModule_finite_free
/--
info: 'TopComb.KAdmissible.irreducibleModule_finite_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.irreducibleModule_finite_free

#check @TopComb.KAdmissible.ins_orbitSumIso
/--
info: 'TopComb.KAdmissible.ins_orbitSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.ins_orbitSumIso

#check @TopComb.postOrbit
/--
info: 'TopComb.postOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.postOrbit

#check @TopComb.postPerm
/--
info: 'TopComb.postPerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.postPerm

#check @TopComb.postPerm_representative
/--
info: 'TopComb.postPerm_representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.postPerm_representative

#check @TopComb.pointAuto
/--
info: 'TopComb.pointAuto' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointAuto

#check @TopComb.KAdmissible.orbitSumIso_post
/--
info: 'TopComb.KAdmissible.orbitSumIso_post' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KAdmissible.orbitSumIso_post

#check @TopComb.EIKGroup.cls_signed_post
/--
info: 'TopComb.EIKGroup.cls_signed_post' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.cls_signed_post

#check @TopComb.restriction_additive
/--
info: 'TopComb.restriction_additive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restriction_additive

#check @TopComb.EIKGenerator.restrict
/--
info: 'TopComb.EIKGenerator.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGenerator.restrict

#check @TopComb.EIKGroup.eq_zero_of_splitAt
/--
info: 'TopComb.EIKGroup.eq_zero_of_splitAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.eq_zero_of_splitAt

#check @TopComb.EIKGroup.restrict_signed_zero
/--
info: 'TopComb.EIKGroup.restrict_signed_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrict_signed_zero

#check @TopComb.EIKGroup.restriction_relations
/--
info: 'TopComb.EIKGroup.restriction_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restriction_relations

#check @TopComb.EIKGroup.restrictionMap
/--
info: 'TopComb.EIKGroup.restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMap

#check @TopComb.EIKGroup.restrictionMap_cls
/--
info: 'TopComb.EIKGroup.restrictionMap_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMap_cls

#check @TopComb.CatTensor.splitIso_natural
/--
info: 'TopComb.CatTensor.splitIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.splitIso_natural

#check @TopComb.CatTensor.bimoduleIsoRight_natural
/--
info: 'TopComb.CatTensor.bimoduleIsoRight_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CatTensor.bimoduleIsoRight_natural

#check @TopComb.splittingRestrictionExtension_natural
/--
info: 'TopComb.splittingRestrictionExtension_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingRestrictionExtension_natural

#check @TopComb.EIKGroup.restrictionEntry
/--
info: 'TopComb.EIKGroup.restrictionEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionEntry

#check @TopComb.EIKGroup.restrictionEntry_tensor
/--
info: 'TopComb.EIKGroup.restrictionEntry_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionEntry_tensor

#check @TopComb.EIKGroup.restrictionMatrix
/--
info: 'TopComb.EIKGroup.restrictionMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMatrix

#check @TopComb.EIKGroup.restrictionMatrix_of
/--
info: 'TopComb.EIKGroup.restrictionMatrix_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMatrix_of

#check @TopComb.EIKGroup.restrictionMatrix_commutes
/--
info: 'TopComb.EIKGroup.restrictionMatrix_commutes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMatrix_commutes

#check @TopComb.EIKGroup.restrictionMatrix_coordinates
/--
info: 'TopComb.EIKGroup.restrictionMatrix_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIKGroup.restrictionMatrix_coordinates
