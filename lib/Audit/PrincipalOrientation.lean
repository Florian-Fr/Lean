module

import TopComb.TransformationGroups.PrincipalOrbitOrientation

/-! # Axiom audit of the library: orientability of principal and special exceptional orbits

Prints the statements of `TransformationGroups/PrincipalOrientation.lean` and
`TransformationGroups/PrincipalOrbitOrientation.lean` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PrincipalOrientation.lean`.

The statements: local homeomorphisms, open half-spaces, translations and projections of coset
spaces, the slice map `G/H × S → M`, reflections, the orientability of orbits whose isotropy group
acts trivially on a slice, the nonorientability of orbits whose isotropy group acts on a slice
through a reflection, and their forms for principal and special exceptional orbits of locally
smooth actions and for orthogonal actions on `ℝᵐ` (Bredon, *Introduction to Compact
Transformation Groups*, Proposition IV.3.11). -/

#check TopComb.isOpenEmbedding_domRestrict_of_injOn
/-- info: 'TopComb.isOpenEmbedding_domRestrict_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_domRestrict_of_injOn

#check TopComb.Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict
/-- info: 'TopComb.Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict

#check TopComb.exists_isOpenEmbedding_domRestrict_prodMap
/-- info: 'TopComb.exists_isOpenEmbedding_domRestrict_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_domRestrict_prodMap

#check TopComb.halfSpaceHomeomorph
/-- info: 'TopComb.halfSpaceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSpaceHomeomorph

#check TopComb.quotientRightMulHomeomorph
/-- info: 'TopComb.quotientRightMulHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientRightMulHomeomorph

#check TopComb.quotientRightMulHomeomorph_mk
/-- info: 'TopComb.quotientRightMulHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientRightMulHomeomorph_mk

#check TopComb.continuous_quotientMapOfLE
/-- info: 'TopComb.continuous_quotientMapOfLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quotientMapOfLE

#check TopComb.isOpenMap_quotientMapOfLE
/-- info: 'TopComb.isOpenMap_quotientMapOfLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_quotientMapOfLE

#check TopComb.IsSlice.isOpenMap_smul
/-- info: 'TopComb.IsSlice.isOpenMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpenMap_smul

#check TopComb.sliceQuotientMap
/-- info: 'TopComb.sliceQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceQuotientMap

#check TopComb.sliceQuotientMap_mk
/-- info: 'TopComb.sliceQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceQuotientMap_mk

#check TopComb.sliceQuotientMap_comp
/-- info: 'TopComb.sliceQuotientMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceQuotientMap_comp

#check TopComb.isOpenQuotientMap_prodMap_mk
/-- info: 'TopComb.isOpenQuotientMap_prodMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_prodMap_mk

#check TopComb.continuous_sliceQuotientMap
/-- info: 'TopComb.continuous_sliceQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sliceQuotientMap

#check TopComb.IsSlice.isOpenMap_sliceQuotientMap
/-- info: 'TopComb.IsSlice.isOpenMap_sliceQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpenMap_sliceQuotientMap

#check TopComb.IsSlice.exists_of_sliceQuotientMap_eq
/-- info: 'TopComb.IsSlice.exists_of_sliceQuotientMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_of_sliceQuotientMap_eq

#check TopComb.IsSlice.isOpenEmbedding_sliceQuotientMap
/-- info: 'TopComb.IsSlice.isOpenEmbedding_sliceQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpenEmbedding_sliceQuotientMap

#check TopComb.t2Space_quotient_stabilizer
/-- info: 'TopComb.t2Space_quotient_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_quotient_stabilizer

#check TopComb.secondCountableTopology_quotient_stabilizer
/-- info: 'TopComb.secondCountableTopology_quotient_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_quotient_stabilizer

#check TopComb.isOrientable_orbit_of_isSlice
/-- info: 'TopComb.isOrientable_orbit_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_orbit_of_isSlice

#check TopComb.unitReflection
/-- info: 'TopComb.unitReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitReflection

#check TopComb.unitReflection_apply
/-- info: 'TopComb.unitReflection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitReflection_apply

#check TopComb.inner_unitReflection
/-- info: 'TopComb.inner_unitReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_unitReflection

#check TopComb.unitReflection_self
/-- info: 'TopComb.unitReflection_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitReflection_self

#check TopComb.unitReflection_of_inner_eq_zero
/-- info: 'TopComb.unitReflection_of_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitReflection_of_inner_eq_zero

#check TopComb.not_isOrientable_orbit_of_isSlice
/-- info: 'TopComb.not_isOrientable_orbit_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isOrientable_orbit_of_isSlice

#check TopComb.exists_unitReflection_of_finrank_orthogonalFixed
/-- info: 'TopComb.exists_unitReflection_of_finrank_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitReflection_of_finrank_orthogonalFixed

#check TopComb.exists_isLocallyEuclidean_orbit
/-- info: 'TopComb.exists_isLocallyEuclidean_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclidean_orbit

#check TopComb.IsPrincipalOrbit.isOrientable_orbit
/-- info: 'TopComb.IsPrincipalOrbit.isOrientable_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalOrbit.isOrientable_orbit

#check TopComb.IsSpecialExceptionalOrbit.not_isOrientable_orbit
/-- info: 'TopComb.IsSpecialExceptionalOrbit.not_isOrientable_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialExceptionalOrbit.not_isOrientable_orbit

#check TopComb.Cech.isOrientable_of_homeomorph_euclideanSpace
/-- info: 'TopComb.Cech.isOrientable_of_homeomorph_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_homeomorph_euclideanSpace

#check TopComb.Cech.isOrientable_euclideanSpace
/-- info: 'TopComb.Cech.isOrientable_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_euclideanSpace

#check TopComb.isOrientable_orbit_orthogonal
/-- info: 'TopComb.isOrientable_orbit_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_orbit_orthogonal
