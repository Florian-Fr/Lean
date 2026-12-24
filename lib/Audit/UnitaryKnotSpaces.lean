module

import TopComb.TransformationGroups.UnitaryKnotSpaces.Orientation

/-! # Axiom audit of the library: spaces over contractible manifolds with the groups `U(n)`, `Sp(n)`

Prints the main statements of `TopComb/TransformationGroups/UnitaryKnotSpaces`, used for Exercise
V.6 of Bredon's *Introduction to Compact Transformation Groups*, and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/UnitaryKnotSpaces.lean`. -/

#check TopComb.UnitaryKnot.exists_two_classes
/-- info: 'TopComb.UnitaryKnot.exists_two_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_two_classes

#check TopComb.UnitaryKnot.isLocallySmooth_iff
/-- info: 'TopComb.UnitaryKnot.isLocallySmooth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.isLocallySmooth_iff

#check TopComb.UnitaryKnot.equivalent_iff_linkDegree
/-- info: 'TopComb.UnitaryKnot.equivalent_iff_linkDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.equivalent_iff_linkDegree

#check TopComb.UnitaryKnot.equivalent_comap_iff
/-- info: 'TopComb.UnitaryKnot.equivalent_comap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.equivalent_comap_iff

#check TopComb.UnitaryKnot.equivalent_comap_reflect_iff
/-- info: 'TopComb.UnitaryKnot.equivalent_comap_reflect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.equivalent_comap_reflect_iff

#check TopComb.UnitaryKnot.exists_conj_homeomorph
/-- info: 'TopComb.UnitaryKnot.exists_conj_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_conj_homeomorph

#check TopComb.UnitaryKnot.IsGramFamily.equivalent_iff
/-- info: 'TopComb.UnitaryKnot.IsGramFamily.equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.IsGramFamily.equivalent_iff

#check TopComb.UnitaryKnot.exists_equivalent_gramSpace
/-- info: 'TopComb.UnitaryKnot.exists_equivalent_gramSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_equivalent_gramSpace

#check TopComb.UnitaryKnot.exists_isGramFamily
/-- info: 'TopComb.UnitaryKnot.exists_isGramFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_isGramFamily

#check TopComb.UnitaryKnot.exists_isLinearSlice_flat
/-- info: 'TopComb.UnitaryKnot.exists_isLinearSlice_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_isLinearSlice_flat

#check TopComb.UnitaryKnot.exists_isLinearSlice_boundary
/-- info: 'TopComb.UnitaryKnot.exists_isLinearSlice_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_isLinearSlice_boundary

#check TopComb.UnitaryKnot.exists_isLinearSlice_interior
/-- info: 'TopComb.UnitaryKnot.exists_isLinearSlice_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_isLinearSlice_interior

#check TopComb.UnitaryKnot.exists_rightInverse_angle
/-- info: 'TopComb.UnitaryKnot.exists_rightInverse_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.exists_rightInverse_angle

#check TopComb.UnitaryKnot.intHomologyEquivalence_linkMap
/-- info: 'TopComb.UnitaryKnot.intHomologyEquivalence_linkMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.intHomologyEquivalence_linkMap

#check TopComb.UnitaryKnot.homotopic_iff_linkDegree
/-- info: 'TopComb.UnitaryKnot.homotopic_iff_linkDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.homotopic_iff_linkDegree

#check TopComb.UnitaryKnot.isUnit_linkDegree
/-- info: 'TopComb.UnitaryKnot.isUnit_linkDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryKnot.isUnit_linkDegree

#check TopComb.IntHomologyEquivalence.bijective_comp
/-- info: 'TopComb.IntHomologyEquivalence.bijective_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntHomologyEquivalence.bijective_comp

#check TopComb.RelGCWComplex.exists_extension
/-- info: 'TopComb.RelGCWComplex.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extension

#check TopComb.RelGCWComplex.exists_homotopy_extension
/-- info: 'TopComb.RelGCWComplex.exists_homotopy_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_extension
