module

import TopComb.TransformationGroups.MaximalTori
import TopComb.TransformationGroups.SectionNaturality

/-! # Axiom audit of the library: centralizers of tori and naturality of sections

Prints the statements on the centralizer of a torus in a compact connected Lie group
(Corollary 0.6.8 of Bredon's *Introduction to Compact Transformation Groups*) and on the naturality
of the sections of Theorem II.5.13, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Centralizer.lean`. -/

#check TopComb.Lie.IsTorus.centralizer_eq_iUnion
/-- info: 'TopComb.Lie.IsTorus.centralizer_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lie.IsTorus.centralizer_eq_iUnion

#check TopComb.Lie.IsTorus.isConnected_centralizer
/-- info: 'TopComb.Lie.IsTorus.isConnected_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lie.IsTorus.isConnected_centralizer

#check TopComb.Lie.IsTorus.connectedComponentIn_normalizer_subset_centralizer
/-- info: 'TopComb.Lie.IsTorus.connectedComponentIn_normalizer_subset_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lie.IsTorus.connectedComponentIn_normalizer_subset_centralizer

#check TopComb.Lie.IsTorus.centralizer_eq_connectedComponentIn
/-- info: 'TopComb.Lie.IsTorus.centralizer_eq_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lie.IsTorus.centralizer_eq_connectedComponentIn

#check TopComb.balancedProductMap
/-- info: 'TopComb.balancedProductMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductMap

#check TopComb.balancedProductMap_mk
/-- info: 'TopComb.balancedProductMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductMap_mk

#check TopComb.continuous_balancedProductMap
/-- info: 'TopComb.continuous_balancedProductMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_balancedProductMap

#check TopComb.orbitRelQuotientMap
/-- info: 'TopComb.orbitRelQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelQuotientMap

#check TopComb.orbitRelQuotientMap_mk
/-- info: 'TopComb.orbitRelQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelQuotientMap_mk

#check TopComb.continuous_orbitRelQuotientMap
/-- info: 'TopComb.continuous_orbitRelQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orbitRelQuotientMap

#check TopComb.fixedMap
/-- info: 'TopComb.fixedMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMap

#check TopComb.coe_fixedMap
/-- info: 'TopComb.coe_fixedMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_fixedMap

#check TopComb.fixedMap_smul
/-- info: 'TopComb.fixedMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedMap_smul

#check TopComb.continuous_fixedMap
/-- info: 'TopComb.continuous_fixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedMap

#check TopComb.section_eq_of_mk_eq
/-- info: 'TopComb.section_eq_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.section_eq_of_mk_eq

#check TopComb.section_comp_left
/-- info: 'TopComb.section_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.section_comp_left

#check TopComb.section_comp_right
/-- info: 'TopComb.section_comp_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.section_comp_right
