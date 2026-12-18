module

import TopComb.TransformationGroups.OneTypeExtension

/-! # Axiom audit of the library: equivariant extension for one orbit type

Prints the statements on orbit spaces of paracompact spaces and on extending equivariant maps on
spaces with one orbit type into spaces whose fixed point set is a connected compact polyhedron
(Theorem II.9.3 of Bredon's *Introduction to Compact Transformation Groups*), and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/OneTypeExtension.lean`. -/

#check TopComb.paracompactSpace_orbitRel_quotient
/-- info: 'TopComb.paracompactSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_orbitRel_quotient

#check TopComb.exists_equivariant_extension_of_isOrbitOfType
/-- info: 'TopComb.exists_equivariant_extension_of_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_isOrbitOfType

#check TopComb.associatedFixedMap
/-- info: 'TopComb.associatedFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.associatedFixedMap

#check TopComb.smul_one_coe_eq_iff
/-- info: 'TopComb.smul_one_coe_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_one_coe_eq_iff

#check TopComb.associatedFixedMap_mem
/-- info: 'TopComb.associatedFixedMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.associatedFixedMap_mem

#check TopComb.associatedFixedMap_injective
/-- info: 'TopComb.associatedFixedMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.associatedFixedMap_injective

#check TopComb.stabilizer_balancedProduct_mk
/-- info: 'TopComb.stabilizer_balancedProduct_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_balancedProduct_mk

#check TopComb.isOrbitOfType_balancedProduct
/-- info: 'TopComb.isOrbitOfType_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitOfType_balancedProduct

#check TopComb.isOrbitOfType_coset
/-- info: 'TopComb.isOrbitOfType_coset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitOfType_coset

#check TopComb.exists_associatedFixedMap_eq
/-- info: 'TopComb.exists_associatedFixedMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_associatedFixedMap_eq

#check TopComb.continuousSMul_balancedProduct
/-- info: 'TopComb.continuousSMul_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_balancedProduct

#check TopComb.t2Space_balancedProduct
/-- info: 'TopComb.t2Space_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_balancedProduct

#check TopComb.continuous_associatedFixedMap
/-- info: 'TopComb.continuous_associatedFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_associatedFixedMap

#check TopComb.associatedFixedHomeomorph
/-- info: 'TopComb.associatedFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.associatedFixedHomeomorph

#check TopComb.associatedFixedHomeomorph_apply
/-- info: 'TopComb.associatedFixedHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.associatedFixedHomeomorph_apply

#check TopComb.exists_equivariant_extension_balancedProduct
/-- info: 'TopComb.exists_equivariant_extension_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_balancedProduct

#check TopComb.exists_equivariantMap_extension_balancedProduct
/-- info: 'TopComb.exists_equivariantMap_extension_balancedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_extension_balancedProduct
