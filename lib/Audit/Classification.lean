module

import TopComb.TransformationGroups.Classification

/-! # Axiom audit of the library: universal `G`-spaces

Prints the results of `TopComb.TransformationGroups.Classification` (`G`-spaces of a given type,
`n`-universal `G`-spaces and the classifying property of their orbit spaces: Definition II.9.6
and Theorem II.9.7 of Bredon's *Introduction to Compact Transformation Groups*), and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Classification.lean`. -/

#check TopComb.HasOrbitTypesIn
/-- info: 'TopComb.HasOrbitTypesIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasOrbitTypesIn

#check TopComb.IsNUniversal
/-- info: 'TopComb.IsNUniversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNUniversal

#check TopComb.stabilizer_apply_eq_of_injective
/-- info: 'TopComb.stabilizer_apply_eq_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_apply_eq_of_injective

#check TopComb.hasCoveringDimLE_prod_unitInterval
/-- info: 'TopComb.hasCoveringDimLE_prod_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_prod_unitInterval

#check TopComb.IsNUniversal.hasOrbitTypesIn
/-- info: 'TopComb.IsNUniversal.hasOrbitTypesIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNUniversal.hasOrbitTypesIn

#check TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback
/-- info: 'TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback

#check TopComb.IsNUniversal.exists_homotopy_of_equivariantHomeomorph
/-- info: 'TopComb.IsNUniversal.exists_homotopy_of_equivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNUniversal.exists_homotopy_of_equivariantHomeomorph

#check TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback_iff
/-- info: 'TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNUniversal.exists_equivariantHomeomorph_pullback_iff
