module

import TopComb.TransformationGroups.OrthogonalBundleStructures

/-! # Axiom audit of the library: actions by bundle maps on a trivial bundle

Prints the statements on the orthogonal `G`-vector bundle structures on `X × ℝⁿ` and the equivariant
maps `X → Map(G, e; O(n), 1)` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Proposition VI.11.1 and Exercise VI.14) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrthogonalBundleStructures.lean`. -/

#check TopComb.BasedOrthogonalMaps.continuous_eval
/-- info: 'TopComb.BasedOrthogonalMaps.continuous_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BasedOrthogonalMaps.continuous_eval

#check TopComb.OrthogonalBundleStructure.orth_mul
/-- info: 'TopComb.OrthogonalBundleStructure.orth_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.orth_mul

#check TopComb.OrthogonalBundleStructure.continuous_orth
/-- info: 'TopComb.OrthogonalBundleStructure.continuous_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.continuous_orth

#check TopComb.OrthogonalBundleStructure.toEquivariantVectorBundle
/-- info: 'TopComb.OrthogonalBundleStructure.toEquivariantVectorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.toEquivariantVectorBundle

#check TopComb.OrthogonalBundleStructure.equivMaps
/-- info: 'TopComb.OrthogonalBundleStructure.equivMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.equivMaps

#check TopComb.OrthogonalBundleStructure.equivMaps_act
/-- info: 'TopComb.OrthogonalBundleStructure.equivMaps_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.equivMaps_act

#check TopComb.OrthogonalBundleStructure.equivMaps_pullback
/-- info: 'TopComb.OrthogonalBundleStructure.equivMaps_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.equivMaps_pullback

#check TopComb.OrthogonalBundleStructure.equivalent_ofMap_iff
/-- info: 'TopComb.OrthogonalBundleStructure.equivalent_ofMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrthogonalBundleStructure.equivalent_ofMap_iff
