import TopComb.TransformationGroups.LocallyConnectedExtension

/-!
# Axiom checks for extensions into locally connected metric spaces

The extension theorem of Borsuk and Kuratowski for metric targets that are locally connected through
the dimension of the complement, and its equivariant form for actions of compact Lie groups.
-/

#check TopComb.IsLocallyConnBelow.of_homeomorph
/-- info: 'TopComb.IsLocallyConnBelow.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.of_homeomorph

#check TopComb.exists_continuousOn_simplexFace
/-- info: 'TopComb.exists_continuousOn_simplexFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousOn_simplexFace

#check TopComb.IsLocallyConnBelow.exists_extension_neighborhood
/-- info: 'TopComb.IsLocallyConnBelow.exists_extension_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.exists_extension_neighborhood

#check TopComb.IsLocallyConnBelow.exists_extension
/-- info: 'TopComb.IsLocallyConnBelow.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.exists_extension

#check TopComb.IsLocallyConnBelow.extendsOnSections
/-- info: 'TopComb.IsLocallyConnBelow.extendsOnSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.extendsOnSections

#check TopComb.IsLocallyConnBelow.extendsOnSections_near
/-- info: 'TopComb.IsLocallyConnBelow.extendsOnSections_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyConnBelow.extendsOnSections_near

#check TopComb.exists_equivariant_extension_of_isLocallyConnBelow
/-- info: 'TopComb.exists_equivariant_extension_of_isLocallyConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_isLocallyConnBelow

#check TopComb.exists_equivariant_extension_neighborhood_of_isLocallyConnBelow
/-- info: 'TopComb.exists_equivariant_extension_neighborhood_of_isLocallyConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_neighborhood_of_isLocallyConnBelow
