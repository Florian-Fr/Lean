module

import TopComb.MonomialIdeals.StanleyDepth

/-! # Audit of the Cohen–Macaulay complexes that are not partitionable

The statements and the axioms of the main results of `TopComb.ConstructibleComplexes.GluedCopies`,
`TopComb.Shelling.NonpartitionableComplexes` and `TopComb.MonomialIdeals.StanleyDepth`
(arXiv:1504.04279).
-/

namespace TopComb

#check @TopComb.isPartitionableComplex_iff
/--
info: 'TopComb.isPartitionableComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPartitionableComplex_iff

#check @TopComb.isCohenMacaulay_sup
/--
info: 'TopComb.isCohenMacaulay_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_sup

#check @TopComb.isConstructible_gluedCopies
/--
info: 'TopComb.isConstructible_gluedCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConstructible_gluedCopies

#check @TopComb.isCohenMacaulay_gluedCopies
/--
info: 'TopComb.isCohenMacaulay_gluedCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_gluedCopies

#check @TopComb.not_isPartitionableComplex_gluedCopies
/--
info: 'TopComb.not_isPartitionableComplex_gluedCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartitionableComplex_gluedCopies

#check @TopComb.faceCount_gluedCopies
/--
info: 'TopComb.faceCount_gluedCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceCount_gluedCopies

#check @TopComb.isShellingOrder_relativeFacets
/--
info: 'TopComb.isShellingOrder_relativeFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellingOrder_relativeFacets

#check @TopComb.isShellingOrder_inducedFacets
/--
info: 'TopComb.isShellingOrder_inducedFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellingOrder_inducedFacets

#check @TopComb.inducedSubcomplex_relativeFacets
/--
info: 'TopComb.inducedSubcomplex_relativeFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSubcomplex_relativeFacets

#check @TopComb.not_isPartitionableFamily_relative
/--
info: 'TopComb.not_isPartitionableFamily_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartitionableFamily_relative

#check @TopComb.isConstructible_glued
/--
info: 'TopComb.isConstructible_glued' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConstructible_glued

#check @TopComb.isCohenMacaulay_glued
/--
info: 'TopComb.isCohenMacaulay_glued' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCohenMacaulay_glued

#check @TopComb.not_isPartitionableComplex_glued
/--
info: 'TopComb.not_isPartitionableComplex_glued' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartitionableComplex_glued

#check @TopComb.exists_isConstructible_not_isPartitionableComplex
/--
info: 'TopComb.exists_isConstructible_not_isPartitionableComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isConstructible_not_isPartitionableComplex

#check @TopComb.faceCount_glued
/--
info: 'TopComb.faceCount_glued' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceCount_glued

#check @TopComb.faceCount_glued_three
/--
info: 'TopComb.faceCount_glued_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceCount_glued_three

#check @TopComb.hNumber_glued_three
/--
info: 'TopComb.hNumber_glued_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hNumber_glued_three

#check @TopComb.MonomialIdeals.isPartitionableComplex_of_isStanleyDecomposition
/--
info: 'TopComb.MonomialIdeals.isPartitionableComplex_of_isStanleyDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isPartitionableComplex_of_isStanleyDecomposition

#check @TopComb.MonomialIdeals.isStanleyDecomposition_of_isFacePartition
/--
info: 'TopComb.MonomialIdeals.isStanleyDecomposition_of_isFacePartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isStanleyDecomposition_of_isFacePartition

#check @TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff
/--
info: 'TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff

#check @TopComb.MonomialIdeals.stanleyDepth_lt_faceDepth
/--
info: 'TopComb.MonomialIdeals.stanleyDepth_lt_faceDepth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.stanleyDepth_lt_faceDepth

#check @TopComb.MonomialIdeals.stanleyDepth_glued_lt
/--
info: 'TopComb.MonomialIdeals.stanleyDepth_glued_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.stanleyDepth_glued_lt

end TopComb
