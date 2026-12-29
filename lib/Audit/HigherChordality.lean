module

import TopComb.Leray.DiracComplexes
import TopComb.MonomialIdeals.HigherChordality

/-! # Audit of higher chordality

The statements and the axioms of the main results of `TopComb.Leray.HigherChordality`,
`TopComb.Leray.DiracComplexes` and `TopComb.MonomialIdeals.HigherChordality` (arXiv:1503.05620).
-/

namespace TopComb

#check @TopComb.Leray.isResolutionChordal_iff
/--
info: 'TopComb.Leray.isResolutionChordal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isResolutionChordal_iff

#check @TopComb.Leray.isDecompositionChordal_iff_cliqueComplex
/--
info: 'TopComb.Leray.isDecompositionChordal_iff_cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isDecompositionChordal_iff_cliqueComplex

#check @TopComb.Leray.IsResolutionChordal.isDecompositionChordal
/--
info: 'TopComb.Leray.IsResolutionChordal.isDecompositionChordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsResolutionChordal.isDecompositionChordal

#check @TopComb.Leray.isLeray_of_isResolutionChordal
/--
info: 'TopComb.Leray.isLeray_of_isResolutionChordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isLeray_of_isResolutionChordal

#check @TopComb.Leray.propagation_of_chordality
/--
info: 'TopComb.Leray.propagation_of_chordality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.propagation_of_chordality

#check @TopComb.Leray.exists_isResolutionChordal_not_isLeray
/--
info: 'TopComb.Leray.exists_isResolutionChordal_not_isLeray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_isResolutionChordal_not_isLeray

#check @TopComb.Leray.IsResolutionChordal.link
/--
info: 'TopComb.Leray.IsResolutionChordal.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsResolutionChordal.link

#check @TopComb.Leray.isResolutionChordal_of_blockJoin
/--
info: 'TopComb.Leray.isResolutionChordal_of_blockJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isResolutionChordal_of_blockJoin

#check @TopComb.Leray.IsResolutionChordal.union
/--
info: 'TopComb.Leray.IsResolutionChordal.union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsResolutionChordal.union

#check @TopComb.Leray.IsResolutionChordal.union_of_relative
/--
info: 'TopComb.Leray.IsResolutionChordal.union_of_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsResolutionChordal.union_of_relative

#check @TopComb.Leray.IsResolutionChordal.of_union
/--
info: 'TopComb.Leray.IsResolutionChordal.of_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsResolutionChordal.of_union

#check @TopComb.Leray.isDecompositionChordal_of_isDirac
/--
info: 'TopComb.Leray.isDecompositionChordal_of_isDirac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isDecompositionChordal_of_isDirac

#check @TopComb.Leray.isResolutionChordal_of_twoSided
/--
info: 'TopComb.Leray.isResolutionChordal_of_twoSided' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isResolutionChordal_of_twoSided

#check @TopComb.Leray.isDecompositionChordal_extendedLink
/--
info: 'TopComb.Leray.isDecompositionChordal_extendedLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isDecompositionChordal_extendedLink

#check @TopComb.MonomialIdeals.isResolutionChordal_tfae
/--
info: 'TopComb.MonomialIdeals.isResolutionChordal_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isResolutionChordal_tfae

#check @TopComb.MonomialIdeals.hasLinearResolution_iff_regularity_le
/--
info: 'TopComb.MonomialIdeals.hasLinearResolution_iff_regularity_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.hasLinearResolution_iff_regularity_le

#check @TopComb.MonomialIdeals.isResolutionChordal_tfae_linear
/--
info: 'TopComb.MonomialIdeals.isResolutionChordal_tfae_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isResolutionChordal_tfae_linear

#check @TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal
/--
info: 'TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MonomialIdeals.isDecompositionChordal_one_iff_isChordal

end TopComb
