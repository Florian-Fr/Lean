module

import TopComb.OrientationCovers.RegularCombinations
import TopComb.OrientationCovers.OddFunctions
import TopComb.OrientationCovers.TautologicalClass
import TopComb.OrientationCovers.OddCuts
import TopComb.OrientationCovers.OrientationClass
import TopComb.OrientationCovers.ManifoldCovers

/-! # Axiom audit of the library: orientation covers and their cut data

Prints the main statements of `TopComb.OrientationCovers` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrientationCovers.lean`. -/

#check TopComb.OrientationCovers.measure_singular_inner_eq_zero
/-- info: 'TopComb.OrientationCovers.measure_singular_inner_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.measure_singular_inner_eq_zero

#check TopComb.OrientationCovers.IsFreeDoubleCover.exists_injOn
/-- info: 'TopComb.OrientationCovers.IsFreeDoubleCover.exists_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.IsFreeDoubleCover.exists_injOn

#check TopComb.OrientationCovers.IsFreeDoubleCover.invol_notMem
/-- info: 'TopComb.OrientationCovers.IsFreeDoubleCover.invol_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.IsFreeDoubleCover.invol_notMem

#check TopComb.OrientationCovers.IsFreeDoubleCover.exists_odd_lift
/-- info: 'TopComb.OrientationCovers.IsFreeDoubleCover.exists_odd_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.IsFreeDoubleCover.exists_odd_lift

#check TopComb.OrientationCovers.exists_odd_family
/-- info: 'TopComb.OrientationCovers.exists_odd_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.exists_odd_family

#check TopComb.OrientationCovers.mapsTo_deckTotal
/-- info: 'TopComb.OrientationCovers.mapsTo_deckTotal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.mapsTo_deckTotal

#check TopComb.OrientationCovers.fiberThomPairMap_comp_deckPair
/-- info: 'TopComb.OrientationCovers.fiberThomPairMap_comp_deckPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.fiberThomPairMap_comp_deckPair

#check TopComb.OrientationCovers.singularCohomologyMap_deckPair
/-- info: 'TopComb.OrientationCovers.singularCohomologyMap_deckPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.singularCohomologyMap_deckPair

#check TopComb.OrientationCovers.exists_odd_regular
/-- info: 'TopComb.OrientationCovers.exists_odd_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.exists_odd_regular

#check TopComb.OrientationCovers.isTubeOf_empty
/-- info: 'TopComb.OrientationCovers.isTubeOf_empty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.isTubeOf_empty

#check TopComb.OrientationCovers.isCollarOf_empty
/-- info: 'TopComb.OrientationCovers.isCollarOf_empty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.isCollarOf_empty

#check TopComb.OrientationCovers.exists_cut_of_odd
/-- info: 'TopComb.OrientationCovers.exists_cut_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.exists_cut_of_odd

#check TopComb.OrientationCovers.IsFreeDoubleCover.exists_cut
/-- info: 'TopComb.OrientationCovers.IsFreeDoubleCover.exists_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.IsFreeDoubleCover.exists_cut

#check TopComb.OrientationCovers.t2Space_of_isCoveringMap
/-- info: 'TopComb.OrientationCovers.t2Space_of_isCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.t2Space_of_isCoveringMap

#check TopComb.OrientationCovers.mapsTo_bundleDeck
/-- info: 'TopComb.OrientationCovers.mapsTo_bundleDeck' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.mapsTo_bundleDeck

#check TopComb.OrientationCovers.exists_orientationCover
/-- info: 'TopComb.OrientationCovers.exists_orientationCover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.exists_orientationCover

#check TopComb.OddFunctionTubes.IsSubsetParam.comp_linear
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.comp_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.comp_linear

#check TopComb.OddFunctionTubes.IsSubsetParam.exists_of_finrank_eq
/-- info: 'TopComb.OddFunctionTubes.IsSubsetParam.exists_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.IsSubsetParam.exists_of_finrank_eq

#check TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_euclidean
/-- info: 'TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam_euclidean

#check TopComb.OrientationCovers.IsFreeDoubleCover.finiteDimensional_absH
/-- info: 'TopComb.OrientationCovers.IsFreeDoubleCover.finiteDimensional_absH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.IsFreeDoubleCover.finiteDimensional_absH

#check TopComb.OrientationCovers.exists_orientationCover_cut
/-- info: 'TopComb.OrientationCovers.exists_orientationCover_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCovers.exists_orientationCover_cut
