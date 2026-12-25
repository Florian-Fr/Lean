module

import TopComb.WreathSquare.InfiniteTotalClass

/-!
Axiom audit of the library: Stiefel–Whitney classes of bundles in a Hilbert space; the wreath square
of a vector bundle over `(X × X × S^∞)/±` and its total Stiefel–Whitney class.
-/

#check @TopComb.ProjectionBundle.HasFiniteRank
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank

#check @TopComb.ProjectionBundle.HasFiniteRank.exists_frame
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.exists_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.exists_frame

#check @TopComb.ProjectionBundle.HasFiniteRank.exists_projective_chart
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.exists_projective_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.exists_projective_chart

#check @TopComb.ProjectionBundle.HasFiniteRank.bijective_lhSum
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.bijective_lhSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.bijective_lhSum

#check @TopComb.ProjectionBundle.IsClassFamily
/-- info: 'TopComb.ProjectionBundle.IsClassFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.IsClassFamily

#check @TopComb.ProjectionBundle.HasFiniteRank.eq_of_isClassFamily
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.eq_of_isClassFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.eq_of_isClassFamily

#check @TopComb.ProjectionBundle.HasFiniteRank.exists_isClassFamily
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.exists_isClassFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.exists_isClassFamily

#check @TopComb.ProjectionBundle.HasFiniteRank.sw
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.sw

#check @TopComb.ProjectionBundle.HasFiniteRank.sw_eq
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.sw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.sw_eq

#check @TopComb.ProjectionBundle.HasFiniteRank.pull_sw
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.pull_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.pull_sw

#check @TopComb.ProjectionBundle.HasFiniteRank.totalSW
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.totalSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.totalSW

#check @TopComb.ProjectionBundle.HasFiniteRank.pullRing_totalSW
/-- info: 'TopComb.ProjectionBundle.HasFiniteRank.pullRing_totalSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasFiniteRank.pullRing_totalSW

#check @TopComb.ProjectionBundle.infiniteWreath
/-- info: 'TopComb.ProjectionBundle.infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.infiniteWreath

#check @TopComb.ProjectionBundle.mem_fiber_infiniteWreath
/-- info: 'TopComb.ProjectionBundle.mem_fiber_infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.mem_fiber_infiniteWreath

#check @TopComb.ProjectionBundle.HasRank.infiniteWreath
/-- info: 'TopComb.ProjectionBundle.HasRank.infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.infiniteWreath

#check @TopComb.ProjectionBundle.infiniteWreathDesc
/-- info: 'TopComb.ProjectionBundle.infiniteWreathDesc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.infiniteWreathDesc

#check @TopComb.ProjectionBundle.infiniteWreathMap
/-- info: 'TopComb.ProjectionBundle.infiniteWreathMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.infiniteWreathMap

#check @TopComb.ProjectionBundle.wreathToInfinite
/-- info: 'TopComb.ProjectionBundle.wreathToInfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.wreathToInfinite

#check @TopComb.ProjectionBundle.HasRank.pullRing_map_totalSW_infiniteWreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_map_totalSW_infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_map_totalSW_infiniteWreath

#check @TopComb.ProjectionBundle.HasRank.pullRing_ofFinite_totalSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_ofFinite_totalSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_ofFinite_totalSW

#check @TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_infiniteWreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_infiniteWreath

#check @TopComb.InfiniteWreathSquare.normPower
/-- info: 'TopComb.InfiniteWreathSquare.normPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.normPower

#check @TopComb.InfiniteWreathSquare.pull_ofFinite_normPower
/-- info: 'TopComb.InfiniteWreathSquare.pull_ofFinite_normPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pull_ofFinite_normPower

#check @TopComb.InfiniteWreathSquare.pull_map_normPower
/-- info: 'TopComb.InfiniteWreathSquare.pull_map_normPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pull_map_normPower

#check @TopComb.InfiniteWreathSquare.pull_fibre_normPower
/-- info: 'TopComb.InfiniteWreathSquare.pull_fibre_normPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pull_fibre_normPower

#check @TopComb.InfiniteWreathSquare.normPower_ne_zero
/-- info: 'TopComb.InfiniteWreathSquare.normPower_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.normPower_ne_zero

#check @TopComb.InfiniteWreathSquare.normPower_one
/-- info: 'TopComb.InfiniteWreathSquare.normPower_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.normPower_one

#check @TopComb.InfiniteWreathSquare.powerOp_eq_normPower
/-- info: 'TopComb.InfiniteWreathSquare.powerOp_eq_normPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.powerOp_eq_normPower

#check @TopComb.InfiniteWreathSquare.transferClass
/-- info: 'TopComb.InfiniteWreathSquare.transferClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.transferClass

#check @TopComb.InfiniteWreathSquare.pullRing_ofFinite_transferClass
/-- info: 'TopComb.InfiniteWreathSquare.pullRing_ofFinite_transferClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.pullRing_ofFinite_transferClass

#check @TopComb.InfiniteWreathSquare.eq_of_pullRing_ofFinite
/-- info: 'TopComb.InfiniteWreathSquare.eq_of_pullRing_ofFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.eq_of_pullRing_ofFinite

#check @TopComb.InfiniteWreathSquare.classSum
/-- info: 'TopComb.InfiniteWreathSquare.classSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteWreathSquare.classSum

#check @TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath

#check @TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath_line
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_infiniteWreath_line

#check @TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top

#check @TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_ne_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_ne_zero

#check @TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_eq_zero_iff
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_infiniteWreath_top_eq_zero_iff
