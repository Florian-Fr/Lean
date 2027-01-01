import TopComb.DiscreteBoxes.Hull
import TopComb.DiscreteBoxes.Fractional
import TopComb.DiscreteBoxes.Intervals

/-! # Discrete Helly theorems on point sets, arXiv:2404.14308 -/

#check TopComb.DiscreteBoxes.ChainPresentation.exists_biInter_eq
/-- info: 'TopComb.DiscreteBoxes.ChainPresentation.exists_biInter_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.ChainPresentation.exists_biInter_eq

#check TopComb.DiscreteBoxes.boxHull_eq_sInter
/-- info: 'TopComb.DiscreteBoxes.boxHull_eq_sInter'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.boxHull_eq_sInter

#check TopComb.DiscreteBoxes.colorfulHalman_hConvex
/-- info: 'TopComb.DiscreteBoxes.colorfulHalman_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.colorfulHalman_hConvex

#check TopComb.DiscreteBoxes.dualVCDimLE_directionalCuts
/-- info: 'TopComb.DiscreteBoxes.dualVCDimLE_directionalCuts'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.dualVCDimLE_directionalCuts

#check TopComb.DiscreteBoxes.exists_hasFractionalHelly_directional
/-- info: 'TopComb.DiscreteBoxes.exists_hasFractionalHelly_directional'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_hasFractionalHelly_directional

#check TopComb.DiscreteBoxes.exists_inter_or_disjoint_pairs
/-- info: 'TopComb.DiscreteBoxes.exists_inter_or_disjoint_pairs'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_inter_or_disjoint_pairs

#check TopComb.DiscreteBoxes.exists_intervals_fractional_obstruction
/-- info: 'TopComb.DiscreteBoxes.exists_intervals_fractional_obstruction'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_intervals_fractional_obstruction

#check TopComb.DiscreteBoxes.exists_intervals_piercing_obstruction
/-- info: 'TopComb.DiscreteBoxes.exists_intervals_piercing_obstruction'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_intervals_piercing_obstruction

#check TopComb.DiscreteBoxes.exists_mem_boxHull_of_intermixed
/-- info: 'TopComb.DiscreteBoxes.exists_mem_boxHull_of_intermixed'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_mem_boxHull_of_intermixed

#check TopComb.DiscreteBoxes.exists_mem_boxHull_sdiff
/-- info: 'TopComb.DiscreteBoxes.exists_mem_boxHull_sdiff'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.exists_mem_boxHull_sdiff

#check TopComb.DiscreteBoxes.fractionalHalman
/-- info: 'TopComb.DiscreteBoxes.fractionalHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.fractionalHalman

#check TopComb.DiscreteBoxes.fractionalHalman_card_hConvex
/-- info: 'TopComb.DiscreteBoxes.fractionalHalman_card_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.fractionalHalman_card_hConvex

#check TopComb.DiscreteBoxes.fractionalHalman_hConvex
/-- info: 'TopComb.DiscreteBoxes.fractionalHalman_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.fractionalHalman_hConvex

#check TopComb.DiscreteBoxes.fractionalHalman_two_mul
/-- info: 'TopComb.DiscreteBoxes.fractionalHalman_two_mul'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.fractionalHalman_two_mul

#check TopComb.DiscreteBoxes.halman
/-- info: 'TopComb.DiscreteBoxes.halman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.halman

#check TopComb.DiscreteBoxes.halman_hConvex
/-- info: 'TopComb.DiscreteBoxes.halman_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.halman_hConvex

#check TopComb.DiscreteBoxes.halman_of_le
/-- info: 'TopComb.DiscreteBoxes.halman_of_le'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.halman_of_le

#check TopComb.DiscreteBoxes.intermixing
/-- info: 'TopComb.DiscreteBoxes.intermixing'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.intermixing

#check TopComb.DiscreteBoxes.isCollapsible_sNerve_hConvex
/-- info: 'TopComb.DiscreteBoxes.isCollapsible_sNerve_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.isCollapsible_sNerve_hConvex

#check TopComb.DiscreteBoxes.isIntervalProduct_boxHull
/-- info: 'TopComb.DiscreteBoxes.isIntervalProduct_boxHull'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.isIntervalProduct_boxHull

#check TopComb.DiscreteBoxes.matroidHalman
/-- info: 'TopComb.DiscreteBoxes.matroidHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.matroidHalman

#check TopComb.DiscreteBoxes.matroidHalman_hConvex
/-- info: 'TopComb.DiscreteBoxes.matroidHalman_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.matroidHalman_hConvex

#check TopComb.DiscreteBoxes.measureHalman
/-- info: 'TopComb.DiscreteBoxes.measureHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.measureHalman

#check TopComb.DiscreteBoxes.measureHalman_hConvex
/-- info: 'TopComb.DiscreteBoxes.measureHalman_hConvex'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.measureHalman_hConvex

#check TopComb.DiscreteBoxes.piercingHalman
/-- info: 'TopComb.DiscreteBoxes.piercingHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.piercingHalman

#check TopComb.DiscreteBoxes.quantitativeHalman
/-- info: 'TopComb.DiscreteBoxes.quantitativeHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.quantitativeHalman

#check TopComb.DiscreteBoxes.radonNumber_directional_le
/-- info: 'TopComb.DiscreteBoxes.radonNumber_directional_le'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.radonNumber_directional_le

#check TopComb.DiscreteBoxes.separates_directional
/-- info: 'TopComb.DiscreteBoxes.separates_directional'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.separates_directional

#check TopComb.DiscreteBoxes.weakColorfulHalman
/-- info: 'TopComb.DiscreteBoxes.weakColorfulHalman'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteBoxes.weakColorfulHalman
