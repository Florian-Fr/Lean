module

import TopComb.ConfigurationBundle.AssociatedBundle
import TopComb.ConfigurationBundle.DualClasses

/-!
Axiom audit of the library: the vector bundle `F(ℝ^d, n) ×_{𝔖_n} ℝ^n` over the space of unordered
configurations, its pullback to the products of the iterated spaces `(X × X × S^{d-1})/±`, and its
nonzero dual Stiefel–Whitney classes.
-/

#check @TopComb.RegularMaps.monomialMap
/-- info: 'TopComb.RegularMaps.monomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.monomialMap

#check @TopComb.RegularMaps.continuous_monomialMap
/-- info: 'TopComb.RegularMaps.continuous_monomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.continuous_monomialMap

#check @TopComb.RegularMaps.exists_polynomial_separating
/-- info: 'TopComb.RegularMaps.exists_polynomial_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.exists_polynomial_separating

#check @TopComb.RegularMaps.isRegular_monomialMap
/-- info: 'TopComb.RegularMaps.isRegular_monomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularMaps.isRegular_monomialMap

#check @TopComb.Configuration.isOpenQuotientMap_proj
/-- info: 'TopComb.Configuration.isOpenQuotientMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.isOpenQuotientMap_proj

#check @TopComb.Configuration.proj_eq_iff
/-- info: 'TopComb.Configuration.proj_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.proj_eq_iff

#check @TopComb.Configuration.coefficients
/-- info: 'TopComb.Configuration.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.coefficients

#check @TopComb.Configuration.coefficients_regularOp
/-- info: 'TopComb.Configuration.coefficients_regularOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.coefficients_regularOp

#check @TopComb.Configuration.evalMap
/-- info: 'TopComb.Configuration.evalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.evalMap

#check @TopComb.Configuration.evalMap_regularOp
/-- info: 'TopComb.Configuration.evalMap_regularOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.evalMap_regularOp

#check @TopComb.Configuration.evalMap_congr
/-- info: 'TopComb.Configuration.evalMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.evalMap_congr

#check @TopComb.Configuration.regularBundle
/-- info: 'TopComb.Configuration.regularBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.regularBundle

#check @TopComb.Configuration.mem_fiber_regularBundle
/-- info: 'TopComb.Configuration.mem_fiber_regularBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.mem_fiber_regularBundle

#check @TopComb.Configuration.hasRank_regularBundle
/-- info: 'TopComb.Configuration.hasRank_regularBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.hasRank_regularBundle

#check @TopComb.Configuration.regularMap
/-- info: 'TopComb.Configuration.regularMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.regularMap

#check @TopComb.configurationBundle
/-- info: 'TopComb.configurationBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.configurationBundle

#check @TopComb.hasRank_configurationBundle
/-- info: 'TopComb.hasRank_configurationBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasRank_configurationBundle

#check @TopComb.Configuration.AssociatedSpace
/-- info: 'TopComb.Configuration.AssociatedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.AssociatedSpace

#check @TopComb.Configuration.homeomorphRegularTotalSpace
/-- info: 'TopComb.Configuration.homeomorphRegularTotalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.homeomorphRegularTotalSpace

#check @TopComb.homeomorphTotalSpace
/-- info: 'TopComb.homeomorphTotalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphTotalSpace

#check @TopComb.homeomorphTotalSpace_mk
/-- info: 'TopComb.homeomorphTotalSpace_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphTotalSpace_mk

#check @TopComb.Configuration.pairMap
/-- info: 'TopComb.Configuration.pairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pairMap

#check @TopComb.Configuration.pairMap_proj
/-- info: 'TopComb.Configuration.pairMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pairMap_proj

#check @TopComb.Configuration.pairFiberMap
/-- info: 'TopComb.Configuration.pairFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.pairFiberMap

#check @TopComb.Configuration.nearMap_ne
/-- info: 'TopComb.Configuration.nearMap_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.nearMap_ne

#check @TopComb.Configuration.spherePairFiberMap
/-- info: 'TopComb.Configuration.spherePairFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.spherePairFiberMap

#check @TopComb.Configuration.squareMap
/-- info: 'TopComb.Configuration.squareMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.squareMap

#check @TopComb.Configuration.squareMap_mk
/-- info: 'TopComb.Configuration.squareMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.squareMap_mk

#check @TopComb.Configuration.squareFiberMap
/-- info: 'TopComb.Configuration.squareFiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.squareFiberMap

#check @TopComb.Configuration.exists_fiberMap_bundle
/-- info: 'TopComb.Configuration.exists_fiberMap_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.exists_fiberMap_bundle

#check @TopComb.Configuration.exists_fiberMap_digitBundle
/-- info: 'TopComb.Configuration.exists_fiberMap_digitBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.exists_fiberMap_digitBundle

#check @TopComb.ProjectionBundle.HasRank.dualSeries_fiberMap
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSeries_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSeries_fiberMap

#check @TopComb.ProjectionBundle.HasRank.dualSW_ne_zero_of_fiberMap
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_ne_zero_of_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_ne_zero_of_fiberMap

#check @TopComb.Configuration.dualSW_configurationBundle_ne_zero
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_ne_zero

#check @TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_ne_zero

#check @TopComb.Configuration.dualSW_configurationBundle_of_two_pow
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_of_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_of_two_pow

#check @TopComb.Configuration.dualSW_configurationBundle_half
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_half

#check @TopComb.Configuration.dualSW_configurationBundle_of_even
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_of_even

#check @TopComb.Configuration.dualSW_configurationBundle_two_pow
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_two_pow

#check @TopComb.Configuration.dualSW_configurationBundle_two_pow_half
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_two_pow_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_two_pow_half

#check @TopComb.Configuration.dualSW_configurationBundle_two_pow_of_even
/-- info: 'TopComb.Configuration.dualSW_configurationBundle_two_pow_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_configurationBundle_two_pow_of_even

#check @TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow

#check @TopComb.Configuration.dualSW_copies_configurationBundle_of_eq_two
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_of_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_of_eq_two

#check @TopComb.Configuration.dualSW_copies_configurationBundle_half
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_half

#check @TopComb.Configuration.dualSW_copies_configurationBundle_two
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_two

#check @TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul

#check @TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul_sub
/-- info: 'TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_copies_configurationBundle_of_two_pow_mul_sub

#check @TopComb.Configuration.regularSkewConfigurationBundle
/-- info: 'TopComb.Configuration.regularSkewConfigurationBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.regularSkewConfigurationBundle

#check @TopComb.Configuration.hasRank_regularSkewConfigurationBundle
/-- info: 'TopComb.Configuration.hasRank_regularSkewConfigurationBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.hasRank_regularSkewConfigurationBundle

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_ne_zero
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_ne_zero

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_eq_two
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_eq_two

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow_two
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_two_pow_two

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_half
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_half

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_two
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_two

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_mul_div_two
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_mul_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_mul_div_two

#check @TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_even
/-- info: 'TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.dualSW_regularSkewConfigurationBundle_of_even
