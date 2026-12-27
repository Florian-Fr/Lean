module

import TopComb.ConfigurationCategory.Overview

/-! # Axiom audit of the library: the category of configuration spaces

Prints the main definitions and theorems on the Lusternik–Schnirelmann category of orbit spaces of
finite groups and of the spaces of unordered configurations, and checks that each depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound` (or fewer).
-/

open TopComb.ConfigurationCategory

#check @lsCategoryCount_le_of_isCoveringMap
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_le_of_isCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_le_of_isCoveringMap

#check @genus_eq_sectionalCategoryCount
/--
info: 'TopComb.ConfigurationCategory.genus_eq_sectionalCategoryCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.genus_eq_sectionalCategoryCount

#check @genus_le_lsCategoryCount
/--
info: 'TopComb.ConfigurationCategory.genus_le_lsCategoryCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.genus_le_lsCategoryCount

#check @exists_linearIndependent_translates
/--
info: 'TopComb.ConfigurationCategory.exists_linearIndependent_translates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.exists_linearIndependent_translates

#check @exists_equivariant_ne_zero_of_genusLE
/--
info: 'TopComb.ConfigurationCategory.exists_equivariant_ne_zero_of_genusLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.exists_equivariant_ne_zero_of_genusLE

#check @finrank_lt_genus
/--
info: 'TopComb.ConfigurationCategory.finrank_lt_genus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.finrank_lt_genus

#check @finrank_lt_lsCategoryCount
/--
info: 'TopComb.ConfigurationCategory.finrank_lt_lsCategoryCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.finrank_lt_lsCategoryCount

#check @finrank_le_normalizedLSCategory
/--
info: 'TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory

#check @finrank_le_normalizedLSCategory_of_sphere
/--
info: 'TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory_of_sphere

#check @lsCategoryCount_orbitSpace_realization_le
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_realization_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_realization_le

#check @lsCategoryCount_orbitSpace_realization_eq
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_realization_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_realization_eq

#check @normalizedLSCategory_orbitSpace_realization_eq
/--
info: 'TopComb.ConfigurationCategory.normalizedLSCategory_orbitSpace_realization_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.normalizedLSCategory_orbitSpace_realization_eq

#check @pathConnectedSpace_of_cwComplex
/--
info: 'TopComb.ConfigurationCategory.pathConnectedSpace_of_cwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.pathConnectedSpace_of_cwComplex

#check @lsCategoryCount_le_of_skeletonLT_eq_univ
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_le_of_skeletonLT_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_le_of_skeletonLT_eq_univ

#check @lsCategoryCount_orbitSpace_le_of_gCWComplex
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_le_of_gCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_orbitSpace_le_of_gCWComplex

#check @finrank_le_normalizedLSCategory_of_gCWComplex
/--
info: 'TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory_of_gCWComplex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.finrank_le_normalizedLSCategory_of_gCWComplex

#check @normalizedLSCategory_orbitSpace_eq
/--
info: 'TopComb.ConfigurationCategory.normalizedLSCategory_orbitSpace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.normalizedLSCategory_orbitSpace_eq

#check @UnorderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.UnorderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.UnorderedConfiguration

#check @not_exists_orderedConfiguration_wsub
/--
info: 'TopComb.ConfigurationCategory.not_exists_orderedConfiguration_wsub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.not_exists_orderedConfiguration_wsub

#check @lt_genus_orderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.lt_genus_orderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lt_genus_orderedConfiguration

#check @lt_lsCategoryCount_of_orderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.lt_lsCategoryCount_of_orderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lt_lsCategoryCount_of_orderedConfiguration

#check @lt_lsCategoryCount_unorderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.lt_lsCategoryCount_unorderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lt_lsCategoryCount_unorderedConfiguration

#check @le_normalizedLSCategory_unorderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.le_normalizedLSCategory_unorderedConfiguration'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.le_normalizedLSCategory_unorderedConfiguration

#check @exists_equivariantMap_cellComplex
/--
info: 'TopComb.ConfigurationCategory.exists_equivariantMap_cellComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.exists_equivariantMap_cellComplex

#check @lsCategoryCount_unorderedConfiguration_le
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_unorderedConfiguration_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_unorderedConfiguration_le

#check @normalizedLSCategory_unorderedConfiguration_le
/--
info: 'TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration_le

#check @lsCategoryCount_unorderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.lsCategoryCount_unorderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.lsCategoryCount_unorderedConfiguration

#check @normalizedLSCategory_unorderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration

#check @normalizedLSCategory_unorderedConfiguration_of_finiteDimensional
/--
info: 'TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration_of_finiteDimensional'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.ConfigurationCategory.normalizedLSCategory_unorderedConfiguration_of_finiteDimensional

#check @genus_orderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.genus_orderedConfiguration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.genus_orderedConfiguration

#check @sectionalCategory_orbitProj_orderedConfiguration
/--
info: 'TopComb.ConfigurationCategory.sectionalCategory_orbitProj_orderedConfiguration'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationCategory.sectionalCategory_orbitProj_orderedConfiguration
