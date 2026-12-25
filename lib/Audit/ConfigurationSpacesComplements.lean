module

import TopComb.ConfigurationBundle.EquivariantStiefel
import TopComb.WreathSquare.EpicycleEmbedding
import TopComb.WreathSquare.KeyLemmaConverse
import TopComb.WreathSquare.TowerAssociatedBundles

/-!
Axiom audit of the library: equivariant maps to Stiefel manifolds and inverse bundles; the
equivalence for the class of the highest degree of the iterated spaces `(X × X × S^{d-1})/±`; the
decomposition of the permutation representation of the iterated wreath product and of its bundle; the
Ptolemaic epicycles embedding.
-/

#check @TopComb.InverseBundle.EquivariantFrame
/-- info: 'TopComb.InverseBundle.EquivariantFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.EquivariantFrame

#check @TopComb.InverseBundle.HasInverse
/-- info: 'TopComb.InverseBundle.HasInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.HasInverse

#check @TopComb.InverseBundle.nonempty_equivariantFrame_iff
/-- info: 'TopComb.InverseBundle.nonempty_equivariantFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.nonempty_equivariantFrame_iff

#check @TopComb.InverseBundle.exists_equivariant_linearIndependent_iff
/-- info: 'TopComb.InverseBundle.exists_equivariant_linearIndependent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.exists_equivariant_linearIndependent_iff

#check @TopComb.InverseBundle.hasInverse_of_isComplexRegular
/-- info: 'TopComb.InverseBundle.hasInverse_of_isComplexRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.hasInverse_of_isComplexRegular

#check @TopComb.InverseBundle.hasInverse_of_isComplexSkew
/-- info: 'TopComb.InverseBundle.hasInverse_of_isComplexSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InverseBundle.hasInverse_of_isComplexSkew

#check @TopComb.ProjectionBundle.HasRank.odd_and_sw_ne_zero_of_totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.odd_and_sw_ne_zero_of_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.odd_and_sw_ne_zero_of_totalSW_wreath

#check @TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero_iff
/-- info: 'TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_pow_mul_prod_apply_ne_zero_iff

#check @TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero_iff
/-- info: 'TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundlePow_mul_lineProduct_apply_ne_zero_iff

#check @TopComb.WreathTower.pieceRep
/-- info: 'TopComb.WreathTower.pieceRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pieceRep

#check @TopComb.WreathTower.pieceRep_swap_mul_pair
/-- info: 'TopComb.WreathTower.pieceRep_swap_mul_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pieceRep_swap_mul_pair

#check @TopComb.WreathTower.norm_pieceRep
/-- info: 'TopComb.WreathTower.norm_pieceRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.norm_pieceRep

#check @TopComb.WreathTower.sumZeroEquiv
/-- info: 'TopComb.WreathTower.sumZeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sumZeroEquiv

#check @TopComb.WreathTower.sumZeroEquiv_smul
/-- info: 'TopComb.WreathTower.sumZeroEquiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sumZeroEquiv_smul

#check @TopComb.WreathTower.sumZeroHomeomorph
/-- info: 'TopComb.WreathTower.sumZeroHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sumZeroHomeomorph

#check @TopComb.WreathTower.infiniteSumZeroHomeomorph
/-- info: 'TopComb.WreathTower.infiniteSumZeroHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.infiniteSumZeroHomeomorph

#check @TopComb.WreathTower.pieceFrame
/-- info: 'TopComb.WreathTower.pieceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pieceFrame

#check @TopComb.WreathTower.pieceHomeomorph
/-- info: 'TopComb.WreathTower.pieceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.pieceHomeomorph

#check @TopComb.WreathTower.totalSW_bundle_eq_prod
/-- info: 'TopComb.WreathTower.totalSW_bundle_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.totalSW_bundle_eq_prod

#check @TopComb.WreathTower.cls_sw_lineBundle_top
/-- info: 'TopComb.WreathTower.cls_sw_lineBundle_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_sw_lineBundle_top

#check @TopComb.WreathTower.cls_totalSW_bundle_top
/-- info: 'TopComb.WreathTower.cls_totalSW_bundle_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_totalSW_bundle_top

#check @TopComb.WreathTower.eq_infiniteGen_iff
/-- info: 'TopComb.WreathTower.eq_infiniteGen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_infiniteGen_iff

#check @TopComb.WreathTower.eq_prod_infiniteGen_iff
/-- info: 'TopComb.WreathTower.eq_prod_infiniteGen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.eq_prod_infiniteGen_iff

#check @TopComb.WreathTower.sum_sphereEpicyclePoint
/-- info: 'TopComb.WreathTower.sum_sphereEpicyclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sum_sphereEpicyclePoint

#check @TopComb.WreathTower.sum_epicyclePoint
/-- info: 'TopComb.WreathTower.sum_epicyclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sum_epicyclePoint

#check @TopComb.WreathTower.sphereEpicycles
/-- info: 'TopComb.WreathTower.sphereEpicycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sphereEpicycles

#check @TopComb.WreathTower.sphereEpicycles_smul
/-- info: 'TopComb.WreathTower.sphereEpicycles_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.sphereEpicycles_smul

#check @TopComb.WreathTower.isEmbedding_sphereEpicycles
/-- info: 'TopComb.WreathTower.isEmbedding_sphereEpicycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isEmbedding_sphereEpicycles

#check @TopComb.WreathTower.isEmbedding_epicycles
/-- info: 'TopComb.WreathTower.isEmbedding_epicycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.isEmbedding_epicycles

#check @TopComb.WreathTower.bundleHomeomorph
/-- info: 'TopComb.WreathTower.bundleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundleHomeomorph

#check @TopComb.WreathTower.bundleHomeomorph_mk
/-- info: 'TopComb.WreathTower.bundleHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.bundleHomeomorph_mk

#check @TopComb.WreathTower.cls_sw_pieceIsometries
/-- info: 'TopComb.WreathTower.cls_sw_pieceIsometries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_sw_pieceIsometries

#check @TopComb.WreathTower.cls_sw_permRep_infinite
/-- info: 'TopComb.WreathTower.cls_sw_permRep_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathTower.cls_sw_permRep_infinite
