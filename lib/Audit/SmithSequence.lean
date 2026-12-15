module

import TopComb.Smith.CyclicPermutation
import TopComb.Smith.HomologyRank
import TopComb.Smith.Sequence
import TopComb.Smith.SpecialHomology

/-!
# Axiom audit for the Smith sequences

Section III.3 of Bredon's *Introduction to Compact Transformation Groups*: the permutation module
of a group of prime order (`Smith/CyclicPermutation.lean`), products, ranks and Euler
characteristics of chain complexes (`Smith/HomologyRank.lean`), the Smith sequences
(`Smith/Sequence.lean`) and the special group `H^σ` (`Smith/SpecialHomology.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.tauOp_pow_pred

/--
info: 'TopComb.Smith.tauOp_pow_pred' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tauOp_pow_pred

#check @TopComb.Smith.tauOp_pow_pred_apply

/--
info: 'TopComb.Smith.tauOp_pow_pred_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tauOp_pow_pred_apply

#check @TopComb.Smith.ker_tauOp

/--
info: 'TopComb.Smith.ker_tauOp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_tauOp

#check @TopComb.Smith.ker_tauOp_pow

/--
info: 'TopComb.Smith.ker_tauOp_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_tauOp_pow

#check @TopComb.Smith.ker_tauOp_inf_range_tauOp_pow

/--
info: 'TopComb.Smith.ker_tauOp_inf_range_tauOp_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_tauOp_inf_range_tauOp_pow

#check @TopComb.homologyProdEquiv

/--
info: 'TopComb.homologyProdEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyProdEquiv

#check @TopComb.rankENat_le_of_exact

/--
info: 'TopComb.rankENat_le_of_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankENat_le_of_exact

#check @TopComb.homologyEulerChar_shortExact

/--
info: 'TopComb.homologyEulerChar_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyEulerChar_shortExact

#check @TopComb.Smith.chainRep_eq_permOp

/--
info: 'TopComb.Smith.chainRep_eq_permOp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainRep_eq_permOp

#check @TopComb.Smith.range_fixedCellMap

/--
info: 'TopComb.Smith.range_fixedCellMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.range_fixedCellMap

#check @TopComb.Smith.smithHomology

/--
info: 'TopComb.Smith.smithHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithHomology

#check @TopComb.Smith.smithShortComplex_shortExact

/--
info: 'TopComb.Smith.smithShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithShortComplex_shortExact

#check @TopComb.Smith.exact_smithInclusion_smithProjection

/--
info: 'TopComb.Smith.exact_smithInclusion_smithProjection' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithInclusion_smithProjection

#check @TopComb.Smith.exact_smithProjection_smithConnecting

/--
info: 'TopComb.Smith.exact_smithProjection_smithConnecting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithProjection_smithConnecting

#check @TopComb.Smith.exact_smithConnecting_smithInclusion

/--
info: 'TopComb.Smith.exact_smithConnecting_smithInclusion' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_smithConnecting_smithInclusion

#check @TopComb.Smith.smithTauShortComplex_shortExact

/--
info: 'TopComb.Smith.smithTauShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithTauShortComplex_shortExact

#check @TopComb.Smith.smithSquare_3_6_left

/--
info: 'TopComb.Smith.smithSquare_3_6_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_6_left

#check @TopComb.Smith.smithSquare_3_6_right

/--
info: 'TopComb.Smith.smithSquare_3_6_right' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_6_right

#check @TopComb.Smith.smithSquare_3_7_left

/--
info: 'TopComb.Smith.smithSquare_3_7_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_7_left

#check @TopComb.Smith.smithSquare_3_7_right

/--
info: 'TopComb.Smith.smithSquare_3_7_right' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_7_right

#check @TopComb.Smith.sigmaChainIso

/--
info: 'TopComb.Smith.sigmaChainIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sigmaChainIso

#check @TopComb.Smith.sigmaChainEquiv_symm_sigma

/--
info: 'TopComb.Smith.sigmaChainEquiv_symm_sigma' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sigmaChainEquiv_symm_sigma

#check @TopComb.Smith.smithHomologySigmaIso

/--
info: 'TopComb.Smith.smithHomologySigmaIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithHomologySigmaIso

#check @TopComb.Smith.smithSquare_3_5_left

/--
info: 'TopComb.Smith.smithSquare_3_5_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_5_left

#check @TopComb.Smith.smithSquare_3_5_right

/--
info: 'TopComb.Smith.smithSquare_3_5_right' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithSquare_3_5_right

#check @TopComb.Smith.quotientTripleShortComplex_shortExact

/--
info: 'TopComb.Smith.quotientTripleShortComplex_shortExact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleShortComplex_shortExact

#check @TopComb.Smith.ker_pow_eq_of_nilpotent

/--
info: 'TopComb.Smith.ker_pow_eq_of_nilpotent' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_pow_eq_of_nilpotent

#check @TopComb.Smith.range_tauOp_pow_inf_fixedChains

/--
info: 'TopComb.Smith.range_tauOp_pow_inf_fixedChains' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.range_tauOp_pow_inf_fixedChains

#check @TopComb.Smith.SmithHypotheses.of_isRegularAction

/--
info: 'TopComb.Smith.SmithHypotheses.of_isRegularAction' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.SmithHypotheses.of_isRegularAction

#check @TopComb.homologyEulerChar_eq_homologicalComplex

/--
info: 'TopComb.homologyEulerChar_eq_homologicalComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyEulerChar_eq_homologicalComplex
