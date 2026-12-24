module

import TopComb.Shelling.Examples
import TopComb.Shelling.LabelingTransfer
import TopComb.Shelling.LexRankSelection
import TopComb.Shelling.SelectionCount
import TopComb.Shelling.SelectionLexLabeling

/-! Lexicographic shellability: EL-labelings, LEX-labelings, and their shellings. -/

#check TopComb.AcyclicCat.ArrowChain.exists_isSaturated
/--
info: 'TopComb.AcyclicCat.ArrowChain.exists_isSaturated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ArrowChain.exists_isSaturated

#check TopComb.AcyclicCat.ArrowChain.Refines.eq_of_objs
/--
info: 'TopComb.AcyclicCat.ArrowChain.Refines.eq_of_objs' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ArrowChain.Refines.eq_of_objs

#check TopComb.AcyclicCat.ArrowChain.Refines.eq_of_isSaturated
/--
info: 'TopComb.AcyclicCat.ArrowChain.Refines.eq_of_isSaturated' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ArrowChain.Refines.eq_of_isSaturated

#check TopComb.lexPrec_iff_exists
/--
info: 'TopComb.lexPrec_iff_exists' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lexPrec_iff_exists

#check TopComb.lexPrec_iff_lt
/--
info: 'TopComb.lexPrec_iff_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lexPrec_iff_lt

#check TopComb.AcyclicCat.isLexTotal_iff_prefixCondition
/--
info: 'TopComb.AcyclicCat.isLexTotal_iff_prefixCondition' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isLexTotal_iff_prefixCondition

#check TopComb.AcyclicCat.PrefixCondition.lexPrec_append_iff
/--
info: 'TopComb.AcyclicCat.PrefixCondition.lexPrec_append_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.PrefixCondition.lexPrec_append_iff

#check TopComb.AcyclicCat.lexCondition_tfae
/--
info: 'TopComb.AcyclicCat.lexCondition_tfae' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.lexCondition_tfae

#check TopComb.AcyclicCat.IsELLabeling.isLexLeast_iff
/--
info: 'TopComb.AcyclicCat.IsELLabeling.isLexLeast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.isLexLeast_iff

#check TopComb.AcyclicCat.IsELLabeling.isMediocre_iff
/--
info: 'TopComb.AcyclicCat.IsELLabeling.isMediocre_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.isMediocre_iff

#check TopComb.AcyclicCat.IsELLabeling.hasImprovements
/--
info: 'TopComb.AcyclicCat.IsELLabeling.hasImprovements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.hasImprovements

#check TopComb.AcyclicCat.IsELLabeling.lexCondition
/--
info: 'TopComb.AcyclicCat.IsELLabeling.lexCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.lexCondition

#check TopComb.AcyclicCat.IsLexLabeling.hasImprovements
/--
info: 'TopComb.AcyclicCat.IsLexLabeling.hasImprovements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsLexLabeling.hasImprovements

#check TopComb.AcyclicCat.IsLexTotal.isLexLabeling_iff
/--
info: 'TopComb.AcyclicCat.IsLexTotal.isLexLabeling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsLexTotal.isLexLabeling_iff

#check TopComb.AcyclicCat.HasImprovements.exists_exchange
/--
info: 'TopComb.AcyclicCat.HasImprovements.exists_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.exists_exchange

#check TopComb.AcyclicCat.HasImprovements.isShelling
/--
info: 'TopComb.AcyclicCat.HasImprovements.isShelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isShelling

#check TopComb.AcyclicCat.HasImprovements.isSpanning_iff
/--
info: 'TopComb.AcyclicCat.HasImprovements.isSpanning_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isSpanning_iff

#check TopComb.AcyclicCat.isLexLabeling_iff_isShelling
/--
info: 'TopComb.AcyclicCat.isLexLabeling_iff_isShelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isLexLabeling_iff_isShelling

#check TopComb.AcyclicCat.HasImprovements.isShellable
/--
info: 'TopComb.AcyclicCat.HasImprovements.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isShellable

#check TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge
/--
info: 'TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge

#check TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis
/--
info: 'TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis

#check TopComb.AcyclicCat.HasImprovements.moebius_eq
/--
info: 'TopComb.AcyclicCat.HasImprovements.moebius_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.moebius_eq

#check TopComb.AcyclicCat.HasImprovements.isShelling_interior
/--
info: 'TopComb.AcyclicCat.HasImprovements.isShelling_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isShelling_interior

#check TopComb.AcyclicCat.HasImprovements.isSpanning_interior_iff
/--
info: 'TopComb.AcyclicCat.HasImprovements.isSpanning_interior_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isSpanning_interior_iff

#check TopComb.AcyclicCat.isLexLabeling_iff_isShelling_interior
/--
info: 'TopComb.AcyclicCat.isLexLabeling_iff_isShelling_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isLexLabeling_iff_isShelling_interior

#check TopComb.AcyclicCat.HasImprovements.isShellable_interior
/--
info: 'TopComb.AcyclicCat.HasImprovements.isShellable_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.isShellable_interior

#check TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge_interior
/--
info: 'TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge_interior

#check TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis_interior
/--
info: 'TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis_interior

#check TopComb.AcyclicCat.Augmentation.isInterior_incl
/--
info: 'TopComb.AcyclicCat.Augmentation.isInterior_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Augmentation.isInterior_incl

#check TopComb.isShelling_chainFace
/--
info: 'TopComb.isShelling_chainFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShelling_chainFace

#check TopComb.isSpanning_chainFace_iff
/--
info: 'TopComb.isSpanning_chainFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSpanning_chainFace_iff

#check TopComb.isLexLabeling_iff_isShelling_chainFace
/--
info: 'TopComb.isLexLabeling_iff_isShelling_chainFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLexLabeling_iff_isShelling_chainFace

#check TopComb.isNonpureShellable_orderComplex_of_hasImprovements
/--
info: 'TopComb.isNonpureShellable_orderComplex_of_hasImprovements' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_of_hasImprovements

#check TopComb.nonempty_homotopyEquiv_sphereWedge_orderComplex
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_orderComplex

#check TopComb.mu_bot_top_eq_finsum_mediocre
/--
info: 'TopComb.mu_bot_top_eq_finsum_mediocre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mu_bot_top_eq_finsum_mediocre

#check TopComb.AcyclicCat.LexRefines.isLexLabeling
/--
info: 'TopComb.AcyclicCat.LexRefines.isLexLabeling' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LexRefines.isLexLabeling

#check TopComb.AcyclicCat.IsLexLabeling.map
/--
info: 'TopComb.AcyclicCat.IsLexLabeling.map' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsLexLabeling.map

#check TopComb.AcyclicCat.IsLexLabeling.exists_int
/--
info: 'TopComb.AcyclicCat.IsLexLabeling.exists_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsLexLabeling.exists_int

#check TopComb.AcyclicCat.IsELLabeling.isLexLabeling_of_pairs
/--
info: 'TopComb.AcyclicCat.IsELLabeling.isLexLabeling_of_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.isLexLabeling_of_pairs

#check TopComb.AcyclicCat.IsELLabeling.exists_isLexLabeling_int
/--
info: 'TopComb.AcyclicCat.IsELLabeling.exists_isLexLabeling_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsELLabeling.exists_isLexLabeling_int

#check TopComb.AcyclicCat.PrefixCondition.isLexTotal
/--
info: 'TopComb.AcyclicCat.PrefixCondition.isLexTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.PrefixCondition.isLexTotal

#check TopComb.isELLabeling_of_first_step
/--
info: 'TopComb.isELLabeling_of_first_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isELLabeling_of_first_step

#check TopComb.prefixCondition_of_injective
/--
info: 'TopComb.prefixCondition_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prefixCondition_of_injective

#check TopComb.isELLabeling_orderIso
/--
info: 'TopComb.isELLabeling_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isELLabeling_orderIso

#check TopComb.isELLabeling_comp_iff
/--
info: 'TopComb.isELLabeling_comp_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isELLabeling_comp_iff

#check TopComb.exists_isELLabeling_small
/--
info: 'TopComb.exists_isELLabeling_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isELLabeling_small

#check TopComb.isLexLabeling_iff_of_same_vertex
/--
info: 'TopComb.isLexLabeling_iff_of_same_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLexLabeling_iff_of_same_vertex

#check TopComb.IsElementLabeling.isELLabeling
/--
info: 'TopComb.IsElementLabeling.isELLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsElementLabeling.isELLabeling

#check TopComb.IsElementLabeling.existsUnique_isWeaklyDecreasing
/--
info: 'TopComb.IsElementLabeling.existsUnique_isWeaklyDecreasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsElementLabeling.existsUnique_isWeaklyDecreasing

#check TopComb.nonempty_homotopyEquiv_sphere_properSubset
/--
info: 'TopComb.nonempty_homotopyEquiv_sphere_properSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphere_properSubset

#check TopComb.IsSelectionLabeling.isELLabeling
/--
info: 'TopComb.IsSelectionLabeling.isELLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSelectionLabeling.isELLabeling

#check TopComb.IsSelectionLabeling.exists_equiv_decreasing
/--
info: 'TopComb.IsSelectionLabeling.exists_equiv_decreasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSelectionLabeling.exists_equiv_decreasing

#check TopComb.nonempty_homotopyEquiv_sphereWedge_sizeSelection
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_sizeSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_sizeSelection

#check TopComb.card_decreasingPair_self
/--
info: 'TopComb.card_decreasingPair_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_decreasingPair_self

#check TopComb.card_decreasingPair
/--
info: 'TopComb.card_decreasingPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_decreasingPair

#check TopComb.IsLexSelectionLabeling.isLexLabeling
/--
info: 'TopComb.IsLexSelectionLabeling.isLexLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLexSelectionLabeling.isLexLabeling

#check TopComb.exists_isLexSelectionLabeling
/--
info: 'TopComb.exists_isLexSelectionLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLexSelectionLabeling

#check TopComb.IsLexLabeling.rankSelection
/--
info: 'TopComb.IsLexLabeling.rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLexLabeling.rankSelection

#check TopComb.exists_isLexLabeling_rankSelection
/--
info: 'TopComb.exists_isLexLabeling_rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLexLabeling_rankSelection

#check TopComb.PrefixExample.exists_chains
/--
info: 'TopComb.PrefixExample.exists_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrefixExample.exists_chains

#check TopComb.TwoVeesHat.lexCondition_and_prefixCondition
/--
info: 'TopComb.TwoVeesHat.lexCondition_and_prefixCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoVeesHat.lexCondition_and_prefixCondition

#check TopComb.TwoVeesHat.not_isNonpureShellable
/--
info: 'TopComb.TwoVeesHat.not_isNonpureShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoVeesHat.not_isNonpureShellable

#check TopComb.TwoVeesHat.not_isLexLabeling
/--
info: 'TopComb.TwoVeesHat.not_isLexLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoVeesHat.not_isLexLabeling
