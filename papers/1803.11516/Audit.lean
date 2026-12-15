module

import NeuralCodes

/-! Statements of the formalized results of arXiv:1803.11516 and a `#print axioms` guard for
each. -/

#check NeuralCodes.Code

#check NeuralCodes.Code.complex

#check NeuralCodes.mandatory

#check NeuralCodes.Code.ContainsMandatory

#check NeuralCodes.Code.IsSparse

#check NeuralCodes.IsFacet

#check NeuralCodes.ElemDCollapse

#check NeuralCodes.ElemCollapse

#check NeuralCodes.PaperCollapsible

#check NeuralCodes.Code.LocallyGreat

#check NeuralCodes.Realization

#check NeuralCodes.Realization.LocalObstruction

#check NeuralCodes.Code.IsLocalObstruction

#check NeuralCodes.Code.LocallyGood

#check NeuralCodes.Code.IsConvex

#check NeuralCodes.Code.IsGoodCover

#check NeuralCodes.Code.IsConnected

#check NeuralCodes.coneCode

#check NeuralCodes.collapsibleSearch

#check NeuralCodes.locallyGreatDecide

#check NeuralCodes.chamber

#check NeuralCodes.chamberField

#check NeuralCodes.properSubsets

#check NeuralCodes.HalfSpaces

#check NeuralCodes.HalfSpaces.GP

#check NeuralCodes.HalfSpaces.nerve

#check NeuralCodes.nerveSets

#check NeuralCodes.proposition_B_2

#check NeuralCodes.lemma_5_5

#check NeuralCodes.lemma_5_5_contractible

#check NeuralCodes.lemma_5_6

#check NeuralCodes.collapsibleSearch_eq_true_iff

#check NeuralCodes.collapsibleDecide_eq_true_iff

#check NeuralCodes.locallyGreatDecide_eq_true_iff

#check NeuralCodes.collapsible_of_isContractible_of_card_le_two

#check NeuralCodes.proposition_4_4

#check NeuralCodes.locallyGreatDecide_eq_true_iff_containsMandatory

#check NeuralCodes.theorem_4_3_reduction

#check NeuralCodes.theorem_5_18_reduction

#check NeuralCodes.coneCode_isSparse

#check NeuralCodes.link_coneCode

#check NeuralCodes.example_5_3

#check NeuralCodes.example_5_3_elemDCollapse

#check NeuralCodes.example_5_4

#check NeuralCodes.example_5_13

#check NeuralCodes.example_5_13_containsMandatory

#check NeuralCodes.example_5_14

#check NeuralCodes.Code.LocallyGreat.containsMandatory

#check NeuralCodes.Realization.localObstruction_iff

#check NeuralCodes.Code.IsConvex.isGoodCover

#check NeuralCodes.exists_open_realization

#check NeuralCodes.Code.locallyGood_iff

#check NeuralCodes.proposition_2_18

#check NeuralCodes.proposition_2_18_inter

#check NeuralCodes.Realization.isContractible_link

#check NeuralCodes.Code.IsGoodCover.locallyGood

#check NeuralCodes.Code.IsConvex.locallyGood

#check NeuralCodes.sdHomeomorph

#check NeuralCodes.contractibleSpace_oc_superCodewords

#check NeuralCodes.Code.ContainsMandatory.isGoodCover

#check NeuralCodes.theorem_3_13

#check NeuralCodes.simplexPts

#check NeuralCodes.faceInterior

#check NeuralCodes.cellUnion

#check NeuralCodes.codeV

#check NeuralCodes.codeComplexRealization

#check NeuralCodes.geomReal

#check NeuralCodes.subdivStar

#check NeuralCodes.starCover

#check NeuralCodes.sdiffCode

#check NeuralCodes.proposition_3_2

#check NeuralCodes.remark_3_3

#check NeuralCodes.examples_3_5_3_6_codeV

#check NeuralCodes.lemma_3_7

#check NeuralCodes.lemma_A_1

#check NeuralCodes.lemma_A_2

#check NeuralCodes.proposition_A_3

#check NeuralCodes.contractibleSpace_oc_sdiff

#check NeuralCodes.map_nerve_starCover

#check NeuralCodes.nonempty_homotopyEquiv_oc

#check NeuralCodes.mem_subdivStar_iff

#check NeuralCodes.nonempty_homotopyEquiv_geomReal

#check NeuralCodes.proposition_3_14

#check NeuralCodes.Code.IsGoodCover.isConnected

#check NeuralCodes.proposition_2_19

#check NeuralCodes.example_2_4

#check NeuralCodes.example_2_10

#check NeuralCodes.proposition_3_9

#check NeuralCodes.proposition_3_10

#check NeuralCodes.proposition_3_10_two_code310

#check NeuralCodes.locallyGood_code310

#check NeuralCodes.HalfSpaces.paperCollapsible_nerve

#check NeuralCodes.HalfSpaces.exists_offsets_gp

#check NeuralCodes.lemma_5_9

#check NeuralCodes.lemma_5_9_collapsible

#check NeuralCodes.theorem_5_10

#check NeuralCodes.Code.IsConvex.locallyGreat

#check NeuralCodes.Code.LocallyGreat.locallyGood

#check NeuralCodes.HalfSpaces.nerveInter

#check NeuralCodes.HalfSpaces.lemma_5_7

#check NeuralCodes.proposition_2_15

#check NeuralCodes.corollary_5_12

#check NeuralCodes.proposition_4_4_containsMandatory

#check NeuralCodes.locallyGreatDecide_eq_true_iff_locallyGood

#check NeuralCodes.theorem_4_3_reduction_containsMandatory

#check NeuralCodes.example_5_14_containsMandatory

#check NeuralCodes.proposition_3_10_erase

#check NeuralCodes.example_3_5

#check NeuralCodes.example_3_6

#check NeuralCodes.closure_code312

#check NeuralCodes.Realization.inter_nonempty_iff

#check AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2

#check AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric

/--
info: 'NeuralCodes.proposition_B_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_B_2

/--
info: 'NeuralCodes.lemma_5_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_5

/--
info: 'NeuralCodes.lemma_5_5_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_5_contractible

/--
info: 'NeuralCodes.lemma_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_6

/--
info: 'NeuralCodes.collapsibleSearch_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsibleSearch_eq_true_iff

/--
info: 'NeuralCodes.collapsibleDecide_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsibleDecide_eq_true_iff

/--
info: 'NeuralCodes.locallyGreatDecide_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGreatDecide_eq_true_iff

/--
info: 'NeuralCodes.collapsible_of_isContractible_of_card_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsible_of_isContractible_of_card_le_two

/--
info: 'NeuralCodes.proposition_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_4_4

/--
info: 'NeuralCodes.locallyGreatDecide_eq_true_iff_containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGreatDecide_eq_true_iff_containsMandatory

/--
info: 'NeuralCodes.theorem_4_3_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_reduction

/--
info: 'NeuralCodes.theorem_5_18_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_5_18_reduction

/--
info: 'NeuralCodes.coneCode_isSparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneCode_isSparse

/--
info: 'NeuralCodes.link_coneCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.link_coneCode

/--
info: 'NeuralCodes.example_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_3

/--
info: 'NeuralCodes.example_5_3_elemDCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_3_elemDCollapse

/--
info: 'NeuralCodes.example_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_4

/--
info: 'NeuralCodes.example_5_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_13

/--
info: 'NeuralCodes.example_5_13_containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_13_containsMandatory

/--
info: 'NeuralCodes.example_5_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_14

/--
info: 'NeuralCodes.Code.LocallyGreat.containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.LocallyGreat.containsMandatory

/--
info: 'NeuralCodes.Realization.localObstruction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Realization.localObstruction_iff

/--
info: 'NeuralCodes.Code.IsConvex.isGoodCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsConvex.isGoodCover

/--
info: 'NeuralCodes.exists_open_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_open_realization

/--
info: 'NeuralCodes.Code.locallyGood_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.locallyGood_iff

/--
info: 'NeuralCodes.proposition_2_18' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_2_18

/--
info: 'NeuralCodes.proposition_2_18_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_2_18_inter

/--
info: 'NeuralCodes.Realization.isContractible_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Realization.isContractible_link

/--
info: 'NeuralCodes.Code.IsGoodCover.locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsGoodCover.locallyGood

/--
info: 'NeuralCodes.Code.IsConvex.locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsConvex.locallyGood

/--
info: 'NeuralCodes.sdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sdHomeomorph

/--
info: 'NeuralCodes.contractibleSpace_oc_superCodewords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractibleSpace_oc_superCodewords

/--
info: 'NeuralCodes.Code.ContainsMandatory.isGoodCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.ContainsMandatory.isGoodCover

/--
info: 'NeuralCodes.theorem_3_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_3_13

/--
info: 'NeuralCodes.proposition_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_2

/--
info: 'NeuralCodes.remark_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.remark_3_3

/--
info: 'NeuralCodes.examples_3_5_3_6_codeV' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.examples_3_5_3_6_codeV

/--
info: 'NeuralCodes.codeComplexRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.codeComplexRealization

/--
info: 'NeuralCodes.lemma_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_3_7

/--
info: 'NeuralCodes.lemma_A_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_A_1

/--
info: 'NeuralCodes.lemma_A_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_A_2

/--
info: 'NeuralCodes.proposition_A_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_A_3

/--
info: 'NeuralCodes.contractibleSpace_oc_sdiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractibleSpace_oc_sdiff

/--
info: 'NeuralCodes.map_nerve_starCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.map_nerve_starCover

/--
info: 'NeuralCodes.nonempty_homotopyEquiv_oc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.nonempty_homotopyEquiv_oc

/--
info: 'NeuralCodes.mem_subdivStar_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.mem_subdivStar_iff

/--
info: 'NeuralCodes.nonempty_homotopyEquiv_geomReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.nonempty_homotopyEquiv_geomReal

/--
info: 'NeuralCodes.proposition_3_14' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_14

/--
info: 'NeuralCodes.Code.IsGoodCover.isConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsGoodCover.isConnected

/--
info: 'NeuralCodes.proposition_2_19' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_2_19

/--
info: 'NeuralCodes.example_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_2_4

/--
info: 'NeuralCodes.example_2_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_2_10

/--
info: 'NeuralCodes.proposition_3_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_9

/--
info: 'NeuralCodes.proposition_3_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_10

/--
info: 'NeuralCodes.proposition_3_10_two_code310' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_10_two_code310

/--
info: 'NeuralCodes.locallyGood_code310' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGood_code310

/--
info: 'NeuralCodes.HalfSpaces.paperCollapsible_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.HalfSpaces.paperCollapsible_nerve

/--
info: 'NeuralCodes.HalfSpaces.exists_offsets_gp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.HalfSpaces.exists_offsets_gp

/--
info: 'NeuralCodes.lemma_5_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_9

/--
info: 'NeuralCodes.lemma_5_9_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_9_collapsible

/--
info: 'NeuralCodes.theorem_5_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_5_10

/--
info: 'NeuralCodes.Code.IsConvex.locallyGreat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsConvex.locallyGreat

/--
info: 'NeuralCodes.Code.LocallyGreat.locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.LocallyGreat.locallyGood

/--
info: 'NeuralCodes.HalfSpaces.lemma_5_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.HalfSpaces.lemma_5_7

/--
info: 'NeuralCodes.proposition_2_15' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_2_15

/--
info: 'NeuralCodes.corollary_5_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.corollary_5_12

/--
info: 'NeuralCodes.proposition_4_4_containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_4_4_containsMandatory

/--
info: 'NeuralCodes.locallyGreatDecide_eq_true_iff_locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGreatDecide_eq_true_iff_locallyGood

/--
info: 'NeuralCodes.theorem_4_3_reduction_containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_reduction_containsMandatory

/--
info: 'NeuralCodes.example_5_14_containsMandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_14_containsMandatory

/--
info: 'NeuralCodes.proposition_3_10_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_3_10_erase

/--
info: 'NeuralCodes.example_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_3_5

/--
info: 'NeuralCodes.example_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_3_6

/--
info: 'NeuralCodes.closure_code312' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.closure_code312

/--
info: 'NeuralCodes.Realization.inter_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Realization.inter_nonempty_iff

/--
info: 'AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2

/--
info: 'AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric
