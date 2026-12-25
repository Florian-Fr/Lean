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

#check NeuralCodes.Rows

#check NeuralCodes.wordSet

#check NeuralCodes.listComplex

#check NeuralCodes.goodLists

#check NeuralCodes.greatLists

#check NeuralCodes.sparseLists

#check NeuralCodes.sparseGood

#check NeuralCodes.contractibleDim

#check NeuralCodes.exactContractible

#check NeuralCodes.sparseGoodCover

#check NeuralCodes.validFaceList

#check NeuralCodes.collapseLists

#check NeuralCodes.codeFaces

#check NeuralCodes.missingFaces

#check NeuralCodes.linkFaces

#check NeuralCodes.recognizeGreat

#check NeuralCodes.coneLists

#check NeuralCodes.linkTest

#check NeuralCodes.combine

#check NeuralCodes.padDimension

#check NeuralCodes.Encodes

#check NeuralCodes.incidenceRow

#check NeuralCodes.coneTape

#check NeuralCodes.coneMachine

#check NeuralCodes.PolyReduces

#check NeuralCodes.collapseProblem

#check NeuralCodes.greatnessProblem

#check NeuralCodes.contractibilityProblem

#check NeuralCodes.goodnessProblem

#check NeuralCodes.CollapseCert.Steps

#check NeuralCodes.CollapseCert.verify

#check NeuralCodes.GreatCert.Witness

#check NeuralCodes.GreatCert.verify

#check NeuralCodes.GreatCert.testBound

#check NeuralCodes.remark_2_5

#check NeuralCodes.properties_of_erase_eq

#check NeuralCodes.Code.complex_eq_of_erase_eq

#check NeuralCodes.Code.locallyGood_iff_of_erase_eq

#check NeuralCodes.Code.locallyGreat_iff_of_erase_eq

#check NeuralCodes.proposition_2_16

#check NeuralCodes.example_5_13_not_isConvex

#check NeuralCodes.example_5_13_locallyGreat_not_isConvex

#check NeuralCodes.Code.IsSparse.card_add_card_le_of_mem_link

#check NeuralCodes.contractible_implies_collapsible_iff_good_implies_great

#check NeuralCodes.coneCode_bing_isSparse_iff

#check NeuralCodes.good_implies_great_iff_sparsity_le_three

#check NeuralCodes.contractible_implies_collapsible_iff_dimension_le_one

#check NeuralCodes.CollapseCert.verify_tests_le

#check NeuralCodes.CollapseCert.verify_sound

#check NeuralCodes.CollapseCert.collapsible_iff_certificate

#check NeuralCodes.CollapseCert.paperCollapsible_iff_certificate

#check NeuralCodes.primrec_collapseLists

#check NeuralCodes.collapseLists_iff_collapsible

#check NeuralCodes.proposition_B_2_of_finite_faces

#check NeuralCodes.collapseLists_iff

#check NeuralCodes.primrec_greatLists

#check NeuralCodes.greatLists_iff

#check NeuralCodes.length_missingFaces_le

#check NeuralCodes.length_all_linkFaces_le

#check NeuralCodes.exists_numbering

#check NeuralCodes.listComplex_eq_map

#check NeuralCodes.sparseLists_iff

#check NeuralCodes.goodLists_iff

#check NeuralCodes.greatLists_iff_locallyGreat

#check NeuralCodes.primrec_sparseLists

#check NeuralCodes.validFaceList_iff

#check NeuralCodes.validFaceList_iff_erase

#check NeuralCodes.primrec_validFaceList

#check NeuralCodes.primrec_collapsibleFaceList

#check NeuralCodes.primrec_coneLists

#check NeuralCodes.mem_wordSet_coneLists

#check NeuralCodes.link_coneLists

#check NeuralCodes.goodLists_coneLists_iff

#check NeuralCodes.greatLists_coneLists_iff

#check NeuralCodes.sparseLists_coneLists_iff

#check NeuralCodes.contractibleDim_reduces

#check NeuralCodes.collapsible_reduces_greatLists

#check NeuralCodes.isContractible_sup_iff

#check NeuralCodes.collapsible_sup_iff

#check NeuralCodes.primrec_combine

#check NeuralCodes.combine_iff

#check NeuralCodes.sparseLists_combine

#check NeuralCodes.primrec_linkTest

#check NeuralCodes.sparseLists_linkTest

#check NeuralCodes.isContractible_linkTest_iff

#check NeuralCodes.collapsible_linkTest_iff

#check NeuralCodes.contractibleDim_manyOneEquiv

#check NeuralCodes.computable_contractibility_iff_localGoodness

#check NeuralCodes.theorem_4_3_undecidability_iff

#check NeuralCodes.five_sparse_undecidability_iff

#check NeuralCodes.proposition_4_4_primrec

#check NeuralCodes.primrec_contractibleDim_one

#check NeuralCodes.collapsibility_manyOneEquiv_greatLists

#check NeuralCodes.primrec_padDimension

#check NeuralCodes.exactContractible_padDimension

#check NeuralCodes.exactContractible_manyOneEquiv

#check NeuralCodes.exactContractible_manyOneEquiv_sparseGood

#check NeuralCodes.lemma_4_2_iff_theorem_4_3

#check NeuralCodes.theorem_5_18_primrec

#check NeuralCodes.recognizeGreat_iff

#check NeuralCodes.recognizeGreat_iff_locallyGood

#check NeuralCodes.sparseGoodCover_iff

#check NeuralCodes.theorem_4_3_goodCover

#check NeuralCodes.GreatCert.greatLists_iff_certificate

#check NeuralCodes.GreatCert.locallyGreat_iff_certificate

#check NeuralCodes.GreatCert.verify_size_le

#check NeuralCodes.GreatCert.verify_tests_le

#check NeuralCodes.length_coneTape

/--
info: 'NeuralCodes.length_coneTape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_coneTape

#check NeuralCodes.length_coneTape_le

/--
info: 'NeuralCodes.length_coneTape_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_coneTape_le

#check NeuralCodes.coneMachine_run

#check NeuralCodes.coneMachine_time

#check NeuralCodes.coneTapePolyTime

#check NeuralCodes.postCone

#check NeuralCodes.postCone_finite

#check NeuralCodes.Encodes.width

#check NeuralCodes.Encodes.unique

#check NeuralCodes.Encodes.nonempty

#check NeuralCodes.exists_tape

#check NeuralCodes.Encodes.coneTape

#check NeuralCodes.coneTape_correct

#check NeuralCodes.tableAnswer_unique

#check NeuralCodes.collapseProblem_cone

#check NeuralCodes.contractibilityProblem_cone

#check NeuralCodes.theorem_5_18_polyTime

#check NeuralCodes.theorem_4_3_polyTime

#check NeuralCodes.closed_example_2_16

/--
info: 'NeuralCodes.remark_2_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.remark_2_5

/--
info: 'NeuralCodes.properties_of_erase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.properties_of_erase_eq

/--
info: 'NeuralCodes.Code.complex_eq_of_erase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.complex_eq_of_erase_eq

/--
info: 'NeuralCodes.Code.locallyGood_iff_of_erase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.locallyGood_iff_of_erase_eq

/--
info: 'NeuralCodes.Code.locallyGreat_iff_of_erase_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.locallyGreat_iff_of_erase_eq

/--
info: 'NeuralCodes.proposition_2_16' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_2_16

/--
info: 'NeuralCodes.example_5_13_not_isConvex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_13_not_isConvex

/--
info: 'NeuralCodes.example_5_13_locallyGreat_not_isConvex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.example_5_13_locallyGreat_not_isConvex

/--
info: 'NeuralCodes.Code.IsSparse.card_add_card_le_of_mem_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsSparse.card_add_card_le_of_mem_link

/--
info: 'NeuralCodes.contractible_implies_collapsible_iff_good_implies_great' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractible_implies_collapsible_iff_good_implies_great

/--
info: 'NeuralCodes.coneCode_bing_isSparse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneCode_bing_isSparse_iff

/--
info: 'NeuralCodes.good_implies_great_iff_sparsity_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.good_implies_great_iff_sparsity_le_three

/--
info: 'NeuralCodes.contractible_implies_collapsible_iff_dimension_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractible_implies_collapsible_iff_dimension_le_one

/--
info: 'NeuralCodes.CollapseCert.verify_tests_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.CollapseCert.verify_tests_le

/--
info: 'NeuralCodes.CollapseCert.verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.CollapseCert.verify_sound

/--
info: 'NeuralCodes.CollapseCert.collapsible_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.CollapseCert.collapsible_iff_certificate

/--
info: 'NeuralCodes.CollapseCert.paperCollapsible_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.CollapseCert.paperCollapsible_iff_certificate

/--
info: 'NeuralCodes.primrec_collapseLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_collapseLists

/--
info: 'NeuralCodes.collapseLists_iff_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseLists_iff_collapsible

/--
info: 'NeuralCodes.proposition_B_2_of_finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_B_2_of_finite_faces

/--
info: 'NeuralCodes.collapseLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseLists_iff

/--
info: 'NeuralCodes.primrec_greatLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_greatLists

/--
info: 'NeuralCodes.greatLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.greatLists_iff

/--
info: 'NeuralCodes.length_missingFaces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_missingFaces_le

/--
info: 'NeuralCodes.length_all_linkFaces_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_all_linkFaces_le

/--
info: 'NeuralCodes.exists_numbering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_numbering

/--
info: 'NeuralCodes.listComplex_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.listComplex_eq_map

/--
info: 'NeuralCodes.sparseLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseLists_iff

/--
info: 'NeuralCodes.goodLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.goodLists_iff

/--
info: 'NeuralCodes.greatLists_iff_locallyGreat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.greatLists_iff_locallyGreat

/--
info: 'NeuralCodes.primrec_sparseLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_sparseLists

/--
info: 'NeuralCodes.validFaceList_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.validFaceList_iff

/--
info: 'NeuralCodes.validFaceList_iff_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.validFaceList_iff_erase

/--
info: 'NeuralCodes.primrec_validFaceList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_validFaceList

/--
info: 'NeuralCodes.primrec_collapsibleFaceList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_collapsibleFaceList

/--
info: 'NeuralCodes.primrec_coneLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_coneLists

/--
info: 'NeuralCodes.mem_wordSet_coneLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.mem_wordSet_coneLists

/--
info: 'NeuralCodes.link_coneLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.link_coneLists

/--
info: 'NeuralCodes.goodLists_coneLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.goodLists_coneLists_iff

/--
info: 'NeuralCodes.greatLists_coneLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.greatLists_coneLists_iff

/--
info: 'NeuralCodes.sparseLists_coneLists_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseLists_coneLists_iff

/--
info: 'NeuralCodes.contractibleDim_reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractibleDim_reduces

/--
info: 'NeuralCodes.collapsible_reduces_greatLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsible_reduces_greatLists

/--
info: 'NeuralCodes.isContractible_sup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isContractible_sup_iff

/--
info: 'NeuralCodes.collapsible_sup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsible_sup_iff

/--
info: 'NeuralCodes.primrec_combine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_combine

/--
info: 'NeuralCodes.combine_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.combine_iff

/--
info: 'NeuralCodes.sparseLists_combine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseLists_combine

/--
info: 'NeuralCodes.primrec_linkTest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_linkTest

/--
info: 'NeuralCodes.sparseLists_linkTest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseLists_linkTest

/--
info: 'NeuralCodes.isContractible_linkTest_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isContractible_linkTest_iff

/--
info: 'NeuralCodes.collapsible_linkTest_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsible_linkTest_iff

/--
info: 'NeuralCodes.contractibleDim_manyOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractibleDim_manyOneEquiv

/--
info: 'NeuralCodes.computable_contractibility_iff_localGoodness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.computable_contractibility_iff_localGoodness

/--
info: 'NeuralCodes.theorem_4_3_undecidability_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_undecidability_iff

/--
info: 'NeuralCodes.five_sparse_undecidability_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.five_sparse_undecidability_iff

/--
info: 'NeuralCodes.proposition_4_4_primrec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.proposition_4_4_primrec

/--
info: 'NeuralCodes.primrec_contractibleDim_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_contractibleDim_one

/--
info: 'NeuralCodes.collapsibility_manyOneEquiv_greatLists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapsibility_manyOneEquiv_greatLists

/--
info: 'NeuralCodes.primrec_padDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_padDimension

/--
info: 'NeuralCodes.exactContractible_padDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exactContractible_padDimension

/--
info: 'NeuralCodes.exactContractible_manyOneEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exactContractible_manyOneEquiv

/--
info: 'NeuralCodes.exactContractible_manyOneEquiv_sparseGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exactContractible_manyOneEquiv_sparseGood

/--
info: 'NeuralCodes.lemma_4_2_iff_theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_4_2_iff_theorem_4_3

/--
info: 'NeuralCodes.theorem_5_18_primrec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_5_18_primrec

/--
info: 'NeuralCodes.recognizeGreat_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.recognizeGreat_iff

/--
info: 'NeuralCodes.recognizeGreat_iff_locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.recognizeGreat_iff_locallyGood

/--
info: 'NeuralCodes.sparseGoodCover_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseGoodCover_iff

/--
info: 'NeuralCodes.theorem_4_3_goodCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_goodCover

/--
info: 'NeuralCodes.GreatCert.greatLists_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.GreatCert.greatLists_iff_certificate

/--
info: 'NeuralCodes.GreatCert.locallyGreat_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.GreatCert.locallyGreat_iff_certificate

/--
info: 'NeuralCodes.GreatCert.verify_size_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.GreatCert.verify_size_le

/--
info: 'NeuralCodes.GreatCert.verify_tests_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.GreatCert.verify_tests_le

/--
info: 'NeuralCodes.coneMachine_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneMachine_run

/--
info: 'NeuralCodes.coneMachine_time' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneMachine_time

/--
info: 'NeuralCodes.coneTapePolyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneTapePolyTime

/--
info: 'NeuralCodes.postCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.postCone

/--
info: 'NeuralCodes.postCone_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.postCone_finite

/--
info: 'NeuralCodes.Encodes.width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Encodes.width

/--
info: 'NeuralCodes.Encodes.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Encodes.unique

/--
info: 'NeuralCodes.Encodes.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Encodes.nonempty

/--
info: 'NeuralCodes.exists_tape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_tape

/--
info: 'NeuralCodes.Encodes.coneTape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Encodes.coneTape

/--
info: 'NeuralCodes.coneTape_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneTape_correct

/--
info: 'NeuralCodes.tableAnswer_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.tableAnswer_unique

/--
info: 'NeuralCodes.collapseProblem_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseProblem_cone

/--
info: 'NeuralCodes.contractibilityProblem_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.contractibilityProblem_cone

/--
info: 'NeuralCodes.theorem_5_18_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_5_18_polyTime

/--
info: 'NeuralCodes.theorem_4_3_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_polyTime

/--
info: 'NeuralCodes.closed_example_2_16' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.closed_example_2_16

#check NeuralCodes.length_codeFaces_le

/--
info: 'NeuralCodes.length_codeFaces_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_codeFaces_le

#check NeuralCodes.exists_card_eq_of_mem

/--
info: 'NeuralCodes.exists_card_eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_card_eq_of_mem

/-! Small instances of the uniform algorithms, including repeated labels, a disconnected
link, and certificates of the wrong length or with an invalid index. -/

open NeuralCodes
example : recognizeGreat [] = true := by decide +kernel
example : recognizeGreat [[8, 3, 8], [3, 8]] = true := by decide +kernel
example : recognizeGreat [[0, 1], [0, 2]] = false := by decide +kernel
example : coneTape [some true, none] = [some true, some false, none, some true, some true, none] :=
  by decide +kernel
example : (GreatCert.verify [[0, 1]] [[], []]).1 = true := by decide +kernel
example : (GreatCert.verify [[0, 1]] [[]]).1 = false := by decide +kernel
example : (GreatCert.verify [[0, 1]] [[(2, 0)], []]).1 = false := by decide +kernel

/-! Grid witnesses and finite-stack verification for Lemmas 4.2 and 5.17. -/

#check NeuralCodes.Stack.Op

#check NeuralCodes.Stack.Machine

#check NeuralCodes.Stack.Program

#check NeuralCodes.Stack.Program.Run

#check NeuralCodes.Stack.Tests

#check NeuralCodes.OrderCert.Entry

#check NeuralCodes.OrderCert.OK

#check NeuralCodes.OrderCert.Before

#check NeuralCodes.OrderCert.Valid

#check NeuralCodes.OrderCert.Letter

#check NeuralCodes.OrderCert.ProofTape

#check NeuralCodes.OrderCert.pack

#check NeuralCodes.OrderCert.accepts

#check NeuralCodes.OrderCert.acceptsTable

#check NeuralCodes.OrderCert.shape

#check NeuralCodes.OrderCert.closedRows

#check NeuralCodes.OrderCert.verify

#check NeuralCodes.TableNP

#check NeuralCodes.InNP

#check NeuralCodes.collapsibleTapes

#check NeuralCodes.Grid.cube

#check NeuralCodes.Grid.Node

#check NeuralCodes.Grid.Witness

#check NeuralCodes.Grid.weight

#check NeuralCodes.Grid.Table

#check NeuralCodes.Grid.Check

#check NeuralCodes.Grid.checkBool

#check NeuralCodes.Grid.hasWitness

#check NeuralCodes.Grid.trial

#check NeuralCodes.Grid.search

#check NeuralCodes.Grid.searchLinks

#check NeuralCodes.Grid.Bounds

#check NeuralCodes.Stack.Machine.compile

#check NeuralCodes.Stack.Program.compile

#check NeuralCodes.Stack.Tests.allSuffix

#check NeuralCodes.Stack.tests_invariant

#check NeuralCodes.Stack.tests_scan

#check NeuralCodes.Stack.Tests.neg

#check NeuralCodes.Stack.Tests.conj

#check NeuralCodes.Stack.Tests.disj

#check NeuralCodes.Stack.Tests.imp

#check NeuralCodes.Stack.Tests.exSuffix

#check NeuralCodes.Stack.Tests.machine

#check NeuralCodes.Stack.Tests.lift

#check NeuralCodes.OrderCert.Valid.length_eq

#check NeuralCodes.OrderCert.Valid.length_le

#check NeuralCodes.OrderCert.collapsible_iff

#check NeuralCodes.OrderCert.mem_pairs_iff

#check NeuralCodes.OrderCert.pairwise_pairs_iff

#check NeuralCodes.OrderCert.inputRow_iff

#check NeuralCodes.OrderCert.exists_proofTape

#check NeuralCodes.OrderCert.tests_length

#check NeuralCodes.OrderCert.tests_count

#check NeuralCodes.OrderCert.tests_subBits

#check NeuralCodes.OrderCert.tests_marker

#check NeuralCodes.OrderCert.tests_active

#check NeuralCodes.OrderCert.tests_boundary

#check NeuralCodes.OrderCert.tests_width

#check NeuralCodes.OrderCert.sound_on_table

#check NeuralCodes.OrderCert.accepts_iff_collapsible

#check NeuralCodes.OrderCert.polynomial_verifier

#check NeuralCodes.OrderCert.polynomial_table_verifier

#check NeuralCodes.length_pack

#check NeuralCodes.lemma_5_17_inNP

#check NeuralCodes.OrderCert.tests_erase

#check NeuralCodes.OrderCert.shape_iff

#check NeuralCodes.OrderCert.closedRows_iff

#check NeuralCodes.pack_injective

#check NeuralCodes.acceptsTable_sound

#check NeuralCodes.acceptsTable_complete

#check NeuralCodes.lemma_5_17_verifier

#check NeuralCodes.lemma_5_17_language_inNP

#check NeuralCodes.OrderCert.verify_iff

#check NeuralCodes.OrderCert.verify_polyTime

#check NeuralCodes.OrderCert.collapsibleTapes_iff

#check NeuralCodes.Grid.isCompact_cube

#check NeuralCodes.Grid.normalize

#check NeuralCodes.Grid.posSet_normalize

#check NeuralCodes.Grid.contractible_cube_iff

#check NeuralCodes.Grid.witness_of_isContractible

#check NeuralCodes.Grid.continuous_weight

#check NeuralCodes.Grid.weight_nonneg

#check NeuralCodes.Grid.sum_weight

#check NeuralCodes.Grid.exists_weight_pos

#check NeuralCodes.Grid.weight_pos_iff

#check NeuralCodes.Grid.near_of_weight_pos

#check NeuralCodes.Grid.supp_subset_of_weight_pos

#check NeuralCodes.Grid.time_zero_of_weight_pos

#check NeuralCodes.Grid.time_one_of_weight_pos

#check NeuralCodes.Grid.isContractible_of_witness

#check NeuralCodes.Grid.mem_tuples

#check NeuralCodes.Grid.check_iff_witness

#check NeuralCodes.Grid.primrec_tuples

#check NeuralCodes.Grid.primrec_check

#check NeuralCodes.Grid.checkBool_eq_true_iff

#check NeuralCodes.Grid.primrec_checkBool

#check NeuralCodes.Grid.exists_witness_iff

#check NeuralCodes.Grid.primrec_trial

#check NeuralCodes.Grid.trial_iff

#check NeuralCodes.Grid.search_partrec

#check NeuralCodes.Grid.search_dom

#check NeuralCodes.Grid.search_spec

#check NeuralCodes.Grid.contractibility_re

#check NeuralCodes.Grid.exactContractible_re

#check NeuralCodes.Grid.searchLinks_partrec

#check NeuralCodes.Grid.searchLinks_dom

#check NeuralCodes.Grid.localGoodness_re

#check NeuralCodes.Grid.sparseGood_re

#check NeuralCodes.Grid.sparseGoodCover_re

#check NeuralCodes.Grid.theorem_4_3_iff_not_re_noncontractible

#check NeuralCodes.Grid.hasWitness_iff

#check NeuralCodes.Grid.primrec_hasWitnessBool

#check NeuralCodes.Grid.primrec_hasWitness

#check NeuralCodes.Grid.primrec_allCodes

#check NeuralCodes.Grid.length_allCodes

#check NeuralCodes.Grid.mem_allCodes

#check NeuralCodes.Grid.allCodes_bounded

#check NeuralCodes.Grid.exists_computable_maximum

#check NeuralCodes.Grid.exists_computable_bound

#check NeuralCodes.Grid.decidable_of_bound

#check NeuralCodes.Grid.least_bound_of_decidable

#check NeuralCodes.Grid.computable_iff_bound

#check NeuralCodes.Grid.theorem_4_3_iff_unbounded

/--
info: 'NeuralCodes.Stack.Machine.compile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Machine.compile

/--
info: 'NeuralCodes.Stack.Program.compile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Program.compile

/--
info: 'NeuralCodes.Stack.Tests.allSuffix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.allSuffix

/--
info: 'NeuralCodes.Stack.tests_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.tests_invariant

/--
info: 'NeuralCodes.Stack.tests_scan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.tests_scan

/--
info: 'NeuralCodes.Stack.Tests.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.neg

/--
info: 'NeuralCodes.Stack.Tests.conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.conj

/--
info: 'NeuralCodes.Stack.Tests.disj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.disj

/--
info: 'NeuralCodes.Stack.Tests.imp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.imp

/--
info: 'NeuralCodes.Stack.Tests.exSuffix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.exSuffix

/--
info: 'NeuralCodes.Stack.Tests.machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.machine

/--
info: 'NeuralCodes.Stack.Tests.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.lift

/--
info: 'NeuralCodes.OrderCert.Valid.length_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.Valid.length_eq

/--
info: 'NeuralCodes.OrderCert.Valid.length_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.Valid.length_le

/--
info: 'NeuralCodes.OrderCert.collapsible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.collapsible_iff

/--
info: 'NeuralCodes.OrderCert.mem_pairs_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.mem_pairs_iff

/--
info: 'NeuralCodes.OrderCert.pairwise_pairs_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.pairwise_pairs_iff

/--
info: 'NeuralCodes.OrderCert.inputRow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.inputRow_iff

/--
info: 'NeuralCodes.OrderCert.exists_proofTape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.exists_proofTape

/--
info: 'NeuralCodes.OrderCert.tests_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_length

/--
info: 'NeuralCodes.OrderCert.tests_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_count

/--
info: 'NeuralCodes.OrderCert.tests_subBits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_subBits

/--
info: 'NeuralCodes.OrderCert.tests_marker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_marker

/--
info: 'NeuralCodes.OrderCert.tests_active' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_active

/--
info: 'NeuralCodes.OrderCert.tests_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_boundary

/--
info: 'NeuralCodes.OrderCert.tests_width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_width

/--
info: 'NeuralCodes.OrderCert.sound_on_table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.sound_on_table

/--
info: 'NeuralCodes.OrderCert.accepts_iff_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.accepts_iff_collapsible

/--
info: 'NeuralCodes.OrderCert.polynomial_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.polynomial_verifier

/--
info: 'NeuralCodes.OrderCert.polynomial_table_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.polynomial_table_verifier

/--
info: 'NeuralCodes.length_pack' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.length_pack

/--
info: 'NeuralCodes.lemma_5_17_inNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_17_inNP

/--
info: 'NeuralCodes.OrderCert.tests_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.tests_erase

/--
info: 'NeuralCodes.OrderCert.shape_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.shape_iff

/--
info: 'NeuralCodes.OrderCert.closedRows_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.closedRows_iff

/--
info: 'NeuralCodes.pack_injective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.pack_injective

/--
info: 'NeuralCodes.acceptsTable_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.acceptsTable_sound

/--
info: 'NeuralCodes.acceptsTable_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.acceptsTable_complete

/--
info: 'NeuralCodes.lemma_5_17_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_17_verifier

/--
info: 'NeuralCodes.lemma_5_17_language_inNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_17_language_inNP

/--
info: 'NeuralCodes.OrderCert.verify_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.verify_iff

/--
info: 'NeuralCodes.OrderCert.verify_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.verify_polyTime

/--
info: 'NeuralCodes.OrderCert.collapsibleTapes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.collapsibleTapes_iff

/--
info: 'NeuralCodes.Grid.isCompact_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.isCompact_cube

/--
info: 'NeuralCodes.Grid.normalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.normalize

/--
info: 'NeuralCodes.Grid.posSet_normalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.posSet_normalize

/--
info: 'NeuralCodes.Grid.contractible_cube_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.contractible_cube_iff

/--
info: 'NeuralCodes.Grid.witness_of_isContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.witness_of_isContractible

/--
info: 'NeuralCodes.Grid.continuous_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.continuous_weight

/--
info: 'NeuralCodes.Grid.weight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.weight_nonneg

/--
info: 'NeuralCodes.Grid.sum_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.sum_weight

/--
info: 'NeuralCodes.Grid.exists_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.exists_weight_pos

/--
info: 'NeuralCodes.Grid.weight_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.weight_pos_iff

/--
info: 'NeuralCodes.Grid.near_of_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.near_of_weight_pos

/--
info: 'NeuralCodes.Grid.supp_subset_of_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.supp_subset_of_weight_pos

/--
info: 'NeuralCodes.Grid.time_zero_of_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.time_zero_of_weight_pos

/--
info: 'NeuralCodes.Grid.time_one_of_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.time_one_of_weight_pos

/--
info: 'NeuralCodes.Grid.isContractible_of_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.isContractible_of_witness

/--
info: 'NeuralCodes.Grid.mem_tuples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.mem_tuples

/--
info: 'NeuralCodes.Grid.check_iff_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.check_iff_witness

/--
info: 'NeuralCodes.Grid.primrec_tuples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_tuples

/--
info: 'NeuralCodes.Grid.primrec_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_check

/--
info: 'NeuralCodes.Grid.checkBool_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.checkBool_eq_true_iff

/--
info: 'NeuralCodes.Grid.primrec_checkBool' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_checkBool

/--
info: 'NeuralCodes.Grid.exists_witness_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.exists_witness_iff

/--
info: 'NeuralCodes.Grid.primrec_trial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_trial

/--
info: 'NeuralCodes.Grid.trial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.trial_iff

/--
info: 'NeuralCodes.Grid.search_partrec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.search_partrec

/--
info: 'NeuralCodes.Grid.search_dom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.search_dom

/--
info: 'NeuralCodes.Grid.search_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.search_spec

/--
info: 'NeuralCodes.Grid.contractibility_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.contractibility_re

/--
info: 'NeuralCodes.Grid.exactContractible_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.exactContractible_re

/--
info: 'NeuralCodes.Grid.searchLinks_partrec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.searchLinks_partrec

/--
info: 'NeuralCodes.Grid.searchLinks_dom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.searchLinks_dom

/--
info: 'NeuralCodes.Grid.localGoodness_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.localGoodness_re

/--
info: 'NeuralCodes.Grid.sparseGood_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.sparseGood_re

/--
info: 'NeuralCodes.Grid.sparseGoodCover_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.sparseGoodCover_re

/--
info: 'NeuralCodes.Grid.theorem_4_3_iff_not_re_noncontractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.theorem_4_3_iff_not_re_noncontractible

/--
info: 'NeuralCodes.Grid.hasWitness_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.hasWitness_iff

/--
info: 'NeuralCodes.Grid.primrec_hasWitnessBool' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_hasWitnessBool

/--
info: 'NeuralCodes.Grid.primrec_hasWitness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_hasWitness

/--
info: 'NeuralCodes.Grid.primrec_allCodes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.primrec_allCodes

/--
info: 'NeuralCodes.Grid.length_allCodes' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.length_allCodes

/--
info: 'NeuralCodes.Grid.mem_allCodes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.mem_allCodes

/--
info: 'NeuralCodes.Grid.allCodes_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.allCodes_bounded

/--
info: 'NeuralCodes.Grid.exists_computable_maximum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.exists_computable_maximum

/--
info: 'NeuralCodes.Grid.exists_computable_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.exists_computable_bound

/--
info: 'NeuralCodes.Grid.decidable_of_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.decidable_of_bound

/--
info: 'NeuralCodes.Grid.least_bound_of_decidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.least_bound_of_decidable

/--
info: 'NeuralCodes.Grid.computable_iff_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.computable_iff_bound

/--
info: 'NeuralCodes.Grid.theorem_4_3_iff_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Grid.theorem_4_3_iff_unbounded

/-! Input syntax, valid and invalid collapse certificates, and finite mesh tests. -/

open NeuralCodes.OrderCert in
example : verify (pack [some true, none] [some (true, true)]) = true := by decide +kernel

open NeuralCodes.OrderCert in
example : verify (pack [some true] [some (true, true)]) = false := by decide +kernel

open NeuralCodes.OrderCert in
example : verify (pack [some true, none] [some (false, true)]) = false := by decide +kernel

open NeuralCodes.OrderCert in
example : verify (pack [some true, some false, none, some false, some true, none,
    some true, some true, none] [some (true, true), some (false, true), none,
    some (false, false), some (true, true)]) = true := by decide +kernel

open NeuralCodes.OrderCert in
example : verify (pack [some true, some false, none, some true, some true, none]
    [some (true, true), some (false, true), none, some (true, true), some (false, false)]) =
    false := by decide +kernel

example : Grid.hasWitness [[0]] 1 1 = true := by decide +kernel
example : Grid.hasWitness [[0]] 1 0 = false := by decide +kernel
example : Grid.hasWitness [] 1 1 = false := by decide +kernel
example : Grid.hasWitness [[0], [1]] 2 1 = false := by decide +kernel
example : Grid.hasWitness [[0,1]] 2 1 = true := by decide +kernel

/- The pair 1 ⊂ 12 followed by vertex 3 is in order, but face 2 is absent. -/
open NeuralCodes.OrderCert in
example : verify (pack [some true, some false, some false, none,
    some true, some true, some false, none, some false, some false, some true, none]
    [some (true, true), some (false, true), some (false, false), none,
      some (false, false), some (false, false), some (true, true)]) = false := by decide +kernel

/-! Three-literal formulas, the collapse problem in Lemma 5.17 and Theorem 5.18. -/

#check NeuralCodes.SAT.Formula

#check NeuralCodes.SAT.Satisfiable

#check NeuralCodes.SAT.ball

#check NeuralCodes.SAT.signal

#check NeuralCodes.SAT.side

#check NeuralCodes.SAT.disk

#check NeuralCodes.SAT.DiskData

#check NeuralCodes.SAT.Route

#check NeuralCodes.SAT.Gate

#check NeuralCodes.SAT.Wire

#check NeuralCodes.SAT.Vertex

#check NeuralCodes.SAT.Port

#check NeuralCodes.SAT.Uses

#check NeuralCodes.SAT.makeRoute

#check NeuralCodes.SAT.gDisk

#check NeuralCodes.SAT.network

#check NeuralCodes.SAT.networkFaces

#check NeuralCodes.SAT.vertices

#check NeuralCodes.SAT.vertexBound

#check NeuralCodes.SAT.faceBound

#check NeuralCodes.SAT.numbered

#check NeuralCodes.SAT.numberedFaces

#check NeuralCodes.SAT.formulaCode

#check NeuralCodes.SAT.formulaTape

#check NeuralCodes.SAT.Instance

#check NeuralCodes.SAT.encode

#check NeuralCodes.SAT.decode

#check NeuralCodes.SAT.threeSAT

#check NeuralCodes.SAT.toCollapse

#check NeuralCodes.SAT.toGreat

#check NeuralCodes.SAT.outputBound

#check NeuralCodes.extend_collapse

#check NeuralCodes.SAT.schedule

#check NeuralCodes.SAT.assemble

#check NeuralCodes.SAT.attach_leaves

#check NeuralCodes.SAT.first_loss

#check NeuralCodes.SAT.ball_collapses

#check NeuralCodes.SAT.side_collapses

#check NeuralCodes.SAT.signal_maximal

#check NeuralCodes.SAT.switch_triangle

#check NeuralCodes.SAT.switch_signal

#check NeuralCodes.SAT.bBall_collapse

#check NeuralCodes.SAT.bSide_collapse

#check NeuralCodes.SAT.bBall_inter

#check NeuralCodes.SAT.bBall_edges

#check NeuralCodes.SAT.bSide_edges

#check NeuralCodes.SAT.DiskData.lost_port

#check NeuralCodes.SAT.DiskData.lost_port_of_collapses

#check NeuralCodes.SAT.DiskData.first_loss

#check NeuralCodes.SAT.DiskData.collapse

#check NeuralCodes.SAT.DiskData.fixed

#check NeuralCodes.SAT.exists_gate_walk

#check NeuralCodes.SAT.edge_injective

#check NeuralCodes.SAT.route_exists

#check NeuralCodes.SAT.makeRoute_bound

#check NeuralCodes.SAT.gDisk_edges

#check NeuralCodes.SAT.gDisk_lost_port

#check NeuralCodes.SAT.gDisk_first_loss

#check NeuralCodes.SAT.gDisk_collapse

#check NeuralCodes.SAT.gDisk_fixed

#check NeuralCodes.SAT.time_cut

#check NeuralCodes.SAT.kept_or_later

#check NeuralCodes.SAT.residue_collapse

#check NeuralCodes.SAT.network_closed

#check NeuralCodes.SAT.network_max

#check NeuralCodes.SAT.network_ne_bot

#check NeuralCodes.SAT.network_dim

#check NeuralCodes.SAT.network_sound

#check NeuralCodes.SAT.network_to_residue

#check NeuralCodes.SAT.network_complete

#check NeuralCodes.SAT.total_length

#check NeuralCodes.SAT.vertices_bound

#check NeuralCodes.SAT.mem_vertices

#check NeuralCodes.SAT.network_faces_bound

#check NeuralCodes.SAT.vertexKey_injective

#check NeuralCodes.SAT.label_surj

#check NeuralCodes.SAT.mem_networkFaces

#check NeuralCodes.SAT.networkFaces_bound

#check NeuralCodes.SAT.numbered_map

#check NeuralCodes.SAT.numbered_dim

#check NeuralCodes.SAT.numbered_collapsible

#check NeuralCodes.SAT.numbered_great

#check NeuralCodes.SAT.numbered_sparse

#check NeuralCodes.SAT.numbered_word_five

#check NeuralCodes.SAT.numberedFaces_eq

#check NeuralCodes.SAT.numberedFaces_bound

#check NeuralCodes.SAT.formulaCode_eq

#check NeuralCodes.SAT.formulaCode_card

#check NeuralCodes.SAT.formulaCode_bound

#check NeuralCodes.SAT.network_iff

#check NeuralCodes.SAT.numbered_iff

#check NeuralCodes.SAT.formulaCode_iff

#check NeuralCodes.SAT.formulaCode_sparse

#check NeuralCodes.SAT.formulaCode_five

#check NeuralCodes.SAT.complex_numberedFaces

#check NeuralCodes.SAT.formulaTape_encodes

#check NeuralCodes.SAT.formulaTape_length

#check NeuralCodes.SAT.formulaTape_bound

#check NeuralCodes.SAT.formulaTape_correct

#check NeuralCodes.SAT.formulaTape_iff

#check NeuralCodes.SAT.satisfiable_iff_certificate

#check NeuralCodes.SAT.formulaTape_cone

#check NeuralCodes.SAT.unblocks_blocks

#check NeuralCodes.SAT.blocks_unblocks

#check NeuralCodes.SAT.blocks_length

#check NeuralCodes.SAT.read_entries

#check NeuralCodes.SAT.entries_read

#check NeuralCodes.SAT.entries_length

#check NeuralCodes.SAT.entries_sum_lower

#check NeuralCodes.SAT.entries_sum_upper

#check NeuralCodes.SAT.decode_encode

#check NeuralCodes.SAT.decode_iff

#check NeuralCodes.SAT.encode_lower

#check NeuralCodes.SAT.encode_upper

#check NeuralCodes.SAT.threeSAT_encode

#check NeuralCodes.SAT.total_iff

#check NeuralCodes.SAT.toCollapse_correct

#check NeuralCodes.SAT.toCollapse_iff

#check NeuralCodes.SAT.toGreat_correct

#check NeuralCodes.SAT.toCollapse_dim

#check NeuralCodes.SAT.toGreat_sparse

#check NeuralCodes.SAT.toCollapse_bound

#check NeuralCodes.SAT.toGreat_bound

/--
info: 'NeuralCodes.extend_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.extend_collapse

/--
info: 'NeuralCodes.SAT.schedule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.schedule

/--
info: 'NeuralCodes.SAT.assemble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.assemble

/--
info: 'NeuralCodes.SAT.attach_leaves' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.attach_leaves

/--
info: 'NeuralCodes.SAT.first_loss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.first_loss

/--
info: 'NeuralCodes.SAT.ball_collapses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.ball_collapses

/--
info: 'NeuralCodes.SAT.side_collapses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.side_collapses

/--
info: 'NeuralCodes.SAT.signal_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.signal_maximal

/--
info: 'NeuralCodes.SAT.switch_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.switch_triangle

/--
info: 'NeuralCodes.SAT.switch_signal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.switch_signal

/--
info: 'NeuralCodes.SAT.bBall_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.bBall_collapse

/--
info: 'NeuralCodes.SAT.bSide_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.bSide_collapse

/--
info: 'NeuralCodes.SAT.bBall_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.bBall_inter

/--
info: 'NeuralCodes.SAT.bBall_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.bBall_edges

/--
info: 'NeuralCodes.SAT.bSide_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.bSide_edges

/--
info: 'NeuralCodes.SAT.DiskData.lost_port' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.DiskData.lost_port

/--
info: 'NeuralCodes.SAT.DiskData.lost_port_of_collapses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.DiskData.lost_port_of_collapses

/--
info: 'NeuralCodes.SAT.DiskData.first_loss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.DiskData.first_loss

/--
info: 'NeuralCodes.SAT.DiskData.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.DiskData.collapse

/--
info: 'NeuralCodes.SAT.DiskData.fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.DiskData.fixed

/--
info: 'NeuralCodes.SAT.exists_gate_walk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.exists_gate_walk

/--
info: 'NeuralCodes.SAT.edge_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.edge_injective

/--
info: 'NeuralCodes.SAT.route_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.route_exists

/--
info: 'NeuralCodes.SAT.makeRoute_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.makeRoute_bound

/--
info: 'NeuralCodes.SAT.gDisk_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.gDisk_edges

/--
info: 'NeuralCodes.SAT.gDisk_lost_port' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.gDisk_lost_port

/--
info: 'NeuralCodes.SAT.gDisk_first_loss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.gDisk_first_loss

/--
info: 'NeuralCodes.SAT.gDisk_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.gDisk_collapse

/--
info: 'NeuralCodes.SAT.gDisk_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.gDisk_fixed

/--
info: 'NeuralCodes.SAT.time_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.time_cut

/--
info: 'NeuralCodes.SAT.kept_or_later' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.kept_or_later

/--
info: 'NeuralCodes.SAT.residue_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.residue_collapse

/--
info: 'NeuralCodes.SAT.network_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_closed

/--
info: 'NeuralCodes.SAT.network_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_max

/--
info: 'NeuralCodes.SAT.network_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_ne_bot

/--
info: 'NeuralCodes.SAT.network_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_dim

/--
info: 'NeuralCodes.SAT.network_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_sound

/--
info: 'NeuralCodes.SAT.network_to_residue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_to_residue

/--
info: 'NeuralCodes.SAT.network_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_complete

/--
info: 'NeuralCodes.SAT.total_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.total_length

/--
info: 'NeuralCodes.SAT.vertices_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.vertices_bound

/--
info: 'NeuralCodes.SAT.mem_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.mem_vertices

/--
info: 'NeuralCodes.SAT.network_faces_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_faces_bound

/--
info: 'NeuralCodes.SAT.vertexKey_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.vertexKey_injective

/--
info: 'NeuralCodes.SAT.label_surj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.label_surj

/--
info: 'NeuralCodes.SAT.mem_networkFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.mem_networkFaces

/--
info: 'NeuralCodes.SAT.networkFaces_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.networkFaces_bound

/--
info: 'NeuralCodes.SAT.numbered_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_map

/--
info: 'NeuralCodes.SAT.numbered_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_dim

/--
info: 'NeuralCodes.SAT.numbered_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_collapsible

/--
info: 'NeuralCodes.SAT.numbered_great' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_great

/--
info: 'NeuralCodes.SAT.numbered_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_sparse

/--
info: 'NeuralCodes.SAT.numbered_word_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_word_five

/--
info: 'NeuralCodes.SAT.numberedFaces_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numberedFaces_eq

/--
info: 'NeuralCodes.SAT.numberedFaces_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numberedFaces_bound

/--
info: 'NeuralCodes.SAT.formulaCode_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_eq

/--
info: 'NeuralCodes.SAT.formulaCode_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_card

/--
info: 'NeuralCodes.SAT.formulaCode_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_bound

/--
info: 'NeuralCodes.SAT.network_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.network_iff

/--
info: 'NeuralCodes.SAT.numbered_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.numbered_iff

/--
info: 'NeuralCodes.SAT.formulaCode_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_iff

/--
info: 'NeuralCodes.SAT.formulaCode_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_sparse

/--
info: 'NeuralCodes.SAT.formulaCode_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaCode_five

/--
info: 'NeuralCodes.SAT.complex_numberedFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.complex_numberedFaces

/--
info: 'NeuralCodes.SAT.formulaTape_encodes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_encodes

/--
info: 'NeuralCodes.SAT.formulaTape_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_length

/--
info: 'NeuralCodes.SAT.formulaTape_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_bound

/--
info: 'NeuralCodes.SAT.formulaTape_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_correct

/--
info: 'NeuralCodes.SAT.formulaTape_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_iff

/--
info: 'NeuralCodes.SAT.satisfiable_iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.satisfiable_iff_certificate

/--
info: 'NeuralCodes.SAT.formulaTape_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.formulaTape_cone

/--
info: 'NeuralCodes.SAT.unblocks_blocks' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.unblocks_blocks

/--
info: 'NeuralCodes.SAT.blocks_unblocks' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.blocks_unblocks

/--
info: 'NeuralCodes.SAT.blocks_length' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.blocks_length

/--
info: 'NeuralCodes.SAT.read_entries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.read_entries

/--
info: 'NeuralCodes.SAT.entries_read' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.entries_read

/--
info: 'NeuralCodes.SAT.entries_length' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.entries_length

/--
info: 'NeuralCodes.SAT.entries_sum_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.entries_sum_lower

/--
info: 'NeuralCodes.SAT.entries_sum_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.entries_sum_upper

/--
info: 'NeuralCodes.SAT.decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.decode_encode

/--
info: 'NeuralCodes.SAT.decode_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.decode_iff

/--
info: 'NeuralCodes.SAT.encode_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.encode_lower

/--
info: 'NeuralCodes.SAT.encode_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.encode_upper

/--
info: 'NeuralCodes.SAT.threeSAT_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.threeSAT_encode

/--
info: 'NeuralCodes.SAT.total_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.total_iff

/--
info: 'NeuralCodes.SAT.toCollapse_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toCollapse_correct

/--
info: 'NeuralCodes.SAT.toCollapse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toCollapse_iff

/--
info: 'NeuralCodes.SAT.toGreat_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toGreat_correct

/--
info: 'NeuralCodes.SAT.toCollapse_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toCollapse_dim

/--
info: 'NeuralCodes.SAT.toGreat_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toGreat_sparse

/--
info: 'NeuralCodes.SAT.toCollapse_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toCollapse_bound

/--
info: 'NeuralCodes.SAT.toGreat_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.toGreat_bound

/-! Formulas with no clauses, repeated literals, and opposing unit clauses. -/

namespace FormulaTests

open NeuralCodes NeuralCodes.SAT

private def emptyFormula : Formula 0 0 := Fin.elim0

private def thirdLiteral : Formula 1 1 := fun _ k => (0, k == 2)

private def conflicting : Formula 1 2 := fun j _ => (0, j == 0)

example : collapsibleTapes (formulaTape emptyFormula) :=
  (formulaTape_iff _).mpr ⟨fun _ => true, fun j => Fin.elim0 j⟩

example : (formulaCode thirdLiteral).LocallyGreat :=
  (formulaCode_iff _).mpr ⟨fun _ => true, fun _ => ⟨2, rfl⟩⟩

private theorem incompatible : ¬Satisfiable conflicting := by
  rintro ⟨x, hx⟩
  obtain ⟨_, h₀⟩ := hx 0
  obtain ⟨_, h₁⟩ := hx 1
  exact Bool.noConfusion ((show x 0 = true from h₀).symm.trans h₁)

example : ¬PaperCollapsible (numbered conflicting) :=
  fun h => incompatible ((numbered_iff _).mp h)

example : ¬(formulaCode conflicting).LocallyGreat :=
  fun h => incompatible ((formulaCode_iff _).mp h)

end FormulaTests

/-! Binary input examples. -/

namespace BinaryTests

open NeuralCodes NeuralCodes.SAT

example : decode [] = none := by decide +kernel
example : decode [true] = none := by decide +kernel
example : decode [true, false, false] = none := by decide +kernel
example : decode [false, false, false, false] = none := by decide +kernel

example : collapsibleTapes (toCollapse [false]) := by
  apply (toCollapse_iff _).mpr
  exact ⟨⟨0, 0, Fin.elim0⟩, rfl, fun _ => true, fun j => Fin.elim0 j⟩

example : ¬collapsibleTapes (toCollapse [true]) := by
  rw [toCollapse_iff]
  rintro ⟨p, hp, -⟩
  have h := decode_iff.mpr hp
  rw [show decode [true] = none by decide +kernel] at h
  contradiction

example : ¬collapsibleTapes (toCollapse (encode contradictionInstance)) := by
  rw [toCollapse_iff, threeSAT_encode]
  exact contradiction_unsat

end BinaryTests

/-! Cook–Levin, the certificate verifier for 3-SAT and the table reductions. -/

#check NeuralCodes.Stack.Prints

#check NeuralCodes.Stack.drive

#check NeuralCodes.Cook.NMachine

#check NeuralCodes.Cook.NMachine.Accepts

#check NeuralCodes.Cook.System

#check NeuralCodes.Cook.Tiles

#check NeuralCodes.Cook.Checker

#check NeuralCodes.Cook.Checked

#check NeuralCodes.Cook.InStackNP

#check NeuralCodes.Cook.VerifierNP

#check NeuralCodes.Cook.joint

#check NeuralCodes.Cook.Ctx

#check NeuralCodes.Cook.Index

#check NeuralCodes.Cook.Test

#check NeuralCodes.Cook.Write

#check NeuralCodes.Cook.gridInstance

#check NeuralCodes.Cook.gridBits

#check NeuralCodes.Cook.Reduces

#check NeuralCodes.Cook.Hard

#check NeuralCodes.Cook.TableHard

#check NeuralCodes.Cook.Cert.Accept

#check NeuralCodes.Cook.quadTable

#check NeuralCodes.Cook.QuadTest

#check NeuralCodes.Cook.columnsQuery

#check NeuralCodes.Stack.Prints.mono

#check NeuralCodes.Stack.Prints.congr

#check NeuralCodes.Stack.Prints.const

#check NeuralCodes.Stack.Prints.append

#check NeuralCodes.Stack.Prints.branch

#check NeuralCodes.Stack.Prints.forSuffix

#check NeuralCodes.Stack.Program.Run.length_le

#check NeuralCodes.Stack.Prints.homogeneous

#check NeuralCodes.Stack.Prints.machine

#check NeuralCodes.Stack.tests_drive_invariant

#check NeuralCodes.Stack.tests_drive

#check NeuralCodes.preMap

#check NeuralCodes.postMap

#check NeuralCodes.Cook.Write.bits

#check NeuralCodes.poly_comp

#check NeuralCodes.Cook.At.eq

#check NeuralCodes.Cook.At.lt

#check NeuralCodes.Cook.At.next

#check NeuralCodes.Cook.At.bit

#check NeuralCodes.Cook.Test.conj

#check NeuralCodes.Cook.Write.branch

#check NeuralCodes.Cook.Write.flatMap

#check NeuralCodes.Cook.Known.choose

#check NeuralCodes.Cook.Write.positions

#check NeuralCodes.Cook.Write.machine

#check NeuralCodes.Cook.Index.lt

#check NeuralCodes.Cook.Index.next

#check NeuralCodes.Cook.Index.last

#check NeuralCodes.Cook.Index.bit

#check NeuralCodes.Cook.Write.range

#check NeuralCodes.Cook.Count.full

#check NeuralCodes.Cook.Count.square

#check NeuralCodes.Cook.Index.address_count

#check NeuralCodes.Cook.Index.emit_site

#check NeuralCodes.Cook.Index.emit_pair

#check NeuralCodes.Cook.emits_grid

#check NeuralCodes.Cook.grid_polyTime

#check NeuralCodes.Cook.cellVar_val

#check NeuralCodes.Cook.gridBits_eq

#check NeuralCodes.Cook.tiles_of_accepts

#check NeuralCodes.Cook.accepts_of_tiles

#check NeuralCodes.Cook.tableau_iff

#check NeuralCodes.Cook.NMachine.absorb_iff

#check NeuralCodes.Cook.polynomial_clock

#check NeuralCodes.Cook.np_tiles

#check NeuralCodes.Cook.tile_of_site

#check NeuralCodes.Cook.site_of_tile

#check NeuralCodes.Cook.holds_pair

#check NeuralCodes.Cook.tiles_iff_cnf

#check NeuralCodes.Cook.grid_iff

#check NeuralCodes.Cook.Guess.sound

#check NeuralCodes.Cook.Guess.complete

#check NeuralCodes.Cook.checked_inStackNP

#check NeuralCodes.Cook.Simulate.le_bound

#check NeuralCodes.Cook.Simulate.valid_label

#check NeuralCodes.Cook.Simulate.valid_sub

#check NeuralCodes.Cook.tm_checked

#check NeuralCodes.Cook.VerifierNP.inStackNP

#check NeuralCodes.Cook.tiles_reduction

#check NeuralCodes.Cook.InStackNP.to_threeSAT

#check NeuralCodes.Cook.threeSAT_hard

#check NeuralCodes.Cook.Reduces.trans

#check NeuralCodes.Cook.Reduces.table

#check NeuralCodes.Cook.Hard.table

#check NeuralCodes.Cook.Cert.body_cons_iff

#check NeuralCodes.Cook.Cert.body_sound

#check NeuralCodes.Cook.Cert.body_complete

#check NeuralCodes.Cook.Cert.test_bounds

#check NeuralCodes.Cook.Cert.test_hit

#check NeuralCodes.Cook.Cert.test_shape

#check NeuralCodes.Cook.Cert.test_start

#check NeuralCodes.Cook.Cert.test_mark

#check NeuralCodes.Cook.Cert.accept_machine

#check NeuralCodes.Cook.Cert.accept_iff

#check NeuralCodes.Cook.Cert.sound

#check NeuralCodes.Cook.threeSAT_iff

#check NeuralCodes.Cook.threeSAT_inNP

#check NeuralCodes.Cook.threeSAT_complete

#check NeuralCodes.Cook.tableHard_iff

#check NeuralCodes.Cook.lemma_5_17_iff

#check NeuralCodes.Cook.theorem_5_18_hard_iff

#check NeuralCodes.Cook.hardness_pair_iff

#check NeuralCodes.Cook.quadRow_eq

#check NeuralCodes.Cook.quadTable_encodes

#check NeuralCodes.Cook.Index.write_quadRow

#check NeuralCodes.Cook.QuadTest.write

#check NeuralCodes.Cook.quadTable_polyTime

#check NeuralCodes.Cook.QuadTest.reduces

#check NeuralCodes.Cook.label_bound

#check NeuralCodes.Cook.hardness_of_columns

#check NeuralCodes.Cook.output_length

#check NeuralCodes.Cook.tableBound_le

#check NeuralCodes.Cook.VerifierNP.small_tables

/--
info: 'NeuralCodes.Stack.Prints.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.mono

/--
info: 'NeuralCodes.Stack.Prints.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.congr

/--
info: 'NeuralCodes.Stack.Prints.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.const

/--
info: 'NeuralCodes.Stack.Prints.append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.append

/--
info: 'NeuralCodes.Stack.Prints.branch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.branch

/--
info: 'NeuralCodes.Stack.Prints.forSuffix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.forSuffix

/--
info: 'NeuralCodes.Stack.Program.Run.length_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Program.Run.length_le

/--
info: 'NeuralCodes.Stack.Prints.homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.homogeneous

/--
info: 'NeuralCodes.Stack.Prints.machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Prints.machine

/--
info: 'NeuralCodes.Stack.tests_drive_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.tests_drive_invariant

/--
info: 'NeuralCodes.Stack.tests_drive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.tests_drive

/--
info: 'NeuralCodes.preMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.preMap

/--
info: 'NeuralCodes.postMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.postMap

/--
info: 'NeuralCodes.Cook.Write.bits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.bits

/--
info: 'NeuralCodes.poly_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.poly_comp

/--
info: 'NeuralCodes.Cook.At.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.eq

/--
info: 'NeuralCodes.Cook.At.lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.lt

/--
info: 'NeuralCodes.Cook.At.next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.next

/--
info: 'NeuralCodes.Cook.At.bit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.bit

/--
info: 'NeuralCodes.Cook.Test.conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Test.conj

/--
info: 'NeuralCodes.Cook.Write.branch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.branch

/--
info: 'NeuralCodes.Cook.Write.flatMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.flatMap

/--
info: 'NeuralCodes.Cook.Known.choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Known.choose

/--
info: 'NeuralCodes.Cook.Write.positions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.positions

/--
info: 'NeuralCodes.Cook.Write.machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.machine

/--
info: 'NeuralCodes.Cook.Index.lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.lt

/--
info: 'NeuralCodes.Cook.Index.next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.next

/--
info: 'NeuralCodes.Cook.Index.last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.last

/--
info: 'NeuralCodes.Cook.Index.bit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.bit

/--
info: 'NeuralCodes.Cook.Write.range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Write.range

/--
info: 'NeuralCodes.Cook.Count.full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Count.full

/--
info: 'NeuralCodes.Cook.Count.square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Count.square

/--
info: 'NeuralCodes.Cook.Index.address_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.address_count

/--
info: 'NeuralCodes.Cook.Index.emit_site' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.emit_site

/--
info: 'NeuralCodes.Cook.Index.emit_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.emit_pair

/--
info: 'NeuralCodes.Cook.emits_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.emits_grid

/--
info: 'NeuralCodes.Cook.grid_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.grid_polyTime

/--
info: 'NeuralCodes.Cook.cellVar_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.cellVar_val

/--
info: 'NeuralCodes.Cook.gridBits_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.gridBits_eq

/--
info: 'NeuralCodes.Cook.tiles_of_accepts' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tiles_of_accepts

/--
info: 'NeuralCodes.Cook.accepts_of_tiles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.accepts_of_tiles

/--
info: 'NeuralCodes.Cook.tableau_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableau_iff

/--
info: 'NeuralCodes.Cook.NMachine.absorb_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.NMachine.absorb_iff

/--
info: 'NeuralCodes.Cook.polynomial_clock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.polynomial_clock

/--
info: 'NeuralCodes.Cook.np_tiles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.np_tiles

/--
info: 'NeuralCodes.Cook.tile_of_site' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tile_of_site

/--
info: 'NeuralCodes.Cook.site_of_tile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.site_of_tile

/--
info: 'NeuralCodes.Cook.holds_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.holds_pair

/--
info: 'NeuralCodes.Cook.tiles_iff_cnf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tiles_iff_cnf

/--
info: 'NeuralCodes.Cook.grid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.grid_iff

/--
info: 'NeuralCodes.Cook.Guess.sound' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Guess.sound

/--
info: 'NeuralCodes.Cook.Guess.complete' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Guess.complete

/--
info: 'NeuralCodes.Cook.checked_inStackNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.checked_inStackNP

/--
info: 'NeuralCodes.Cook.Simulate.le_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Simulate.le_bound

/--
info: 'NeuralCodes.Cook.Simulate.valid_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Simulate.valid_label

/--
info: 'NeuralCodes.Cook.Simulate.valid_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Simulate.valid_sub

/--
info: 'NeuralCodes.Cook.tm_checked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tm_checked

/--
info: 'NeuralCodes.Cook.VerifierNP.inStackNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.VerifierNP.inStackNP

/--
info: 'NeuralCodes.Cook.tiles_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tiles_reduction

/--
info: 'NeuralCodes.Cook.InStackNP.to_threeSAT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.InStackNP.to_threeSAT

/--
info: 'NeuralCodes.Cook.threeSAT_hard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.threeSAT_hard

/--
info: 'NeuralCodes.Cook.Reduces.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Reduces.trans

/--
info: 'NeuralCodes.Cook.Reduces.table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Reduces.table

/--
info: 'NeuralCodes.Cook.Hard.table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Hard.table

/--
info: 'NeuralCodes.Cook.Cert.body_cons_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.body_cons_iff

/--
info: 'NeuralCodes.Cook.Cert.body_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.body_sound

/--
info: 'NeuralCodes.Cook.Cert.body_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.body_complete

/--
info: 'NeuralCodes.Cook.Cert.test_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.test_bounds

/--
info: 'NeuralCodes.Cook.Cert.test_hit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.test_hit

/--
info: 'NeuralCodes.Cook.Cert.test_shape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.test_shape

/--
info: 'NeuralCodes.Cook.Cert.test_start' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.test_start

/--
info: 'NeuralCodes.Cook.Cert.test_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.test_mark

/--
info: 'NeuralCodes.Cook.Cert.accept_machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.accept_machine

/--
info: 'NeuralCodes.Cook.Cert.accept_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.accept_iff

/--
info: 'NeuralCodes.Cook.Cert.sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Cert.sound

/--
info: 'NeuralCodes.Cook.threeSAT_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.threeSAT_iff

/--
info: 'NeuralCodes.Cook.threeSAT_inNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.threeSAT_inNP

/--
info: 'NeuralCodes.Cook.threeSAT_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.threeSAT_complete

/--
info: 'NeuralCodes.Cook.tableHard_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableHard_iff

/--
info: 'NeuralCodes.Cook.lemma_5_17_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.lemma_5_17_iff

/--
info: 'NeuralCodes.Cook.theorem_5_18_hard_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.theorem_5_18_hard_iff

/--
info: 'NeuralCodes.Cook.hardness_pair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.hardness_pair_iff

/--
info: 'NeuralCodes.Cook.quadRow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.quadRow_eq

/--
info: 'NeuralCodes.Cook.quadTable_encodes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.quadTable_encodes

/--
info: 'NeuralCodes.Cook.Index.write_quadRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Index.write_quadRow

/--
info: 'NeuralCodes.Cook.QuadTest.write' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.QuadTest.write

/--
info: 'NeuralCodes.Cook.quadTable_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.quadTable_polyTime

/--
info: 'NeuralCodes.Cook.QuadTest.reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.QuadTest.reduces

/--
info: 'NeuralCodes.Cook.label_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.label_bound

/--
info: 'NeuralCodes.Cook.hardness_of_columns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.hardness_of_columns

/--
info: 'NeuralCodes.Cook.output_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.output_length

/--
info: 'NeuralCodes.Cook.tableBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableBound_le

/--
info: 'NeuralCodes.Cook.VerifierNP.small_tables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.VerifierNP.small_tables

/-! Boundary cases for the tableau reduction and the assignment checker. -/

namespace CookTests

open NeuralCodes NeuralCodes.Cook

private def anyTile (T : Type) : System T :=
  ⟨fun _ _ _ _ _ _ => True, fun _ _ => True, fun _ _ => True⟩

example : SAT.threeSAT (SAT.encode (gridInstance (anyTile Unit) [] 1)) := by
  apply (grid_iff (anyTile Unit) [] 0).mpr
  exact ⟨fun _ _ => (), fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

example : ¬ SAT.threeSAT (SAT.encode (gridInstance (anyTile (Fin 0)) [] 1)) := by
  intro h
  obtain ⟨t, -⟩ := (grid_iff (anyTile (Fin 0)) [] 0).mp h
  exact Fin.elim0 (t 0 0)

/- Four assignment bits look like four empty blocks, but there is no delimiter ahead. -/
example : ¬ Cert.Start [some false, some false, some false, some false] := by
  unfold Cert.Start
  decide +kernel

example : Cert.Accept (joint [false] [false, false, false, false]) := by
  apply (Cert.accept_iff _ _).mpr
  exact ⟨0, [], rfl, rfl, by simp⟩

example (z : List Bool) : ¬ Cert.Accept (joint (SAT.encode SAT.contradictionInstance) z) :=
  fun h => SAT.contradiction_unsat ((SAT.threeSAT_encode _).mp (Cert.sound h))

example : quadRow 4 2 2 0 0 = [some true, some false, some true, some false, none] := by
  decide +kernel

end CookTests

/-! The reductions of Lemma 5.17 and Theorem 5.18 and verification at fixed sparsity. -/

#check NeuralCodes.SAT.Routing

#check NeuralCodes.SAT.Routed.network

#check NeuralCodes.SAT.uniformWalk

#check NeuralCodes.SAT.uniformRoute

#check NeuralCodes.Cook.padFormula

#check NeuralCodes.Cook.positionalSAT

#check NeuralCodes.Cook.column

#check NeuralCodes.Cook.complexAt

#check NeuralCodes.Cook.tableComplex

#check NeuralCodes.Cook.query

#check NeuralCodes.Cook.faceOutput

#check NeuralCodes.collapseThree

#check NeuralCodes.greatnessFive

#check NeuralCodes.OrderCert.sparseShape

#check NeuralCodes.LinkCert.select

#check NeuralCodes.LinkCert.key

#check NeuralCodes.LinkCert.group

#check NeuralCodes.LinkCert.Face

#check NeuralCodes.LinkCert.Fits

#check NeuralCodes.LinkCert.Good

#check NeuralCodes.LinkCert.Accept

#check NeuralCodes.sparseGreat

#check NeuralCodes.SAT.Routed.gDisk_data

#check NeuralCodes.SAT.Routed.gDisk_first_loss

#check NeuralCodes.SAT.Routed.gDisk_collapse

#check NeuralCodes.SAT.Routed.gDisk_fixed

#check NeuralCodes.SAT.Routed.network_dim

#check NeuralCodes.SAT.Routed.network_ne_bot

#check NeuralCodes.SAT.Routed.network_complete

#check NeuralCodes.SAT.Routed.network_sound

#check NeuralCodes.Cook.generated_faceSet

#check NeuralCodes.OrderCert.subBits_vec

#check NeuralCodes.OrderCert.bitOK_row

#check NeuralCodes.OrderCert.bitBefore_row

#check NeuralCodes.OrderCert.input_length

#check NeuralCodes.OrderCert.inputRow_iff_nonempty

#check NeuralCodes.OrderCert.test_table

#check NeuralCodes.OrderCert.sparseShape_iff

#check NeuralCodes.Cook.pad_iff

#check NeuralCodes.SAT.slotIndex_block

#check NeuralCodes.SAT.slotIndex_end

#check NeuralCodes.SAT.slotIndex_after

#check NeuralCodes.SAT.uniformWalk_slot

#check NeuralCodes.SAT.blockVertex_zero

#check NeuralCodes.SAT.endVertex_zero

#check NeuralCodes.SAT.uniformWalk_edge

#check NeuralCodes.SAT.slot_edges

#check NeuralCodes.SAT.slot_unique

#check NeuralCodes.SAT.uniformWalk_edges

#check NeuralCodes.SAT.uniformWalk_unique

#check NeuralCodes.SAT.uniformRoute_len

#check NeuralCodes.SAT.uniformRoute_slot

#check NeuralCodes.SAT.uniformRoute_block

#check NeuralCodes.SAT.uniformRoute_end

#check NeuralCodes.Cook.collapsible_map_of_support

#check NeuralCodes.Cook.map_ne_bot_of_ne_bot

#check NeuralCodes.Cook.map_dim_four

#check NeuralCodes.Cook.loc_eq

#check NeuralCodes.Cook.column_inj

#check NeuralCodes.Cook.column_lt

#check NeuralCodes.Cook.bounded_of_mem

#check NeuralCodes.Cook.colFin_val

#check NeuralCodes.Cook.tableComplex_ne_bot

#check NeuralCodes.Cook.tableComplex_dim

#check NeuralCodes.Cook.tableComplex_iff

#check NeuralCodes.Cook.query_iff

#check NeuralCodes.Cook.Coord.first

#check NeuralCodes.Cook.Coord.last

#check NeuralCodes.Cook.Coord.next

#check NeuralCodes.Cook.Coord.eq

#check NeuralCodes.Cook.pushExt

#check NeuralCodes.Cook.pushAt

#check NeuralCodes.Cook.At.push

#check NeuralCodes.Cook.Test.position

#check NeuralCodes.Cook.Test.existsPos

#check NeuralCodes.Cook.Test.existsFinite

#check NeuralCodes.Cook.Coord.digit

#check NeuralCodes.Cook.Digit.zero

#check NeuralCodes.Cook.Seen.cond

#check NeuralCodes.Cook.Seen.congr

#check NeuralCodes.Cook.Seen.loc

#check NeuralCodes.Cook.At.occurs

#check NeuralCodes.Cook.At.seen_center

#check NeuralCodes.Cook.At.seen_rim_block

#check NeuralCodes.Cook.At.seen_rim_end

#check NeuralCodes.Cook.At.seen_after_block

#check NeuralCodes.Cook.At.seen_after_end

#check NeuralCodes.Cook.At.seen_emb

#check NeuralCodes.Cook.At.seen_end

#check NeuralCodes.Cook.At.seen_block

#check NeuralCodes.Cook.Four.subset

#check NeuralCodes.Cook.Four.triangle

#check NeuralCodes.Cook.Four.push

#check NeuralCodes.Cook.Four.variable_test

#check NeuralCodes.Cook.covered_disk

#check NeuralCodes.Cook.Four.block_test

#check NeuralCodes.Cook.Four.end_test

#check NeuralCodes.Cook.Four.gate_test

#check NeuralCodes.Cook.Four.network_test

#check NeuralCodes.Cook.query_test

#check NeuralCodes.Cook.faceOutput_polyTime

#check NeuralCodes.Cook.faceOutput_encodes

#check NeuralCodes.Cook.positionalSAT_encode

#check NeuralCodes.Cook.positionalSAT_hard

#check NeuralCodes.Cook.faceOutput_correct

#check NeuralCodes.Cook.codeOutput_correct

#check NeuralCodes.Cook.positionalSAT_reduces

#check NeuralCodes.Cook.positionalSAT_cone

#check NeuralCodes.Cook.collapseThree_hard

#check NeuralCodes.Cook.greatnessFive_hard

#check NeuralCodes.Cook.threeSAT_to_collapse

#check NeuralCodes.lemma_5_17

#check NeuralCodes.theorem_5_18

#check NeuralCodes.Stack.Tests.reindex_of_le

#check NeuralCodes.Stack.Tests.reindex

#check NeuralCodes.LinkCert.true_mem_vec

#check NeuralCodes.LinkCert.present_iff

#check NeuralCodes.LinkCert.apart_vec

#check NeuralCodes.LinkCert.face_iff

#check NeuralCodes.LinkCert.fits_iff

#check NeuralCodes.LinkCert.good_iff

#check NeuralCodes.LinkCert.sound

#check NeuralCodes.LinkCert.link_sum

#check NeuralCodes.LinkCert.length_bound

#check NeuralCodes.LinkCert.pack_links

#check NeuralCodes.LinkCert.complete

#check NeuralCodes.LinkCert.iff_certificate

#check NeuralCodes.LinkCert.test_sub

#check NeuralCodes.LinkCert.test_apart

#check NeuralCodes.LinkCert.test_eq

#check NeuralCodes.LinkCert.test_true

#check NeuralCodes.LinkCert.test_one

#check NeuralCodes.LinkCert.test_data

#check NeuralCodes.LinkCert.test_pair

#check NeuralCodes.LinkCert.test_length

#check NeuralCodes.LinkCert.test_all

#check NeuralCodes.LinkCert.test_Fits

#check NeuralCodes.LinkCert.test_present

#check NeuralCodes.LinkCert.test_Good

#check NeuralCodes.LinkCert.test_accept

#check NeuralCodes.LinkCert.accept_machine

#check NeuralCodes.LinkCert.test_sparse

#check NeuralCodes.LinkCert.test_sparseShape

#check NeuralCodes.LinkCert.sparse_machine

#check NeuralCodes.sparseGreat_verifier

#check NeuralCodes.sparseGreat_inNP

#check NeuralCodes.sparseGreat_hard

#check NeuralCodes.sparseGreat_complete

#check NeuralCodes.OrderCert.bounded_table_verifier

#check NeuralCodes.collapseThree_iff

#check NeuralCodes.collapseThree_inNP

#check NeuralCodes.collapseThree_complete

/--
info: 'NeuralCodes.SAT.Routed.gDisk_data' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.gDisk_data

/--
info: 'NeuralCodes.SAT.Routed.gDisk_first_loss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.gDisk_first_loss

/--
info: 'NeuralCodes.SAT.Routed.gDisk_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.gDisk_collapse

/--
info: 'NeuralCodes.SAT.Routed.gDisk_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.gDisk_fixed

/--
info: 'NeuralCodes.SAT.Routed.network_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.network_dim

/--
info: 'NeuralCodes.SAT.Routed.network_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.network_ne_bot

/--
info: 'NeuralCodes.SAT.Routed.network_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.network_complete

/--
info: 'NeuralCodes.SAT.Routed.network_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.Routed.network_sound

/--
info: 'NeuralCodes.Cook.generated_faceSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.generated_faceSet

/--
info: 'NeuralCodes.OrderCert.subBits_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.subBits_vec

/--
info: 'NeuralCodes.OrderCert.bitOK_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.bitOK_row

/--
info: 'NeuralCodes.OrderCert.bitBefore_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.bitBefore_row

/--
info: 'NeuralCodes.OrderCert.input_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.input_length

/--
info: 'NeuralCodes.OrderCert.inputRow_iff_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.inputRow_iff_nonempty

/--
info: 'NeuralCodes.OrderCert.test_table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.test_table

/--
info: 'NeuralCodes.OrderCert.sparseShape_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.sparseShape_iff

/--
info: 'NeuralCodes.Cook.pad_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.pad_iff

/--
info: 'NeuralCodes.SAT.slotIndex_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.slotIndex_block

/--
info: 'NeuralCodes.SAT.slotIndex_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.slotIndex_end

/--
info: 'NeuralCodes.SAT.slotIndex_after' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.slotIndex_after

/--
info: 'NeuralCodes.SAT.uniformWalk_slot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformWalk_slot

/--
info: 'NeuralCodes.SAT.blockVertex_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.blockVertex_zero

/--
info: 'NeuralCodes.SAT.endVertex_zero' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.endVertex_zero

/--
info: 'NeuralCodes.SAT.uniformWalk_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformWalk_edge

/--
info: 'NeuralCodes.SAT.slot_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.slot_edges

/--
info: 'NeuralCodes.SAT.slot_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.slot_unique

/--
info: 'NeuralCodes.SAT.uniformWalk_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformWalk_edges

/--
info: 'NeuralCodes.SAT.uniformWalk_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformWalk_unique

/--
info: 'NeuralCodes.SAT.uniformRoute_len' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformRoute_len

/--
info: 'NeuralCodes.SAT.uniformRoute_slot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformRoute_slot

/--
info: 'NeuralCodes.SAT.uniformRoute_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformRoute_block

/--
info: 'NeuralCodes.SAT.uniformRoute_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.SAT.uniformRoute_end

/--
info: 'NeuralCodes.Cook.collapsible_map_of_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.collapsible_map_of_support

/--
info: 'NeuralCodes.Cook.map_ne_bot_of_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.map_ne_bot_of_ne_bot

/--
info: 'NeuralCodes.Cook.map_dim_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.map_dim_four

/--
info: 'NeuralCodes.Cook.loc_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.loc_eq

/--
info: 'NeuralCodes.Cook.column_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.column_inj

/--
info: 'NeuralCodes.Cook.column_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.column_lt

/--
info: 'NeuralCodes.Cook.bounded_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.bounded_of_mem

/--
info: 'NeuralCodes.Cook.colFin_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.colFin_val

/--
info: 'NeuralCodes.Cook.tableComplex_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableComplex_ne_bot

/--
info: 'NeuralCodes.Cook.tableComplex_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableComplex_dim

/--
info: 'NeuralCodes.Cook.tableComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.tableComplex_iff

/--
info: 'NeuralCodes.Cook.query_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.query_iff

/--
info: 'NeuralCodes.Cook.Coord.first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Coord.first

/--
info: 'NeuralCodes.Cook.Coord.last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Coord.last

/--
info: 'NeuralCodes.Cook.Coord.next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Coord.next

/--
info: 'NeuralCodes.Cook.Coord.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Coord.eq

/--
info: 'NeuralCodes.Cook.pushExt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.pushExt

/--
info: 'NeuralCodes.Cook.pushAt' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.pushAt

/--
info: 'NeuralCodes.Cook.At.push' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.push

/--
info: 'NeuralCodes.Cook.Test.position' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Test.position

/--
info: 'NeuralCodes.Cook.Test.existsPos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Test.existsPos

/--
info: 'NeuralCodes.Cook.Test.existsFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Test.existsFinite

/--
info: 'NeuralCodes.Cook.Coord.digit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Coord.digit

/--
info: 'NeuralCodes.Cook.Digit.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Digit.zero

/--
info: 'NeuralCodes.Cook.Seen.cond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Seen.cond

/--
info: 'NeuralCodes.Cook.Seen.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Seen.congr

/--
info: 'NeuralCodes.Cook.Seen.loc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Seen.loc

/--
info: 'NeuralCodes.Cook.At.occurs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.occurs

/--
info: 'NeuralCodes.Cook.At.seen_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_center

/--
info: 'NeuralCodes.Cook.At.seen_rim_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_rim_block

/--
info: 'NeuralCodes.Cook.At.seen_rim_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_rim_end

/--
info: 'NeuralCodes.Cook.At.seen_after_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_after_block

/--
info: 'NeuralCodes.Cook.At.seen_after_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_after_end

/--
info: 'NeuralCodes.Cook.At.seen_emb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_emb

/--
info: 'NeuralCodes.Cook.At.seen_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_end

/--
info: 'NeuralCodes.Cook.At.seen_block' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.At.seen_block

/--
info: 'NeuralCodes.Cook.Four.subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.subset

/--
info: 'NeuralCodes.Cook.Four.triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.triangle

/--
info: 'NeuralCodes.Cook.Four.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.push

/--
info: 'NeuralCodes.Cook.Four.variable_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.variable_test

/--
info: 'NeuralCodes.Cook.covered_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.covered_disk

/--
info: 'NeuralCodes.Cook.Four.block_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.block_test

/--
info: 'NeuralCodes.Cook.Four.end_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.end_test

/--
info: 'NeuralCodes.Cook.Four.gate_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.gate_test

/--
info: 'NeuralCodes.Cook.Four.network_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.Four.network_test

/--
info: 'NeuralCodes.Cook.query_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.query_test

/--
info: 'NeuralCodes.Cook.faceOutput_polyTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.faceOutput_polyTime

/--
info: 'NeuralCodes.Cook.faceOutput_encodes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.faceOutput_encodes

/--
info: 'NeuralCodes.Cook.positionalSAT_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.positionalSAT_encode

/--
info: 'NeuralCodes.Cook.positionalSAT_hard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.positionalSAT_hard

/--
info: 'NeuralCodes.Cook.faceOutput_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.faceOutput_correct

/--
info: 'NeuralCodes.Cook.codeOutput_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.codeOutput_correct

/--
info: 'NeuralCodes.Cook.positionalSAT_reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.positionalSAT_reduces

/--
info: 'NeuralCodes.Cook.positionalSAT_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.positionalSAT_cone

/--
info: 'NeuralCodes.Cook.collapseThree_hard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.collapseThree_hard

/--
info: 'NeuralCodes.Cook.greatnessFive_hard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.greatnessFive_hard

/--
info: 'NeuralCodes.Cook.threeSAT_to_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cook.threeSAT_to_collapse

/--
info: 'NeuralCodes.lemma_5_17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_5_17

/--
info: 'NeuralCodes.theorem_5_18' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_5_18

/--
info: 'NeuralCodes.Stack.Tests.reindex_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.reindex_of_le

/--
info: 'NeuralCodes.Stack.Tests.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Stack.Tests.reindex

/--
info: 'NeuralCodes.LinkCert.true_mem_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.true_mem_vec

/--
info: 'NeuralCodes.LinkCert.present_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.present_iff

/--
info: 'NeuralCodes.LinkCert.apart_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.apart_vec

/--
info: 'NeuralCodes.LinkCert.face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.face_iff

/--
info: 'NeuralCodes.LinkCert.fits_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.fits_iff

/--
info: 'NeuralCodes.LinkCert.good_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.good_iff

/--
info: 'NeuralCodes.LinkCert.sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.sound

/--
info: 'NeuralCodes.LinkCert.link_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.link_sum

/--
info: 'NeuralCodes.LinkCert.length_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.length_bound

/--
info: 'NeuralCodes.LinkCert.pack_links' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.pack_links

/--
info: 'NeuralCodes.LinkCert.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.complete

/--
info: 'NeuralCodes.LinkCert.iff_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.iff_certificate

/--
info: 'NeuralCodes.LinkCert.test_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_sub

/--
info: 'NeuralCodes.LinkCert.test_apart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_apart

/--
info: 'NeuralCodes.LinkCert.test_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_eq

/--
info: 'NeuralCodes.LinkCert.test_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_true

/--
info: 'NeuralCodes.LinkCert.test_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_one

/--
info: 'NeuralCodes.LinkCert.test_data' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_data

/--
info: 'NeuralCodes.LinkCert.test_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_pair

/--
info: 'NeuralCodes.LinkCert.test_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_length

/--
info: 'NeuralCodes.LinkCert.test_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_all

/--
info: 'NeuralCodes.LinkCert.test_Fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_Fits

/--
info: 'NeuralCodes.LinkCert.test_present' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_present

/--
info: 'NeuralCodes.LinkCert.test_Good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_Good

/--
info: 'NeuralCodes.LinkCert.test_accept' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_accept

/--
info: 'NeuralCodes.LinkCert.accept_machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.accept_machine

/--
info: 'NeuralCodes.LinkCert.test_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_sparse

/--
info: 'NeuralCodes.LinkCert.test_sparseShape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.test_sparseShape

/--
info: 'NeuralCodes.LinkCert.sparse_machine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.LinkCert.sparse_machine

/--
info: 'NeuralCodes.sparseGreat_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseGreat_verifier

/--
info: 'NeuralCodes.sparseGreat_inNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseGreat_inNP

/--
info: 'NeuralCodes.sparseGreat_hard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseGreat_hard

/--
info: 'NeuralCodes.sparseGreat_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.sparseGreat_complete

/--
info: 'NeuralCodes.OrderCert.bounded_table_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.OrderCert.bounded_table_verifier

/--
info: 'NeuralCodes.collapseThree_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseThree_iff

/--
info: 'NeuralCodes.collapseThree_inNP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseThree_inNP

/--
info: 'NeuralCodes.collapseThree_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.collapseThree_complete

/-! Small instances of the positional construction and the sparse table tests. -/

namespace SparseTests

open NeuralCodes NeuralCodes.Cook NeuralCodes.OrderCert

example : ¬ PaperCollapsible (tableComplex (SAT.encode SAT.contradictionInstance)) := by
  rw [tableComplex_iff, pad_iff]
  exact SAT.contradiction_unsat

example : PaperCollapsible (tableComplex (SAT.encode ⟨0, 0, Fin.elim0⟩)) := by
  rw [tableComplex_iff, pad_iff]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩

example : LinkCert.select [true, false] [false, true, false, true] =
    [false, true, false, false] := by decide +kernel

example : LinkCert.group [true, false, false]
    [([true, true, false], [false, true, true]), ([false, true, true], [false, false, true])] =
    [([false, true, false], [false, true, true])] := by decide +kernel

example (c : ProofTape) : ¬ sparseShape 5 (pack [] c) :=
  fun h => h.1 (by simp [boundary, pack])

example (c : ProofTape) : sparseShape 0 (pack [none] c) := by
  apply (sparseShape_iff _ _ _).mpr
  exact ⟨0, {∅}, ⟨[∅], by decide, by simp, rfl⟩, by simp [Code.IsSparse]⟩

example (c : ProofTape) : ¬ sparseShape 1 (pack [some true, some true, none] c) := by
  intro h
  have hr := h.2.2 _ (List.suffix_refl _) rfl
  exact (by decide : ¬ (2 ≤ 1)) ((hr.resolve_left h.1).1)

end SparseTests

#check NeuralCodes.IsFacet.mem_mandatory
/--
info: 'NeuralCodes.IsFacet.mem_mandatory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.IsFacet.mem_mandatory

#check NeuralCodes.mem_minimumCode
/--
info: 'NeuralCodes.mem_minimumCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.mem_minimumCode

#check NeuralCodes.empty_mem_minimumCode
/--
info: 'NeuralCodes.empty_mem_minimumCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.empty_mem_minimumCode

#check NeuralCodes.minimumCode_bot
/--
info: 'NeuralCodes.minimumCode_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.minimumCode_bot

#check NeuralCodes.complex_minimumCode
/--
info: 'NeuralCodes.complex_minimumCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.complex_minimumCode

#check NeuralCodes.minimumCode_spec
/--
info: 'NeuralCodes.minimumCode_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.minimumCode_spec

#check NeuralCodes.locallyGood_minimumCode
/--
info: 'NeuralCodes.locallyGood_minimumCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGood_minimumCode

#check NeuralCodes.isLocalObstruction_of_missing_minimumCode
/--
info: 'NeuralCodes.isLocalObstruction_of_missing_minimumCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isLocalObstruction_of_missing_minimumCode

#check NeuralCodes.minimumCode_no_obstructions_iff
/--
info: 'NeuralCodes.minimumCode_no_obstructions_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.minimumCode_no_obstructions_iff

#check NeuralCodes.theorem_1_3
/--
info: 'NeuralCodes.theorem_1_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_1_3

#check NeuralCodes.lemma_1_4
/--
info: 'NeuralCodes.lemma_1_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_1_4

#check NeuralCodes.minimumCode_maximal_intersection
/--
info: 'NeuralCodes.minimumCode_maximal_intersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.minimumCode_maximal_intersection

/-! The word problem, group triviality and the presentation data for Section 4. -/

#check NeuralCodes.Counter.Store

#check NeuralCodes.Counter.input

#check NeuralCodes.Counter.Cmd

#check NeuralCodes.Counter.Exec

#check NeuralCodes.Counter.Instr

#check NeuralCodes.Counter.Stops

#check NeuralCodes.Counter.number

#check NeuralCodes.Counter.Rule

#check NeuralCodes.Counter.Model

#check NeuralCodes.Counter.Invariant

#check NeuralCodes.Counter.Marked

#check NeuralCodes.Counter.Gen

#check NeuralCodes.Counter.rels

#check NeuralCodes.Counter.standard

#check NeuralCodes.Counter.tick

#check NeuralCodes.Counter.Finishes

#check NeuralCodes.Counter.markerWord

#check NeuralCodes.Counter.TrivialWord

#check NeuralCodes.Counter.Halts

#check NeuralCodes.Rabin.body

#check NeuralCodes.Rabin.glue

#check NeuralCodes.Rabin.relations

#check NeuralCodes.Rabin.centralRel

#check NeuralCodes.Rabin.cover

#check NeuralCodes.Rabin.presented

#check NeuralCodes.Rabin.Trivial

#check NeuralCodes.Rabin.basisEquiv

#check NeuralCodes.Rabin.Factor

#check NeuralCodes.Rabin.productWord

#check NeuralCodes.Rabin.UnitIdentity

#check NeuralCodes.Rabin.ExactCochains

#check NeuralCodes.Rabin.SplitsCentral

#check NeuralCodes.Rabin.Family

#check NeuralCodes.Rabin.RealizedAt

#check NeuralCodes.Rabin.adjust

#check NeuralCodes.Rabin.cover_iff

#check NeuralCodes.Rabin.identity_rel

#check NeuralCodes.Rabin.central_iff

#check NeuralCodes.Rabin.perfect_of_range

#check NeuralCodes.Rabin.cover_perfect

#check NeuralCodes.Rabin.identity_rel_of_mem_center

#check NeuralCodes.Rabin.splits

#check NeuralCodes.Rabin.centralize_finite

#check NeuralCodes.Rabin.present_cover_split

#check NeuralCodes.Rabin.present_cover

#check NeuralCodes.Counter.Exec.unique

#check NeuralCodes.Counter.finite_control

#check NeuralCodes.Counter.exec_loop

#check NeuralCodes.Counter.exec_clear

#check NeuralCodes.Counter.exec_copy

#check NeuralCodes.Counter.universal

#check NeuralCodes.Counter.not_computable_of_universal

#check NeuralCodes.Counter.fixed_halting

#check NeuralCodes.Counter.compile

#check NeuralCodes.Counter.prime_zero

#check NeuralCodes.Counter.prime_pos

#check NeuralCodes.Counter.number_input

#check NeuralCodes.Counter.number_inc

#check NeuralCodes.Counter.number_dec

#check NeuralCodes.Counter.number_zero

#check NeuralCodes.Counter.finite_rules

#check NeuralCodes.Counter.tick_label

#check NeuralCodes.Counter.finishes_iff

#check NeuralCodes.Rabin.cover_trivial

#check NeuralCodes.Rabin.halting_presentations

#check NeuralCodes.Rabin.adian_rabin

#check NeuralCodes.Counter.re_primrec_reduction

#check NeuralCodes.Counter.re_reduces

#check NeuralCodes.Counter.re_of_reduces

#check NeuralCodes.Counter.re_iff_reduces

#check NeuralCodes.Rabin.identities

#check NeuralCodes.Rabin.old_identity

#check NeuralCodes.Rabin.find_identities

#check NeuralCodes.Rabin.productWord_mk

#check NeuralCodes.Rabin.spherical_word

#check NeuralCodes.Rabin.product_prim

#check NeuralCodes.Rabin.primrec_of_finite

#check NeuralCodes.Rabin.indexed_cover

#check NeuralCodes.Counter.Action.exists_model

#check NeuralCodes.Counter.marked_iff

#check NeuralCodes.Counter.match_orbits

#check NeuralCodes.Counter.move

#check NeuralCodes.Rabin.exact_cochains

#check NeuralCodes.Rabin.presentation_family

#check NeuralCodes.Rabin.section_four_families

#check NeuralCodes.Rabin.Family.undecidable

#check NeuralCodes.Rabin.realized_iff

#check NeuralCodes.Rabin.realized_iff_complete

#check NeuralCodes.Rabin.action

#check NeuralCodes.Rabin.amalgam

#check NeuralCodes.Rabin.basis

#check NeuralCodes.Rabin.collapse

#check NeuralCodes.Rabin.abelian_trivial

#check NeuralCodes.Rabin.perfect

#check NeuralCodes.Rabin.embeds

#check NeuralCodes.Rabin.trivial_iff

#check NeuralCodes.Rabin.map_body

#check NeuralCodes.Rabin.map_glue

#check NeuralCodes.Rabin.lift_image

#check NeuralCodes.Rabin.lift_joinRel_iff

#check NeuralCodes.Rabin.lift_relations_iff

#check NeuralCodes.Rabin.lift_relations

#check NeuralCodes.Rabin.present_join

#check NeuralCodes.Rabin.present_fixed

#check NeuralCodes.Rabin.present

#check NeuralCodes.Counter.machine_group

#check NeuralCodes.Counter.rels_finite

#check NeuralCodes.Counter.represent

#check NeuralCodes.Counter.Model.translate

#check NeuralCodes.Counter.Model.invariant

#check NeuralCodes.Counter.inverse_prim

#check NeuralCodes.Counter.markerWord_prim

#check NeuralCodes.Counter.markerWord_iff

#check NeuralCodes.Counter.words

#check NeuralCodes.Rabin.spherical

#check NeuralCodes.Counter.halting_words

#check NeuralCodes.Counter.novikov_boone

#check NeuralCodes.Rabin.reduce_prim

#check NeuralCodes.Rabin.word_prim

/--
info: 'NeuralCodes.Rabin.adjust' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.adjust

/--
info: 'NeuralCodes.Rabin.cover_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.cover_iff

/--
info: 'NeuralCodes.Rabin.identity_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.identity_rel

/--
info: 'NeuralCodes.Rabin.central_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.central_iff

/--
info: 'NeuralCodes.Rabin.perfect_of_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.perfect_of_range

/--
info: 'NeuralCodes.Rabin.cover_perfect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.cover_perfect

/--
info: 'NeuralCodes.Rabin.identity_rel_of_mem_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.identity_rel_of_mem_center

/--
info: 'NeuralCodes.Rabin.splits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.splits

/--
info: 'NeuralCodes.Rabin.centralize_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.centralize_finite

/--
info: 'NeuralCodes.Rabin.present_cover_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.present_cover_split

/--
info: 'NeuralCodes.Rabin.present_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.present_cover

/-- info: 'NeuralCodes.Counter.Exec.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.Exec.unique

/--
info: 'NeuralCodes.Counter.finite_control' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.finite_control

/--
info: 'NeuralCodes.Counter.exec_loop' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.exec_loop

/--
info: 'NeuralCodes.Counter.exec_clear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.exec_clear

/--
info: 'NeuralCodes.Counter.exec_copy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.exec_copy

/--
info: 'NeuralCodes.Counter.universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.universal

/--
info: 'NeuralCodes.Counter.not_computable_of_universal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.not_computable_of_universal

/--
info: 'NeuralCodes.Counter.fixed_halting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.fixed_halting

/--
info: 'NeuralCodes.Counter.compile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.compile

/--
info: 'NeuralCodes.Counter.prime_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.prime_zero

/--
info: 'NeuralCodes.Counter.prime_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.prime_pos

/--
info: 'NeuralCodes.Counter.number_input' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.number_input

/--
info: 'NeuralCodes.Counter.number_inc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.number_inc

/--
info: 'NeuralCodes.Counter.number_dec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.number_dec

/--
info: 'NeuralCodes.Counter.number_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.number_zero

/--
info: 'NeuralCodes.Counter.finite_rules' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.finite_rules

/--
info: 'NeuralCodes.Counter.tick_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.tick_label

/--
info: 'NeuralCodes.Counter.finishes_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.finishes_iff

/--
info: 'NeuralCodes.Rabin.cover_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.cover_trivial

/--
info: 'NeuralCodes.Rabin.halting_presentations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.halting_presentations

/--
info: 'NeuralCodes.Rabin.adian_rabin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.adian_rabin

/--
info: 'NeuralCodes.Counter.re_primrec_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.re_primrec_reduction

/--
info: 'NeuralCodes.Counter.re_reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.re_reduces

/--
info: 'NeuralCodes.Counter.re_of_reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.re_of_reduces

/--
info: 'NeuralCodes.Counter.re_iff_reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.re_iff_reduces

/--
info: 'NeuralCodes.Rabin.identities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.identities

/--
info: 'NeuralCodes.Rabin.old_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.old_identity

/--
info: 'NeuralCodes.Rabin.find_identities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.find_identities

/--
info: 'NeuralCodes.Rabin.productWord_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.productWord_mk

/--
info: 'NeuralCodes.Rabin.spherical_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.spherical_word

/--
info: 'NeuralCodes.Rabin.product_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.product_prim

/--
info: 'NeuralCodes.Rabin.primrec_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.primrec_of_finite

/--
info: 'NeuralCodes.Rabin.indexed_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.indexed_cover

/--
info: 'NeuralCodes.Counter.Action.exists_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.Action.exists_model

/--
info: 'NeuralCodes.Counter.marked_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.marked_iff

/--
info: 'NeuralCodes.Counter.match_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.match_orbits

/--
info: 'NeuralCodes.Counter.move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.move

/--
info: 'NeuralCodes.Rabin.exact_cochains' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.exact_cochains

/--
info: 'NeuralCodes.Rabin.presentation_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.presentation_family

/--
info: 'NeuralCodes.Rabin.section_four_families' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.section_four_families

/--
info: 'NeuralCodes.Rabin.Family.undecidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.Family.undecidable

/--
info: 'NeuralCodes.Rabin.realized_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.realized_iff

/--
info: 'NeuralCodes.Rabin.realized_iff_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.realized_iff_complete

/--
info: 'NeuralCodes.Rabin.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.action

/--
info: 'NeuralCodes.Rabin.amalgam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.amalgam

/--
info: 'NeuralCodes.Rabin.basis' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.basis

/--
info: 'NeuralCodes.Rabin.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.collapse

/--
info: 'NeuralCodes.Rabin.abelian_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.abelian_trivial

/--
info: 'NeuralCodes.Rabin.perfect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.perfect

/--
info: 'NeuralCodes.Rabin.embeds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.embeds

/--
info: 'NeuralCodes.Rabin.trivial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.trivial_iff

/--
info: 'NeuralCodes.Rabin.map_body' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.map_body

/--
info: 'NeuralCodes.Rabin.map_glue' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.map_glue

/--
info: 'NeuralCodes.Rabin.lift_image' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.lift_image

/--
info: 'NeuralCodes.Rabin.lift_joinRel_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.lift_joinRel_iff

/--
info: 'NeuralCodes.Rabin.lift_relations_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.lift_relations_iff

/--
info: 'NeuralCodes.Rabin.lift_relations' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.lift_relations

/--
info: 'NeuralCodes.Rabin.present_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.present_join

/--
info: 'NeuralCodes.Rabin.present_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.present_fixed

/--
info: 'NeuralCodes.Rabin.present' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.present

/--
info: 'NeuralCodes.Counter.machine_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.machine_group

/--
info: 'NeuralCodes.Counter.rels_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.rels_finite

/--
info: 'NeuralCodes.Counter.represent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.represent

/--
info: 'NeuralCodes.Counter.Model.translate' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.Model.translate

/--
info: 'NeuralCodes.Counter.Model.invariant' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.Model.invariant

/--
info: 'NeuralCodes.Counter.inverse_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.inverse_prim

/--
info: 'NeuralCodes.Counter.markerWord_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.markerWord_prim

/--
info: 'NeuralCodes.Counter.markerWord_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.markerWord_iff

/--
info: 'NeuralCodes.Counter.words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.words

/--
info: 'NeuralCodes.Rabin.spherical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.spherical

/--
info: 'NeuralCodes.Counter.halting_words' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.halting_words

/--
info: 'NeuralCodes.Counter.novikov_boone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Counter.novikov_boone

/--
info: 'NeuralCodes.Rabin.reduce_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.reduce_prim

/--
info: 'NeuralCodes.Rabin.word_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.word_prim

/-! Marker queries on a two-state machine with a parity test. -/

namespace GroupTests

open NeuralCodes.Counter

private def rules : Bool → Rule Bool
  | false => ⟨false, true, 2, 1, 0, 0, by decide, by decide⟩
  | true => ⟨true, true, 1, 1, 0, 1, by decide, by decide⟩

private def stops : Set Bool := {true}

/-- The input at position two moves to position one in the stopping state. -/
example : TrivialWord (rels rules stops) (markerWord Bool false 1) := by
  rw [markerWord_iff, marked_iff]
  intro P hp
  have h₀ : P true 0 := hp.1 true rfl
  have h₁ : P true 1 := (hp.2 true 0).mp h₀
  exact (hp.2 false 1).mpr h₁

/-- The input at position one lies outside the even progression. -/
example : ¬ TrivialWord (rels rules stops) (markerWord Bool false 0) := by
  rw [markerWord_iff, marked_iff]
  intro h
  let P : Bool → ℤ → Prop := fun i x => i = true ∨ x % 2 = 0
  have hp : Invariant rules stops P := by
    refine ⟨fun i hi => Or.inl hi, ?_⟩
    rintro (_ | _) x <;> simp [P, rules]
  exact (by decide +kernel : ¬ P false ((2 : ℤ) ^ 0)) (h P hp)

/-- Inverting a word reverses the order of the letters as well as their signs. -/
example : FreeGroup.reduce ([(true, true), (false, true), (false, false), (true, false)]) =
    [] := by decide +kernel

end GroupTests

/-! From finite presentations to contractibility and recognition in Section 4. -/

#check NeuralCodes.Cells.Input

#check NeuralCodes.Cells.rels

#check NeuralCodes.Cells.rows

#check NeuralCodes.Cells.coneList

#check NeuralCodes.Cells.Simple

#check NeuralCodes.Cells.Chains

#check NeuralCodes.Cells.Splitting

#check NeuralCodes.Cells.Terms

#check NeuralCodes.Cells.value

#check NeuralCodes.Cells.boundary

#check NeuralCodes.Cells.Table

#check NeuralCodes.Cells.applyTable

#check NeuralCodes.Cells.Pass

#check NeuralCodes.Cells.Certificate

#check NeuralCodes.Cells.Check

#check NeuralCodes.Cells.Completion

#check NeuralCodes.Cells.Tri

#check NeuralCodes.Cells.Fill

#check NeuralCodes.Cells.Disk

#check NeuralCodes.Cells.CycleBasis

#check NeuralCodes.Cells.BasisOn

#check NeuralCodes.Cells.Exposes

#check NeuralCodes.Cells.BoundaryBasis

#check NeuralCodes.Hardness.Exact

#check NeuralCodes.Hardness.OneMissing

#check NeuralCodes.Cells.active_data

#check NeuralCodes.Cells.spherical_basis

#check NeuralCodes.Cells.completion

#check NeuralCodes.Cells.family_reduction

#check NeuralCodes.Cells.contractible_reduction

#check NeuralCodes.Cells.chainMap_order

#check NeuralCodes.Cells.basis_image

#check NeuralCodes.Cells.boundary_basis

#check NeuralCodes.Cells.Disk.mono

#check NeuralCodes.Cells.Disk.support

#check NeuralCodes.Cells.Disk.boundary

#check NeuralCodes.Cells.cap_boundary

#check NeuralCodes.Cells.clones

#check NeuralCodes.Cells.filler_prim

#check NeuralCodes.Cells.block_prim

#check NeuralCodes.Cells.finger_prim

#check NeuralCodes.Cells.len_prim

#check NeuralCodes.Cells.cyc_prim

#check NeuralCodes.Cells.hZero_above

#check NeuralCodes.Cells.check_prim

#check NeuralCodes.Cells.Check.correct

#check NeuralCodes.Cells.Completion.certificate

#check NeuralCodes.Cells.mem_coneList

#check NeuralCodes.Cells.coneList_prim

#check NeuralCodes.Cells.Splitting.hZero

#check NeuralCodes.Cells.splitting_of_hZero

#check NeuralCodes.Cells.edges_prim

#check NeuralCodes.Cells.mem_edges

#check NeuralCodes.Cells.triangles_prim

#check NeuralCodes.Cells.mem_triangles

#check NeuralCodes.Cells.hZero_active

#check NeuralCodes.Cells.hZero_iff_singular

#check NeuralCodes.Cells.hOne_perfect

#check NeuralCodes.Cells.hZero_equiv

#check NeuralCodes.Cells.word_prim

#check NeuralCodes.Cells.wlen_prim

#check NeuralCodes.Cells.width_prim

#check NeuralCodes.Cells.relRegion_prim

#check NeuralCodes.Cells.topCount_prim

#check NeuralCodes.Cells.gap_prim

#check NeuralCodes.Cells.partner_prim

#check NeuralCodes.Cells.poly_equiv

#check NeuralCodes.Cells.simple_iff

#check NeuralCodes.Cells.realize

#check NeuralCodes.Cells.simple_reduction

#check NeuralCodes.Cells.simple_undecidable

#check NeuralCodes.Cells.cells_prim

#check NeuralCodes.Cells.mem_cells

#check NeuralCodes.Cells.rows_prim

#check NeuralCodes.Cells.mem_rows

#check NeuralCodes.Cells.rows_sparse

#check NeuralCodes.Cells.rows_complex

#check NeuralCodes.Cells.simple_skeleton

#check NeuralCodes.Cells.contractible_realization_iff

#check NeuralCodes.Cells.contractible_iff_hZero

#check NeuralCodes.Cells.hZero_of_contractible

#check NeuralCodes.Cells.boundary_prim

#check NeuralCodes.Cells.value_boundary

#check NeuralCodes.Cells.augmented_down

#check NeuralCodes.Cells.augmented_eq

#check NeuralCodes.Cells.splitting_iff

#check NeuralCodes.Cells.value_nil

#check NeuralCodes.Cells.value_cons

#check NeuralCodes.Cells.value_append

#check NeuralCodes.Cells.value_surjective

#check NeuralCodes.Cells.face_card_prim

#check NeuralCodes.Cells.value_eq_prim

#check NeuralCodes.Cells.support_prim

#check NeuralCodes.Cells.column_prim

#check NeuralCodes.Cells.opposite_prim

#check NeuralCodes.Cells.applyTable_prim

#check NeuralCodes.Cells.value_opposite

#check NeuralCodes.Cells.value_apply

#check NeuralCodes.Cells.linear_single

#check NeuralCodes.Cells.linear_exists

#check NeuralCodes.Cells.pass_prim

#check NeuralCodes.Cells.aug_down

#check NeuralCodes.Cells.supp_aug_mono

#check NeuralCodes.Cells.descend_cycle

#check NeuralCodes.Cells.descend_boundary

#check NeuralCodes.Cells.find_completion

#check NeuralCodes.Cells.cycle_basis

#check NeuralCodes.Cells.cap_expose

#check NeuralCodes.Cells.expose_cycle

#check NeuralCodes.Cells.cycle_polygon

#check NeuralCodes.Cells.bd_oriented_all

#check NeuralCodes.Cells.bd_chainMap_all

#check NeuralCodes.Cells.supp_chainMap_all

#check NeuralCodes.Cells.chainMap_fixed

#check NeuralCodes.Cells.retract_cycle

#check NeuralCodes.Cells.disk_cap

#check NeuralCodes.Cells.copy_disks

#check NeuralCodes.Cells.Exposes.mono

#check NeuralCodes.Cells.expose_all

#check NeuralCodes.Cells.join_cap

#check NeuralCodes.Cells.numbered

#check NeuralCodes.Cells.expansion

#check NeuralCodes.Cells.expand_vertex

#check NeuralCodes.Cells.expand_edge

#check NeuralCodes.Cells.expand_triangle

#check NeuralCodes.Cells.cancel_fill

#check NeuralCodes.Cells.graft_add

#check NeuralCodes.Cells.graft

#check NeuralCodes.Cells.Traced.one

#check NeuralCodes.Cells.Traced.mul

#check NeuralCodes.Cells.Traced.conj

#check NeuralCodes.Cells.traced_pos

#check NeuralCodes.Cells.traced_neg

#check NeuralCodes.Hardness.exact_instances

#check NeuralCodes.Hardness.cone_instances

#check NeuralCodes.Hardness.exact_promise

#check NeuralCodes.Hardness.cone_promise

#check NeuralCodes.Rabin.Family.realized_three

#check NeuralCodes.Hardness.raise_bound

#check NeuralCodes.Hardness.three

#check NeuralCodes.Hardness.reduces_bound

#check NeuralCodes.Hardness.reduces

#check NeuralCodes.Hardness.reduces_good

#check NeuralCodes.Hardness.reduces_cover

#check NeuralCodes.Hardness.complete_bound

#check NeuralCodes.Hardness.complete

#check NeuralCodes.Hardness.complete_good

#check NeuralCodes.Hardness.complete_cover

#check NeuralCodes.Hardness.undecidable_bound

#check NeuralCodes.Hardness.undecidable

#check NeuralCodes.Hardness.undecidable_good

#check NeuralCodes.Hardness.undecidable_cover

#check NeuralCodes.Hardness.not_re_bound

#check NeuralCodes.Hardness.not_re

#check NeuralCodes.Hardness.not_re_good

#check NeuralCodes.Hardness.not_re_cover

#check NeuralCodes.Hardness.no_bound

#check NeuralCodes.Hardness.unbounded

#check NeuralCodes.lemma_4_2

#check NeuralCodes.theorem_4_3

#check NeuralCodes.theorem_4_3_six

#check NeuralCodes.theorem_4_3_cover

#check NeuralCodes.Cells.collapse_prim

#check NeuralCodes.Cells.realize_cycle

#check NeuralCodes.Cells.face_bound

#check NeuralCodes.Cells.faces_finite

#check NeuralCodes.Cells.skeleton_le_prim

#check NeuralCodes.Cells.skeleton_prim

#check NeuralCodes.Cells.splits_congr

#check NeuralCodes.Cells.central_vanish

#check NeuralCodes.Cells.attach_hZero

#check NeuralCodes.Cells.boundaryBasis_of_hZero

#check NeuralCodes.Cells.tetra_completion

#check NeuralCodes.Cells.dart_inv

#check NeuralCodes.Cells.Route.edge

#check NeuralCodes.Cells.Route.trans

#check NeuralCodes.Cells.Route.symm

#check NeuralCodes.Cells.tree_lift

#check NeuralCodes.Cells.cycle_abelian

#check NeuralCodes.Cells.tri_sorted

#check NeuralCodes.Cells.triWord_eq

#check NeuralCodes.Cells.range_triWord

#check NeuralCodes.padDimension_valid

#check NeuralCodes.coneLists_missing_iff

#check NeuralCodes.primrec_dedup

#check NeuralCodes.primrec_free

#check NeuralCodes.Rabin.search

#check NeuralCodes.Rabin.balanced

/--
info: 'NeuralCodes.Cells.active_data' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.active_data

/--
info: 'NeuralCodes.Cells.spherical_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.spherical_basis

/--
info: 'NeuralCodes.Cells.completion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.completion

/--
info: 'NeuralCodes.Cells.family_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.family_reduction

/--
info: 'NeuralCodes.Cells.contractible_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.contractible_reduction

/--
info: 'NeuralCodes.Cells.chainMap_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.chainMap_order

/--
info: 'NeuralCodes.Cells.basis_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.basis_image

/--
info: 'NeuralCodes.Cells.boundary_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.boundary_basis

/--
info: 'NeuralCodes.Cells.Disk.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Disk.mono

/--
info: 'NeuralCodes.Cells.Disk.support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Disk.support

/--
info: 'NeuralCodes.Cells.Disk.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Disk.boundary

/--
info: 'NeuralCodes.Cells.cap_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cap_boundary

/--
info: 'NeuralCodes.Cells.clones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.clones

/--
info: 'NeuralCodes.Cells.filler_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.filler_prim

/--
info: 'NeuralCodes.Cells.block_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.block_prim

/--
info: 'NeuralCodes.Cells.finger_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.finger_prim

/--
info: 'NeuralCodes.Cells.len_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.len_prim

/--
info: 'NeuralCodes.Cells.cyc_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cyc_prim

/--
info: 'NeuralCodes.Cells.hZero_above' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hZero_above

/--
info: 'NeuralCodes.Cells.check_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.check_prim

/--
info: 'NeuralCodes.Cells.Check.correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Check.correct

/--
info: 'NeuralCodes.Cells.Completion.certificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Completion.certificate

/--
info: 'NeuralCodes.Cells.mem_coneList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.mem_coneList

/--
info: 'NeuralCodes.Cells.coneList_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.coneList_prim

/--
info: 'NeuralCodes.Cells.Splitting.hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Splitting.hZero

/--
info: 'NeuralCodes.Cells.splitting_of_hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.splitting_of_hZero

/--
info: 'NeuralCodes.Cells.edges_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.edges_prim

/--
info: 'NeuralCodes.Cells.mem_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.mem_edges

/--
info: 'NeuralCodes.Cells.triangles_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.triangles_prim

/--
info: 'NeuralCodes.Cells.mem_triangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.mem_triangles

/--
info: 'NeuralCodes.Cells.hZero_active' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hZero_active

/--
info: 'NeuralCodes.Cells.hZero_iff_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hZero_iff_singular

/--
info: 'NeuralCodes.Cells.hOne_perfect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hOne_perfect

/--
info: 'NeuralCodes.Cells.hZero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hZero_equiv

/--
info: 'NeuralCodes.Cells.word_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.word_prim

/--
info: 'NeuralCodes.Cells.wlen_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.wlen_prim

/--
info: 'NeuralCodes.Cells.width_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.width_prim

/--
info: 'NeuralCodes.Cells.relRegion_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.relRegion_prim

/--
info: 'NeuralCodes.Cells.topCount_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.topCount_prim

/--
info: 'NeuralCodes.Cells.gap_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.gap_prim

/--
info: 'NeuralCodes.Cells.partner_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.partner_prim

/--
info: 'NeuralCodes.Cells.poly_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.poly_equiv

/--
info: 'NeuralCodes.Cells.simple_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.simple_iff

/--
info: 'NeuralCodes.Cells.realize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.realize

/--
info: 'NeuralCodes.Cells.simple_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.simple_reduction

/--
info: 'NeuralCodes.Cells.simple_undecidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.simple_undecidable

/--
info: 'NeuralCodes.Cells.cells_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cells_prim

/--
info: 'NeuralCodes.Cells.mem_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.mem_cells

/--
info: 'NeuralCodes.Cells.rows_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.rows_prim

/--
info: 'NeuralCodes.Cells.mem_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.mem_rows

/--
info: 'NeuralCodes.Cells.rows_sparse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.rows_sparse

/--
info: 'NeuralCodes.Cells.rows_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.rows_complex

/--
info: 'NeuralCodes.Cells.simple_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.simple_skeleton

/--
info: 'NeuralCodes.Cells.contractible_realization_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.contractible_realization_iff

/--
info: 'NeuralCodes.Cells.contractible_iff_hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.contractible_iff_hZero

/--
info: 'NeuralCodes.Cells.hZero_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.hZero_of_contractible

/--
info: 'NeuralCodes.Cells.boundary_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.boundary_prim

/--
info: 'NeuralCodes.Cells.value_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_boundary

/--
info: 'NeuralCodes.Cells.augmented_down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.augmented_down

/--
info: 'NeuralCodes.Cells.augmented_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.augmented_eq

/--
info: 'NeuralCodes.Cells.splitting_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.splitting_iff

/--
info: 'NeuralCodes.Cells.value_nil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_nil

/--
info: 'NeuralCodes.Cells.value_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_cons

/--
info: 'NeuralCodes.Cells.value_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_append

/--
info: 'NeuralCodes.Cells.value_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_surjective

/--
info: 'NeuralCodes.Cells.face_card_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.face_card_prim

/--
info: 'NeuralCodes.Cells.value_eq_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_eq_prim

/--
info: 'NeuralCodes.Cells.support_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.support_prim

/--
info: 'NeuralCodes.Cells.column_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.column_prim

/--
info: 'NeuralCodes.Cells.opposite_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.opposite_prim

/--
info: 'NeuralCodes.Cells.applyTable_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.applyTable_prim

/--
info: 'NeuralCodes.Cells.value_opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_opposite

/--
info: 'NeuralCodes.Cells.value_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.value_apply

/--
info: 'NeuralCodes.Cells.linear_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.linear_single

/--
info: 'NeuralCodes.Cells.linear_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.linear_exists

/--
info: 'NeuralCodes.Cells.pass_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.pass_prim

/--
info: 'NeuralCodes.Cells.aug_down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.aug_down

/--
info: 'NeuralCodes.Cells.supp_aug_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.supp_aug_mono

/--
info: 'NeuralCodes.Cells.descend_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.descend_cycle

/--
info: 'NeuralCodes.Cells.descend_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.descend_boundary

/--
info: 'NeuralCodes.Cells.find_completion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.find_completion

/--
info: 'NeuralCodes.Cells.cycle_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cycle_basis

/--
info: 'NeuralCodes.Cells.cap_expose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cap_expose

/--
info: 'NeuralCodes.Cells.expose_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expose_cycle

/--
info: 'NeuralCodes.Cells.cycle_polygon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cycle_polygon

/--
info: 'NeuralCodes.Cells.bd_oriented_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.bd_oriented_all

/--
info: 'NeuralCodes.Cells.bd_chainMap_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.bd_chainMap_all

/--
info: 'NeuralCodes.Cells.supp_chainMap_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.supp_chainMap_all

/--
info: 'NeuralCodes.Cells.chainMap_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.chainMap_fixed

/--
info: 'NeuralCodes.Cells.retract_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.retract_cycle

/--
info: 'NeuralCodes.Cells.disk_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.disk_cap

/--
info: 'NeuralCodes.Cells.copy_disks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.copy_disks

/--
info: 'NeuralCodes.Cells.Exposes.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Exposes.mono

/--
info: 'NeuralCodes.Cells.expose_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expose_all

/--
info: 'NeuralCodes.Cells.join_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.join_cap

/--
info: 'NeuralCodes.Cells.numbered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.numbered

/--
info: 'NeuralCodes.Cells.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expansion

/--
info: 'NeuralCodes.Cells.expand_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expand_vertex

/--
info: 'NeuralCodes.Cells.expand_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expand_edge

/--
info: 'NeuralCodes.Cells.expand_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.expand_triangle

/--
info: 'NeuralCodes.Cells.cancel_fill' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cancel_fill

/--
info: 'NeuralCodes.Cells.graft_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.graft_add

/--
info: 'NeuralCodes.Cells.graft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.graft

/--
info: 'NeuralCodes.Cells.Traced.one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Traced.one

/--
info: 'NeuralCodes.Cells.Traced.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Traced.mul

/--
info: 'NeuralCodes.Cells.Traced.conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Traced.conj

/--
info: 'NeuralCodes.Cells.traced_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.traced_pos

/--
info: 'NeuralCodes.Cells.traced_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.traced_neg

/--
info: 'NeuralCodes.Hardness.exact_instances' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.exact_instances

/--
info: 'NeuralCodes.Hardness.cone_instances' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.cone_instances

/--
info: 'NeuralCodes.Hardness.exact_promise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.exact_promise

/--
info: 'NeuralCodes.Hardness.cone_promise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.cone_promise

/--
info: 'NeuralCodes.Rabin.Family.realized_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.Family.realized_three

/--
info: 'NeuralCodes.Hardness.raise_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.raise_bound

/--
info: 'NeuralCodes.Hardness.three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.three

/--
info: 'NeuralCodes.Hardness.reduces_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.reduces_bound

/--
info: 'NeuralCodes.Hardness.reduces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.reduces

/--
info: 'NeuralCodes.Hardness.reduces_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.reduces_good

/--
info: 'NeuralCodes.Hardness.reduces_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.reduces_cover

/--
info: 'NeuralCodes.Hardness.complete_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.complete_bound

/--
info: 'NeuralCodes.Hardness.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.complete

/--
info: 'NeuralCodes.Hardness.complete_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.complete_good

/--
info: 'NeuralCodes.Hardness.complete_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.complete_cover

/--
info: 'NeuralCodes.Hardness.undecidable_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.undecidable_bound

/--
info: 'NeuralCodes.Hardness.undecidable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.undecidable

/--
info: 'NeuralCodes.Hardness.undecidable_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.undecidable_good

/--
info: 'NeuralCodes.Hardness.undecidable_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.undecidable_cover

/--
info: 'NeuralCodes.Hardness.not_re_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.not_re_bound

/--
info: 'NeuralCodes.Hardness.not_re' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.not_re

/--
info: 'NeuralCodes.Hardness.not_re_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.not_re_good

/--
info: 'NeuralCodes.Hardness.not_re_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.not_re_cover

/--
info: 'NeuralCodes.Hardness.no_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.no_bound

/--
info: 'NeuralCodes.Hardness.unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Hardness.unbounded

/--
info: 'NeuralCodes.lemma_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lemma_4_2

/--
info: 'NeuralCodes.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3

/--
info: 'NeuralCodes.theorem_4_3_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_six

/--
info: 'NeuralCodes.theorem_4_3_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.theorem_4_3_cover

/--
info: 'NeuralCodes.Cells.collapse_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.collapse_prim

/--
info: 'NeuralCodes.Cells.realize_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.realize_cycle

/--
info: 'NeuralCodes.Cells.face_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.face_bound

/--
info: 'NeuralCodes.Cells.faces_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.faces_finite

/--
info: 'NeuralCodes.Cells.skeleton_le_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.skeleton_le_prim

/--
info: 'NeuralCodes.Cells.skeleton_prim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.skeleton_prim

/--
info: 'NeuralCodes.Cells.splits_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.splits_congr

/--
info: 'NeuralCodes.Cells.central_vanish' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.central_vanish

/--
info: 'NeuralCodes.Cells.attach_hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.attach_hZero

/--
info: 'NeuralCodes.Cells.boundaryBasis_of_hZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.boundaryBasis_of_hZero

/--
info: 'NeuralCodes.Cells.tetra_completion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.tetra_completion

/--
info: 'NeuralCodes.Cells.dart_inv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.dart_inv

/--
info: 'NeuralCodes.Cells.Route.edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Route.edge

/--
info: 'NeuralCodes.Cells.Route.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Route.trans

/--
info: 'NeuralCodes.Cells.Route.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.Route.symm

/--
info: 'NeuralCodes.Cells.tree_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.tree_lift

/--
info: 'NeuralCodes.Cells.cycle_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.cycle_abelian

/--
info: 'NeuralCodes.Cells.tri_sorted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.tri_sorted

/--
info: 'NeuralCodes.Cells.triWord_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.triWord_eq

/--
info: 'NeuralCodes.Cells.range_triWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Cells.range_triWord

/--
info: 'NeuralCodes.padDimension_valid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.padDimension_valid

/--
info: 'NeuralCodes.coneLists_missing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.coneLists_missing_iff

/--
info: 'NeuralCodes.primrec_dedup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_dedup

/--
info: 'NeuralCodes.primrec_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.primrec_free

/--
info: 'NeuralCodes.Rabin.search' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.search

/--
info: 'NeuralCodes.Rabin.balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Rabin.balanced


namespace CellTests

open NeuralCodes NeuralCodes.Cells

/-- A tetrahedron boundary has the signs of the four ordered deletions. -/
example : boundary [([0, 1, 2, 3], true)] =
    [([1, 2, 3], true), ([0, 2, 3], false), ([0, 1, 3], true), ([0, 1, 2], false)] :=
  by decide +kernel

/-- The repeated endpoint is deleted with both of its occurrences. -/
example : boundary [([2, 0, 2], true)] = [([2, 2], true), ([0], false)] := by decide +kernel

/-- Signs are reversed together when applying a table to a negative term. -/
example : applyTable [([0, 1], [([0], false), ([1], true)])] [([1, 0], false)] =
    [([0], true), ([1], false)] := by decide +kernel

/-- A pair of canceling letters gives a relator of length zero. -/
example : TopComb.PresentationComplex.wlen
    (rels ([[(0, true), (0, false)]] : Input 1)) 0 = 0 := by decide +kernel

/-- All signed codimension-two incidences cancel. -/
example (l : Terms) : value (boundary (boundary l)) = 0 := by
  rw [value_boundary, value_boundary, TopComb.SetChain.bd_bd]

/-- Restricting the test to codes of maximum word size five with the apex missing
already gives the lower bound. -/
example {q : Rows → Prop} (hq : ComputablePred q) :
    ¬ ∀ L, Hardness.OneMissing 4 L → (q L ↔ goodLists L) :=
  Hardness.cone_promise 3 le_rfl hq

end CellTests

/-! Perfect Morse matchings in dimension at most three. -/

#check @NeuralCodes.HasPerfectMorseMatching

/--
info: 'NeuralCodes.HasPerfectMorseMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.HasPerfectMorseMatching

#check @NeuralCodes.perfectMorseThree

/--
info: 'NeuralCodes.perfectMorseThree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.perfectMorseThree

#check @NeuralCodes.hasPerfectMorseMatching_iff

/--
info: 'NeuralCodes.hasPerfectMorseMatching_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.hasPerfectMorseMatching_iff

#check @NeuralCodes.paperCollapsible_iff_hasPerfectMorseMatching

/--
info: 'NeuralCodes.paperCollapsible_iff_hasPerfectMorseMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.paperCollapsible_iff_hasPerfectMorseMatching

#check @NeuralCodes.perfectMorseThree_complete

/--
info: 'NeuralCodes.perfectMorseThree_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.perfectMorseThree_complete

#check NeuralCodes.isConvexRealizable_card_sub_one
/--
info: 'NeuralCodes.isConvexRealizable_card_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isConvexRealizable_card_sub_one

#check NeuralCodes.exists_isConvexRealizable
/--
info: 'NeuralCodes.exists_isConvexRealizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_isConvexRealizable

#check NeuralCodes.Code.IsConvexRealizable.card_le_one
/--
info: 'NeuralCodes.Code.IsConvexRealizable.card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsConvexRealizable.card_le_one

#check NeuralCodes.isLeast_codimOneCode
/--
info: 'NeuralCodes.isLeast_codimOneCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isLeast_codimOneCode

#check NeuralCodes.exists_not_isConvexRealizable
/--
info: 'NeuralCodes.exists_not_isConvexRealizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_not_isConvexRealizable

#check NeuralCodes.Realization.isContractible_link_of_notMem
/--
info: 'NeuralCodes.Realization.isContractible_link_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Realization.isContractible_link_of_notMem

#check NeuralCodes.not_isRelOpenConvex_of_restrict
/--
info: 'NeuralCodes.not_isRelOpenConvex_of_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.not_isRelOpenConvex_of_restrict

#check NeuralCodes.feedforwardCode_ne_of_restrict
/--
info: 'NeuralCodes.feedforwardCode_ne_of_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.feedforwardCode_ne_of_restrict

#check NeuralCodes.exists_restrict_isConvexRealizable
/--
info: 'NeuralCodes.exists_restrict_isConvexRealizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_restrict_isConvexRealizable

#check NeuralCodes.mem_feedforwardCode_iff_support
/--
info: 'NeuralCodes.mem_feedforwardCode_iff_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.mem_feedforwardCode_iff_support

#check NeuralCodes.exists_feedforwardCode_maximalWords_eq
/--
info: 'NeuralCodes.exists_feedforwardCode_maximalWords_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_feedforwardCode_maximalWords_eq

#check NeuralCodes.maximalWords_nonempty_and_isAntichain
/--
info: 'NeuralCodes.maximalWords_nonempty_and_isAntichain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.maximalWords_nonempty_and_isAntichain

#check NeuralCodes.exists_homotopyEquiv_orthant_diff
/--
info: 'NeuralCodes.exists_homotopyEquiv_orthant_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_homotopyEquiv_orthant_diff

#check NeuralCodes.existsUnique_maximal_feedforwardCode
/--
info: 'NeuralCodes.existsUnique_maximal_feedforwardCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.existsUnique_maximal_feedforwardCode

#check NeuralCodes.Code.IsMaxInterComplete.locallyGood
/--
info: 'NeuralCodes.Code.IsMaxInterComplete.locallyGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsMaxInterComplete.locallyGood

#check NeuralCodes.Code.IsMaxInterComplete.exists_realization
/--
info: 'NeuralCodes.Code.IsMaxInterComplete.exists_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsMaxInterComplete.exists_realization

#check NeuralCodes.Code.IsMaxInterComplete.isConvex
/--
info: 'NeuralCodes.Code.IsMaxInterComplete.isConvex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.Code.IsMaxInterComplete.isConvex

#check NeuralCodes.exists_realization_two
/--
info: 'NeuralCodes.exists_realization_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_realization_two

#check NeuralCodes.exists_realization_two_of_disjoint
/--
info: 'NeuralCodes.exists_realization_two_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.exists_realization_two_of_disjoint

#check NeuralCodes.minimumCode_eq_maxIntersections
/--
info: 'NeuralCodes.minimumCode_eq_maxIntersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.minimumCode_eq_maxIntersections

#check NeuralCodes.isConvex_iff_isMaxInterComplete
/--
info: 'NeuralCodes.isConvex_iff_isMaxInterComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isConvex_iff_isMaxInterComplete

#check NeuralCodes.locallyGood_iff_isMaxInterComplete
/--
info: 'NeuralCodes.locallyGood_iff_isMaxInterComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.locallyGood_iff_isMaxInterComplete

#check NeuralCodes.isConvex_iff_of_minimumCode_eq
/--
info: 'NeuralCodes.isConvex_iff_of_minimumCode_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isConvex_iff_of_minimumCode_eq

#check NeuralCodes.lt_of_isConvexRealizable
/--
info: 'NeuralCodes.lt_of_isConvexRealizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.lt_of_isConvexRealizable

#check NeuralCodes.dCollapsible_nerveSets
/--
info: 'NeuralCodes.dCollapsible_nerveSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.dCollapsible_nerveSets

#check NeuralCodes.DCollapsible.isLeray
/--
info: 'NeuralCodes.DCollapsible.isLeray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.DCollapsible.isLeray

#check NeuralCodes.isLeray_nerveSets
/--
info: 'NeuralCodes.isLeray_nerveSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.isLeray_nerveSets

#check NeuralCodes.DCollapsible.induced
/--
info: 'NeuralCodes.DCollapsible.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NeuralCodes.DCollapsible.induced
