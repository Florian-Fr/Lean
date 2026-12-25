import SignRank

/-!
# Statement and axiom audit for arXiv:2604.01510

The statement of every result and definition, and for each result a guard that its transitive
axioms are exactly `propext`, `Classical.choice` and `Quot.sound`.
-/

#check SignRank.signRank
#check SignRank.SignRankLE
#check SignRank.kappa
#check SignRank.realization
#check SignRank.kappa_image_points
#check SignRank.LinIndexLE
#check SignRank.linIndex
#check SignRank.faces
#check SignRank.ghd
#check SignRank.lemma_1
#check SignRank.corollary_2
#check SignRank.corollary_2_index
#check SignRank.lemma_1_simplexwise
#check SignRank.signRankLE_succ_iff
#check SignRank.crossBoundary
#check SignRank.lemma_10
#check SignRank.facetMatrix
#check SignRank.lemma_15
#check SignRank.lemma_15_exists
#check SignRank.rowComplex
#check SignRank.claim_24
#check SignRank.proposition_11
#check SignRank.corollary_12
#check SignRank.lemma_13
#check SignRank.lemma_13_connGE
#check SignRank.lemma_14
#check SignRank.fact_16
#check SignRank.HasCrossCopy
#check SignRank.omegaDiamond
#check SignRank.AntiShattered
#check SignRank.omegaDiamond_faces
#check SignRank.theorem_26
#check SignRank.theorem_26_even
#check SignRank.proposition_6
#check SignRank.chain_3
#check SignRank.chain_3_index
#check SignRank.shores
#check SignRank.interFamily
#check SignRank.HasChain
#check SignRank.height
#check SignRank.cell
#check SignRank.largeCell
#check SignRank.toSign
#check SignRank.lemma_30
#check SignRank.theorem_29
#check SignRank.hadamard
#check SignRank.lemma_31
#check SignRank.vc_hadamard
#check SignRank.theorem_32_lower
#check SignRank.signComplex
#check SignRank.flipMap
#check SignRank.signInvolution
#check SignRank.indexLE_neg_of_flipMap
#check SignRank.lemma_28
#check SignRank.lemma_28_index
#check SignRank.hull
#check SignRank.theorem_27_indexLE
#check SignRank.theorem_27
#check SignRank.theorem_29_index
#check SignRank.theorem_32
#check SignRank.Incidence
#check SignRank.lemma_35
#check SignRank.signedIncidence
#check SignRank.proposition_34_index
#check SignRank.proposition_34_index_le
#check SignRank.signPatterns
#check SignRank.Inc
#check SignRank.bilinear
#check SignRank.theorem_33
#check SignRank.theorem_33_explicit
#check SignRank.card_signRankLE_le
#check SignRank.proposition_34_signRank_le
#check SignRank.proposition_34
#check SignRank.proposition_8
#check SignRank.proposition_8_explicit
#check SignRank.IsTotal
#check SignRank.question_7
#check SignRank.question_9
#check SignRank.question_37
#check SignRank.question_37_answer
#check SignRank.question_37_sign
#check SignRank.conjecture_39
#check SignRank.vr
#check SignRank.vrAction
#check SignRank.ghdMap
#check SignRank.tOf
#check SignRank.vr_eq
#check SignRank.connGE_vr_of_le
#check SignRank.lemma_18
#check SignRank.lemma_18_cube
#check SignRank.theorem_21
#check SignRank.theorem_21_of_le
#check SignRank.lt_alpha
#check SignRank.claim_23
#check SignRank.vrT
#check SignRank.vrTAction
#check SignRank.vrTIncl
#check SignRank.TFace
#check SignRank.cover
#check SignRank.kT
#check SignRank.kTHomotopyEquiv
#check SignRank.vrT_le
#check SignRank.vrTAction_involutive
#check SignRank.vrTAction_ne
#check SignRank.isClosedEmbedding_vrTIncl
#check SignRank.vrTIncl_action
#check SignRank.biInf_cover
#check SignRank.connGE_biInf_cover
#check SignRank.connGE_kT
#check SignRank.nerve_cover_eq
#check SignRank.connGE_nerve_cover
#check SignRank.connGE_vrT
#check SignRank.lemma_22_vrT
#check SignRank.lemma_22
#check SignRank.ghdMap_action
#check SignRank.lemma_20
#check SignRank.theorem_17
#check SignRank.le_tOf
#check SignRank.lemma_5
#check SignRank.lemma_5_sharp
#check SignRank.theorem_4
#check SignRank.theorem_3
#check SignRank.theorem_3_ratio
#check SignRank.coindexGE_completion
#check SignRank.question_9_imp_conjecture_39
#check SignRank.two_le_ncard_vertices
#check SignRank.two_le_ncard_facets
#check SignRank.theorem_38_explicit
#check SignRank.theorem_38

/-- info: 'SignRank.kappa_image_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.kappa_image_points

/-- info: 'SignRank.lemma_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_1

/-- info: 'SignRank.corollary_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.corollary_2

/-- info: 'SignRank.corollary_2_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.corollary_2_index

/-- info: 'SignRank.lemma_1_simplexwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_1_simplexwise

/-- info: 'SignRank.signRankLE_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.signRankLE_succ_iff

/-- info: 'SignRank.lemma_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_10

/-- info: 'SignRank.lemma_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_15

/-- info: 'SignRank.lemma_15_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_15_exists

/-- info: 'SignRank.claim_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.claim_24

/-- info: 'SignRank.proposition_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_11

/-- info: 'SignRank.corollary_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.corollary_12

/-- info: 'SignRank.lemma_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_13

/-- info: 'SignRank.lemma_13_connGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_13_connGE

/-- info: 'SignRank.lemma_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_14

/-- info: 'SignRank.fact_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.fact_16

/-- info: 'SignRank.omegaDiamond_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.omegaDiamond_faces

/-- info: 'SignRank.theorem_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_26

/-- info: 'SignRank.theorem_26_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_26_even

/-- info: 'SignRank.proposition_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_6

/-- info: 'SignRank.chain_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.chain_3

/-- info: 'SignRank.chain_3_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.chain_3_index

/-- info: 'SignRank.lemma_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_30

/-- info: 'SignRank.theorem_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_29

/-- info: 'SignRank.lemma_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_31

/-- info: 'SignRank.vc_hadamard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vc_hadamard

/-- info: 'SignRank.theorem_32_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_32_lower

/-- info: 'SignRank.proposition_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_8

/-- info: 'SignRank.proposition_8_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_8_explicit

/-- info: 'SignRank.question_37_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.question_37_answer

/-- info: 'SignRank.question_37_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.question_37_sign

/-- info: 'SignRank.vr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vr_eq

/-- info: 'SignRank.connGE_vr_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.connGE_vr_of_le

/-- info: 'SignRank.lemma_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_18

/-- info: 'SignRank.lemma_18_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_18_cube

/-- info: 'SignRank.theorem_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_21

/-- info: 'SignRank.theorem_21_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_21_of_le

/-- info: 'SignRank.lt_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lt_alpha

/-- info: 'SignRank.claim_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.claim_23

/-- info: 'SignRank.vrT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vrT_le

/-- info: 'SignRank.vrTAction_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vrTAction_involutive

/-- info: 'SignRank.vrTAction_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vrTAction_ne

/-- info: 'SignRank.isClosedEmbedding_vrTIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.isClosedEmbedding_vrTIncl

/-- info: 'SignRank.vrTIncl_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.vrTIncl_action

/-- info: 'SignRank.biInf_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.biInf_cover

/-- info: 'SignRank.connGE_biInf_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.connGE_biInf_cover

/-- info: 'SignRank.connGE_kT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.connGE_kT

/-- info: 'SignRank.nerve_cover_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.nerve_cover_eq

/-- info: 'SignRank.connGE_nerve_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.connGE_nerve_cover

/-- info: 'SignRank.connGE_vrT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.connGE_vrT

/-- info: 'SignRank.lemma_22_vrT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_22_vrT

/-- info: 'SignRank.lemma_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_22

/-- info: 'SignRank.ghdMap_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ghdMap_action

/-- info: 'SignRank.lemma_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_20

/-- info: 'SignRank.theorem_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_17

/-- info: 'SignRank.le_tOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.le_tOf

/-- info: 'SignRank.lemma_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_5

/-- info: 'SignRank.lemma_5_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_5_sharp

/-- info: 'SignRank.theorem_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_4

/-- info: 'SignRank.theorem_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_3

/-- info: 'SignRank.theorem_3_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_3_ratio

/-- info: 'SignRank.coindexGE_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.coindexGE_completion

/-- info: 'SignRank.question_9_imp_conjecture_39' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.question_9_imp_conjecture_39

/-- info: 'SignRank.indexLE_neg_of_flipMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.indexLE_neg_of_flipMap

/-- info: 'SignRank.lemma_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_28

/-- info: 'SignRank.lemma_28_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_28_index

/-- info: 'SignRank.theorem_27_indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_27_indexLE

/-- info: 'SignRank.theorem_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_27

/-- info: 'SignRank.theorem_29_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_29_index

/-- info: 'SignRank.theorem_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_32

/-- info: 'SignRank.lemma_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.lemma_35

/-- info: 'SignRank.proposition_34_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_34_index

/-- info: 'SignRank.proposition_34_index_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_34_index_le

/-- info: 'SignRank.theorem_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_33

/-- info: 'SignRank.theorem_33_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_33_explicit

/-- info: 'SignRank.card_signRankLE_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.card_signRankLE_le

/-- info: 'SignRank.proposition_34_signRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_34_signRank_le

/-- info: 'SignRank.proposition_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.proposition_34

/-- info: 'SignRank.two_le_ncard_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.two_le_ncard_vertices

/-- info: 'SignRank.two_le_ncard_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.two_le_ncard_facets

/-- info: 'SignRank.theorem_38_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_38_explicit

/-- info: 'SignRank.theorem_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.theorem_38

/-! ### Order types, labelled polytopes and set systems -/

#check SignRank.ncard_chirotopes_le
#check SignRank.mem_faceSets_iff
#check SignRank.faceSets_eq_of_orderType_eq
#check SignRank.ncard_orderTypes_le_explicit
#check SignRank.ncard_orderTypes_le
#check SignRank.ncard_labelledPolytopes_le
#check SignRank.card_realizableMatrices_le_separations
#check SignRank.two_pow_le_entropy
#check SignRank.half_sub_lt_realizationDim

/-- info: 'SignRank.ncard_chirotopes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_chirotopes_le

/-- info: 'SignRank.mem_faceSets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.mem_faceSets_iff

/-- info: 'SignRank.faceSets_eq_of_orderType_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.faceSets_eq_of_orderType_eq

/-- info: 'SignRank.ncard_orderTypes_le_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_orderTypes_le_explicit

/-- info: 'SignRank.ncard_orderTypes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_orderTypes_le

/-- info: 'SignRank.ncard_labelledPolytopes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_labelledPolytopes_le

/-- info: 'SignRank.card_realizableMatrices_le_separations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.card_realizableMatrices_le_separations

/-- info: 'SignRank.two_pow_le_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.two_pow_le_entropy

/-- info: 'SignRank.half_sub_lt_realizationDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.half_sub_lt_realizationDim
