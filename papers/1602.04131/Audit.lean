module

import EuclideanRips

/-!
# Statements and transitive axioms

The results of arXiv:1602.04131 formalized by this package, Theorem III with the cited theorem of
Dranishnikov and Repovš from the library, the structural steps
in the realization theorems for infinite and finite vertex sets, Hausmann's theorem and the fiber
and nerve lemmas for infinite complexes from the library, the geometric lemmas behind
Proposition 3.6, the triad proposition and the planar lemmas behind Theorems I and IV,
the visibility lemma for simple polygons, and the statements of Conjectures 7.1 and 7.2.
-/

#check EuclideanRips.theorem_III
/-- info: 'EuclideanRips.theorem_III' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_III

#check EuclideanRips.dranishnikov_repovs
/-- info: 'EuclideanRips.dranishnikov_repovs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.dranishnikov_repovs

#check TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented
/-- info: 'TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented

#check TopComb.PresentationComplex.edgePathGroupEquiv
/-- info: 'TopComb.PresentationComplex.edgePathGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.edgePathGroupEquiv

#check EuclideanRips.remark_1_4_strict
/-- info: 'EuclideanRips.remark_1_4_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_1_4_strict

#check EuclideanRips.remark_1_4_closed
/-- info: 'EuclideanRips.remark_1_4_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_1_4_closed

#check EuclideanRips.lemma_5_1
/-- info: 'EuclideanRips.lemma_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_5_1

#check EuclideanRips.isCrushing_starCrushing
/-- info: 'EuclideanRips.isCrushing_starCrushing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.isCrushing_starCrushing

#check TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing
/-- info: 'TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing

#check EuclideanRips.theorem_5_2
/-- info: 'EuclideanRips.theorem_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_5_2

#check EuclideanRips.ripsSet_model_of_stars
/-- info: 'EuclideanRips.ripsSet_model_of_stars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.ripsSet_model_of_stars

#check EuclideanRips.rips_space_model_of_stars
/-- info: 'EuclideanRips.rips_space_model_of_stars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.rips_space_model_of_stars

#check TopComb.Nerve.exists_homotopyEquiv_orderComplexMap
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_orderComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_orderComplexMap

#check TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover
/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover

#check EuclideanRips.lemma_5_3
/-- info: 'EuclideanRips.lemma_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_5_3

#check EuclideanRips.lemma_5_3_of_nonempty
/-- info: 'EuclideanRips.lemma_5_3_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_5_3_of_nonempty

#check EuclideanRips.theorem_5_4_forall
/-- info: 'EuclideanRips.theorem_5_4_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_5_4_forall

#check EuclideanRips.theorem_5_4
/-- info: 'EuclideanRips.theorem_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_5_4

#check EuclideanRips.theorem_II
/-- info: 'EuclideanRips.theorem_II' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_II

#check EuclideanRips.scaleHomeomorph
/-- info: 'EuclideanRips.scaleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.scaleHomeomorph

#check EuclideanRips.starConvex_openStar
/-- info: 'EuclideanRips.starConvex_openStar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.starConvex_openStar

#check EuclideanRips.openStar_nonempty_iff
/-- info: 'EuclideanRips.openStar_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.openStar_nonempty_iff

#check EuclideanRips.openStar_eq_iInter
/-- info: 'EuclideanRips.openStar_eq_iInter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.openStar_eq_iInter

#check EuclideanRips.rips_model_of_stars
/-- info: 'EuclideanRips.rips_model_of_stars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.rips_model_of_stars

#check EuclideanRips.range_proj
/-- info: 'EuclideanRips.range_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.range_proj

#check EuclideanRips.continuous_proj
/-- info: 'EuclideanRips.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.continuous_proj

#check EuclideanRips.shadow_eq_biUnion_card_le
/-- info: 'EuclideanRips.shadow_eq_biUnion_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.shadow_eq_biUnion_card_le

#check EuclideanRips.lemma_2_2
/-- info: 'EuclideanRips.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_2_2

#check EuclideanRips.proposition_3_1
/-- info: 'EuclideanRips.proposition_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_1

#check EuclideanRips.proposition_3_2
/-- info: 'EuclideanRips.proposition_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_2

#check EuclideanRips.proposition_3_2_of_convex
/-- info: 'EuclideanRips.proposition_3_2_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_2_of_convex

#check EuclideanRips.convex_dist_lt_dist
/-- info: 'EuclideanRips.convex_dist_lt_dist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.convex_dist_lt_dist

#check EuclideanRips.remark_3_5
/-- info: 'EuclideanRips.remark_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_3_5

#check EuclideanRips.proposition_3_6
/-- info: 'EuclideanRips.proposition_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_3_6

#check EuclideanRips.convexHull_inter_cases
/-- info: 'EuclideanRips.convexHull_inter_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.convexHull_inter_cases

#check EuclideanRips.exists_subsets_card_add_le
/-- info: 'EuclideanRips.exists_subsets_card_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.exists_subsets_card_add_le

#check EuclideanRips.proposition_4_1
/-- info: 'EuclideanRips.proposition_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_4_1

#check EuclideanRips.remark_4_2
/-- info: 'EuclideanRips.remark_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_2

#check EuclideanRips.remark_4_3
/-- info: 'EuclideanRips.remark_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_3

#check EuclideanRips.remark_4_4
/-- info: 'EuclideanRips.remark_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4

#check EuclideanRips.remark_4_4_exists
/-- info: 'EuclideanRips.remark_4_4_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4_exists

#check EuclideanRips.remark_4_4_dist
/-- info: 'EuclideanRips.remark_4_4_dist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4_dist

#check EuclideanRips.remark_4_4_link
/-- info: 'EuclideanRips.remark_4_4_link' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4_link

#check EuclideanRips.remark_4_4_inter
/-- info: 'EuclideanRips.remark_4_4_inter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4_inter

#check EuclideanRips.remark_4_4_not_joined
/-- info: 'EuclideanRips.remark_4_4_not_joined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.remark_4_4_not_joined

#check EuclideanRips.shadow_linkPts_subset
/-- info: 'EuclideanRips.shadow_linkPts_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.shadow_linkPts_subset

#check EuclideanRips.example_6_4
/-- info: 'EuclideanRips.example_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.example_6_4

#check EuclideanRips.example_6_4_homeomorph
/-- info: 'EuclideanRips.example_6_4_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.example_6_4_homeomorph

#check EuclideanRips.proposition_4_1_zerothHomotopy
/-- info: 'EuclideanRips.proposition_4_1_zerothHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_4_1_zerothHomotopy

#check EuclideanRips.proposition_2_3
/-- info: 'EuclideanRips.proposition_2_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_2_3

#check TopComb.isOneConnected_of_triad_convexCover
/-- info: 'TopComb.isOneConnected_of_triad_convexCover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOneConnected_of_triad_convexCover

#check EuclideanRips.isOneConnected_projShadow
/-- info: 'EuclideanRips.isOneConnected_projShadow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.isOneConnected_projShadow

#check EuclideanRips.theorem_I
/-- info: 'EuclideanRips.theorem_I' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_I

#check EuclideanRips.links_two
/-- info: 'EuclideanRips.links_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.links_two

#check EuclideanRips.cycle_le_four
/-- info: 'EuclideanRips.cycle_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.cycle_le_four

#check EuclideanRips.exists_crossBoundary_of_links
/-- info: 'EuclideanRips.exists_crossBoundary_of_links' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.exists_crossBoundary_of_links

#check TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton
/-- info: 'TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton

#check EuclideanRips.isNormalPseudomanifold_linkPts
/-- info: 'EuclideanRips.isNormalPseudomanifold_linkPts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.isNormalPseudomanifold_linkPts

#check EuclideanRips.lemma_6_1
/-- info: 'EuclideanRips.lemma_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.lemma_6_1

#check TopComb.Planar.IsSimplePolygon.jordan
/-- info: 'TopComb.Planar.IsSimplePolygon.jordan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.jordan

#check TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn
/-- info: 'TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn

#check EuclideanRips.proposition_6_2
/-- info: 'EuclideanRips.proposition_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.proposition_6_2

#check EuclideanRips.theorem_6_3
/-- info: 'EuclideanRips.theorem_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_6_3

#check EuclideanRips.theorem_IV
/-- info: 'EuclideanRips.theorem_IV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanRips.theorem_IV

#check EuclideanRips.Conjecture_7_1
#print EuclideanRips.Conjecture_7_1

#check EuclideanRips.Conjecture_7_2
#print EuclideanRips.Conjecture_7_2
