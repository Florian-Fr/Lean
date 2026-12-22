import NerveArcs.Main
import NerveArcs.ClosedArcs
import NerveArcs.Examples
import NerveArcs.Connectivity
import NerveArcs.ClosedModel
import NerveArcs.Automorphisms
import NerveArcs.TrigPolynomials
import NerveArcs.CyclicPolytopes
import NerveArcs.CyclicBoundary
import NerveArcs.PolytopeEquivalence
import NerveArcs.EvenGenerators
import NerveArcs.HomologyAction
import NerveArcs.EvenBoundary
import NerveArcs.FundamentalCycle
import NerveArcs.OddDual
import NerveArcs.EvenIntersection
import NerveArcs.BoundaryManifold

/-! Public statements and exact transitive axiom guards. -/

#check NerveArcs.IsArc
#check NerveArcs.closedArc
#check NerveArcs.clockwiseIco
#check NerveArcs.clockwiseIoc
#check NerveArcs.ArcLE
#check NerveArcs.discreteInterval
#check NerveArcs.nerveModel
#check NerveArcs.cliqueModel
#check NerveArcs.cliqueOfNerve
#check NerveArcs.Dominated
#check NerveArcs.IsMinimal
#check NerveArcs.discreteNerve
#check NerveArcs.closedCechComplex
#check NerveArcs.closedRipsComplex
#check NerveArcs.HasArcHomotopyType
#check NerveArcs.circularComplete
#check NerveArcs.neighborhoodComplex

/-! ## Standard circular models -/

#check NerveArcs.theorem_2_2

/--
info: 'NerveArcs.theorem_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_2_2

#check NerveArcs.lemma_3_4

/--
info: 'NerveArcs.lemma_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_3_4

#check NerveArcs.lemma_3_4_stable

/--
info: 'NerveArcs.lemma_3_4_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_3_4_stable

#check NerveArcs.proposition_3_5

/--
info: 'NerveArcs.proposition_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_3_5

#check NerveArcs.proposition_3_5_stable

/--
info: 'NerveArcs.proposition_3_5_stable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_3_5_stable

#check NerveArcs.theorem_3_6_odd

/--
info: 'NerveArcs.theorem_3_6_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_3_6_odd

#check NerveArcs.theorem_3_6_even

/--
info: 'NerveArcs.theorem_3_6_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_3_6_even

#check NerveArcs.theorem_3_6_regimes

/--
info: 'NerveArcs.theorem_3_6_regimes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_3_6_regimes

#check NerveArcs.nerveModel_zero

/--
info: 'NerveArcs.nerveModel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_zero

#check NerveArcs.nerveModel_simplex

/--
info: 'NerveArcs.nerveModel_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_simplex

#check NerveArcs.nerveModel_boundary

/--
info: 'NerveArcs.nerveModel_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_boundary

#check NerveArcs.nerveModel_circle

/--
info: 'NerveArcs.nerveModel_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_circle

#check NerveArcs.theorem_8_2_odd

/--
info: 'NerveArcs.theorem_8_2_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_8_2_odd

#check NerveArcs.theorem_8_2_even

/--
info: 'NerveArcs.theorem_8_2_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_8_2_even

#check NerveArcs.theorem_8_5

/--
info: 'NerveArcs.theorem_8_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_8_5

#check NerveArcs.example_3_3

/--
info: 'NerveArcs.example_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_3_3

#check NerveArcs.example_8_3

/--
info: 'NerveArcs.example_8_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_8_3

/-! ## Metric identifications and inclusions -/

#check NerveArcs.equation_2_cech

/--
info: 'NerveArcs.equation_2_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.equation_2_cech

#check NerveArcs.equation_2_arcs

/--
info: 'NerveArcs.equation_2_arcs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.equation_2_arcs

#check NerveArcs.equation_3_rips

/--
info: 'NerveArcs.equation_3_rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.equation_3_rips

#check NerveArcs.equation_3_arcs

/--
info: 'NerveArcs.equation_3_arcs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.equation_3_arcs

#check NerveArcs.cliqueModel_simplex

/--
info: 'NerveArcs.cliqueModel_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.cliqueModel_simplex

#check NerveArcs.nerveModel_le_cliqueModel

/--
info: 'NerveArcs.nerveModel_le_cliqueModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_le_cliqueModel

#check NerveArcs.cliqueModel_le_nerveModel

/--
info: 'NerveArcs.cliqueModel_le_nerveModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.cliqueModel_le_nerveModel

#check NerveArcs.remark_8_6

/--
info: 'NerveArcs.remark_8_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_8_6

#check NerveArcs.closedBall_eq_image_Icc

/--
info: 'NerveArcs.closedBall_eq_image_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedBall_eq_image_Icc

#check NerveArcs.nerve_evenArc_eq_closedCech

/--
info: 'NerveArcs.nerve_evenArc_eq_closedCech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerve_evenArc_eq_closedCech

/-! ## Finite examples -/

#check NerveArcs.example_3_3_intersection

/--
info: 'NerveArcs.example_3_3_intersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_3_3_intersection

#check NerveArcs.mem_maximalCliqueFaces

/--
info: 'NerveArcs.mem_maximalCliqueFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.mem_maximalCliqueFaces

#check NerveArcs.example_8_3_tetrahedra

/--
info: 'NerveArcs.example_8_3_tetrahedra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_8_3_tetrahedra

#check NerveArcs.example_8_3_triangles

/--
info: 'NerveArcs.example_8_3_triangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_8_3_triangles

#check NerveArcs.example_8_3_maximal_faces

/--
info: 'NerveArcs.example_8_3_maximal_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_8_3_maximal_faces

#check NerveArcs.mem_maximalNerveFaces

/--
info: 'NerveArcs.mem_maximalNerveFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.mem_maximalNerveFaces

#check NerveArcs.example_3_3_maximal_faces

/--
info: 'NerveArcs.example_3_3_maximal_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.example_3_3_maximal_faces

/-! ## Circular complete graphs -/

#check NerveArcs.card_independent_le

/--
info: 'NerveArcs.card_independent_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.card_independent_le

#check NerveArcs.chromaticNumber_circularComplete

/--
info: 'NerveArcs.chromaticNumber_circularComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.chromaticNumber_circularComplete

#check NerveArcs.chromaticNumber_circularComplete_eq_ceil

/--
info: 'NerveArcs.chromaticNumber_circularComplete_eq_ceil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.chromaticNumber_circularComplete_eq_ceil

#check NerveArcs.chromaticNumber_circularComplete_ne_top

/--
info: 'NerveArcs.chromaticNumber_circularComplete_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.chromaticNumber_circularComplete_ne_top

#check NerveArcs.neighborhoodPre_circularComplete

/--
info: 'NerveArcs.neighborhoodPre_circularComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.neighborhoodPre_circularComplete

/-! ## Exact connectivity -/

#check NerveArcs.conn_sphere

/--
info: 'NerveArcs.conn_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.conn_sphere

#check NerveArcs.conn_sphereBouquet

/--
info: 'NerveArcs.conn_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.conn_sphereBouquet

#check NerveArcs.conn_nerve_odd

/--
info: 'NerveArcs.conn_nerve_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.conn_nerve_odd

#check NerveArcs.conn_nerve_even

/--
info: 'NerveArcs.conn_nerve_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.conn_nerve_even

#check NerveArcs.conn_neighborhood_circularComplete

/--
info: 'NerveArcs.conn_neighborhood_circularComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.conn_neighborhood_circularComplete

#check NerveArcs.corollary_4_2_ite

/--
info: 'NerveArcs.corollary_4_2_ite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.corollary_4_2_ite

#check NerveArcs.corollary_4_2

/--
info: 'NerveArcs.corollary_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.corollary_4_2

/-! ## Finite arc models -/

#check NerveArcs.exists_finite_witnesses

/--
info: 'NerveArcs.exists_finite_witnesses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_finite_witnesses

#check NerveArcs.IsArc.exists_cyclicInterval_trace

/--
info: 'NerveArcs.IsArc.exists_cyclicInterval_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.IsArc.exists_cyclicInterval_trace

#check NerveArcs.exists_discrete_model

/--
info: 'NerveArcs.exists_discrete_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_discrete_model

#check NerveArcs.exists_start_mem_intersection

/--
info: 'NerveArcs.exists_start_mem_intersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_start_mem_intersection

#check NerveArcs.exists_restricted_length

/--
info: 'NerveArcs.exists_restricted_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_restricted_length

#check NerveArcs.discreteNerve_id_eq

/--
info: 'NerveArcs.discreteNerve_id_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.discreteNerve_id_eq

#check NerveArcs.length_eq_of_minimal

/--
info: 'NerveArcs.length_eq_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.length_eq_of_minimal

#check NerveArcs.minimal_discreteNerve_card

/--
info: 'NerveArcs.minimal_discreteNerve_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.minimal_discreteNerve_card

#check NerveArcs.minimal_discreteNerve

/--
info: 'NerveArcs.minimal_discreteNerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.minimal_discreteNerve

/-! ## Closed arcs and domination criteria -/

#check NerveArcs.closedArc_self

/--
info: 'NerveArcs.closedArc_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedArc_self

#check NerveArcs.closedArc_eq_image

/--
info: 'NerveArcs.closedArc_eq_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedArc_eq_image

#check NerveArcs.isArc_closedArc

/--
info: 'NerveArcs.isArc_closedArc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isArc_closedArc

#check NerveArcs.exists_closedArc_start_mem_intersection

/--
info: 'NerveArcs.exists_closedArc_start_mem_intersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_closedArc_start_mem_intersection

#check NerveArcs.lemma_9_1_a

/--
info: 'NerveArcs.lemma_9_1_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_9_1_a

#check NerveArcs.lemma_9_1_b

/--
info: 'NerveArcs.lemma_9_1_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_9_1_b

#check NerveArcs.lemma_9_1_c

/--
info: 'NerveArcs.lemma_9_1_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_9_1_c

#check NerveArcs.lemma_9_1

/--
info: 'NerveArcs.lemma_9_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_9_1

/-! ## Circle metric families -/

#check NerveArcs.isArc_closedBall

/--
info: 'NerveArcs.isArc_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isArc_closedBall

#check NerveArcs.closedBall_inter_nonempty_iff_dist_le

/--
info: 'NerveArcs.closedBall_inter_nonempty_iff_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedBall_inter_nonempty_iff_dist_le

#check NerveArcs.closedRipsComplex_eq_clique_closedCech

/--
info: 'NerveArcs.closedRipsComplex_eq_clique_closedCech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedRipsComplex_eq_clique_closedCech

/-! ## Homotopy types -/

#check NerveArcs.nerveModel_contractible

/--
info: 'NerveArcs.nerveModel_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_contractible

#check NerveArcs.cliqueModel_contractible

/--
info: 'NerveArcs.cliqueModel_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.cliqueModel_contractible

#check NerveArcs.nerveModel_hasArcHomotopyType

/--
info: 'NerveArcs.nerveModel_hasArcHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.nerveModel_hasArcHomotopyType

#check NerveArcs.cliqueModel_hasArcHomotopyType

/--
info: 'NerveArcs.cliqueModel_hasArcHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.cliqueModel_hasArcHomotopyType

/-! ## Simultaneous reduction and realization -/

#check NerveArcs.lemma_9_3

/--
info: 'NerveArcs.lemma_9_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_9_3

#check NerveArcs.exists_minimal_subrestriction

/--
info: 'NerveArcs.exists_minimal_subrestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_minimal_subrestriction

#check NerveArcs.exists_minimal_restriction

/--
info: 'NerveArcs.exists_minimal_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_minimal_restriction

#check NerveArcs.simplicialEquivRealizationHomeomorph

/--
info: 'NerveArcs.simplicialEquivRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.simplicialEquivRealizationHomeomorph

#check NerveArcs.flagClosureEquiv

/--
info: 'NerveArcs.flagClosureEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.flagClosureEquiv

#check NerveArcs.restrictPolyHomeomorph

/--
info: 'NerveArcs.restrictPolyHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.restrictPolyHomeomorph

#check NerveArcs.exists_homotopyEquiv_restrictInclusion

/--
info: 'NerveArcs.exists_homotopyEquiv_restrictInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_homotopyEquiv_restrictInclusion

/-! ## Arbitrary circular-arc families -/

#check NerveArcs.proposition_9_2_card

/--
info: 'NerveArcs.proposition_9_2_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_9_2_card

#check NerveArcs.proposition_9_2

/--
info: 'NerveArcs.proposition_9_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_9_2

#check NerveArcs.theorem_9_7

/--
info: 'NerveArcs.theorem_9_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_9_7

#check NerveArcs.theorem_9_4

/--
info: 'NerveArcs.theorem_9_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_9_4

#check NerveArcs.theorem_9_4_types

/--
info: 'NerveArcs.theorem_9_4_types' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_9_4_types

#check NerveArcs.circle_metric_classification

/--
info: 'NerveArcs.circle_metric_classification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.circle_metric_classification

#check NerveArcs.corollary_9_6

/--
info: 'NerveArcs.corollary_9_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.corollary_9_6

/-! ## Closed models with distinct endpoints -/

#check NerveArcs.closedArcNerve_orderedGrid_eq

/--
info: 'NerveArcs.closedArcNerve_orderedGrid_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedArcNerve_orderedGrid_eq

#check NerveArcs.closedArcNerve_grid_eq

/--
info: 'NerveArcs.closedArcNerve_grid_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.closedArcNerve_grid_eq

#check NerveArcs.exists_distinct_discrete_endpoints

/--
info: 'NerveArcs.exists_distinct_discrete_endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_distinct_discrete_endpoints

#check NerveArcs.exists_closed_model_of_discrete

/--
info: 'NerveArcs.exists_closed_model_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_closed_model_of_discrete

#check NerveArcs.exists_closed_distinct_model

/--
info: 'NerveArcs.exists_closed_distinct_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_closed_distinct_model

/-! ## Cyclic polytopes -/

#check NerveArcs.cyclicPolytope

#check NerveArcs.theorem_5_2

/--
info: 'NerveArcs.theorem_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_5_2

#check NerveArcs.theorem_5_2_even

/--
info: 'NerveArcs.theorem_5_2_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_5_2_even

#check TopComb.Polytope.trigCyclicPts

#check NerveArcs.proposition_5_4

/--
info: 'NerveArcs.proposition_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_5_4

#check NerveArcs.trigCyclic_facet_iff

/--
info: 'NerveArcs.trigCyclic_facet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.trigCyclic_facet_iff

/-! ## Homogeneous trigonometric polynomials -/

#check TopComb.Circle.trigMomentCurve
#check TopComb.Circle.homTrigPoly

#check NerveArcs.theorem_5_6

/--
info: 'NerveArcs.theorem_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_5_6

#check NerveArcs.corollary_5_7

/--
info: 'NerveArcs.corollary_5_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.corollary_5_7

#check NerveArcs.theorem_5_12

/--
info: 'NerveArcs.theorem_5_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_5_12

/-! ## The cyclic polytope inside the circular nerve -/

#check NerveArcs.cyclicBoundary

#check NerveArcs.lemma_5_8

/--
info: 'NerveArcs.lemma_5_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_5_8

#check NerveArcs.polytopeMap

#check NerveArcs.polytopeMap_ne_zero

/--
info: 'NerveArcs.polytopeMap_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.polytopeMap_ne_zero

#check NerveArcs.mem_cyclicBoundary_iff_mem_boundaryCx

/--
info: 'NerveArcs.mem_cyclicBoundary_iff_mem_boundaryCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.mem_cyclicBoundary_iff_mem_boundaryCx

#check NerveArcs.theorem_5_9

/--
info: 'NerveArcs.theorem_5_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.theorem_5_9

#check NerveArcs.Conjecture_5_11

/-! ## Automorphisms of the circular nerves -/

#check NerveArcs.dihedralAut

#check NerveArcs.lemma_7_1

/--
info: 'NerveArcs.lemma_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_7_1

#check NerveArcs.lemma_7_1_eq

/--
info: 'NerveArcs.lemma_7_1_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.lemma_7_1_eq


#check NerveArcs.deltaList
#check NerveArcs.delta
#check NerveArcs.alphaCycle
#check NerveArcs.alphaClass
#check NerveArcs.IsBetaFace
#check NerveArcs.betaCochain
#check NerveArcs.dihedralRedHom
#check NerveArcs.dihedralRealization
#check NerveArcs.blockRot
#check NerveArcs.blockRefl

#check NerveArcs.erase_deltaSet_mem

/--
info: 'NerveArcs.erase_deltaSet_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.erase_deltaSet_mem

#check NerveArcs.isCocycle_betaCochain

/--
info: 'NerveArcs.isCocycle_betaCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isCocycle_betaCochain

#check NerveArcs.betaPair_eq

/--
info: 'NerveArcs.betaPair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.betaPair_eq

#check NerveArcs.alphaCycle_add

/--
info: 'NerveArcs.alphaCycle_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.alphaCycle_add

#check NerveArcs.proposition_6_1

/--
info: 'NerveArcs.proposition_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_6_1

#check NerveArcs.chainMap_neg_delta

/--
info: 'NerveArcs.chainMap_neg_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.chainMap_neg_delta

#check NerveArcs.proposition_7_2

/--
info: 'NerveArcs.proposition_7_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_7_2

#check NerveArcs.exists_homotopyEquiv_polytopeMapNZ_comp

/--
info: 'NerveArcs.exists_homotopyEquiv_polytopeMapNZ_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.exists_homotopyEquiv_polytopeMapNZ_comp

#check NerveArcs.proposition_7_3

/--
info: 'NerveArcs.proposition_7_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.proposition_7_3

#check NerveArcs.betaPair_zero

/--
info: 'NerveArcs.betaPair_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.betaPair_zero

#check NerveArcs.betaPair_neg_one

/--
info: 'NerveArcs.betaPair_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.betaPair_neg_one

#check NerveArcs.deltaSet_notMem

/--
info: 'NerveArcs.deltaSet_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.deltaSet_notMem

#check NerveArcs.alphaCycle_mem_of_regime

/--
info: 'NerveArcs.alphaCycle_mem_of_regime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.alphaCycle_mem_of_regime

#check NerveArcs.isEvenBlockSet_rot_delta

/--
info: 'NerveArcs.isEvenBlockSet_rot_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isEvenBlockSet_rot_delta

#check NerveArcs.remark_6_2

/--
info: 'NerveArcs.remark_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_6_2

#check NerveArcs.blockSet
#check NerveArcs.fundCycle
#check NerveArcs.IsAdmissibleSeq
#check NerveArcs.IsAdmissible
#check NerveArcs.oddBeta
#check NerveArcs.oddDeltaSet
#check NerveArcs.fundClass
#check NerveArcs.boundaryComplex
#check NerveArcs.interComplex
#check NerveArcs.unionComplex

#check NerveArcs.blockSet_injective

/--
info: 'NerveArcs.blockSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.blockSet_injective

#check NerveArcs.bd_fundCycle

/--
info: 'NerveArcs.bd_fundCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.bd_fundCycle

#check NerveArcs.fundCycle_apply_of_isEvenBlockSet

/--
info: 'NerveArcs.fundCycle_apply_of_isEvenBlockSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.fundCycle_apply_of_isEvenBlockSet

#check NerveArcs.fundCycle_apply_of_not

/--
info: 'NerveArcs.fundCycle_apply_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.fundCycle_apply_of_not

#check NerveArcs.fundCycle_mem_cycles

/--
info: 'NerveArcs.fundCycle_mem_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.fundCycle_mem_cycles

#check NerveArcs.sum_skip_eq_zero

/--
info: 'NerveArcs.sum_skip_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.sum_skip_eq_zero

#check NerveArcs.isCocycle_oddBeta

/--
info: 'NerveArcs.isCocycle_oddBeta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isCocycle_oddBeta

#check NerveArcs.isAdmissible_oddDeltaSet

/--
info: 'NerveArcs.isAdmissible_oddDeltaSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isAdmissible_oddDeltaSet

#check NerveArcs.isEvenBlockSet_oddDeltaSet

/--
info: 'NerveArcs.isEvenBlockSet_oddDeltaSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isEvenBlockSet_oddDeltaSet

#check NerveArcs.eq_oddDeltaSet_of_isAdmissible

/--
info: 'NerveArcs.eq_oddDeltaSet_of_isAdmissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.eq_oddDeltaSet_of_isAdmissible

#check NerveArcs.remark_5_10_facet

/--
info: 'NerveArcs.remark_5_10_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_5_10_facet

#check NerveArcs.pair_oddBeta_fundCycle

/--
info: 'NerveArcs.pair_oddBeta_fundCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.pair_oddBeta_fundCycle

#check NerveArcs.remark_5_10

/--
info: 'NerveArcs.remark_5_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_5_10

#check NerveArcs.subsingleton_redHom_inter_lt

/--
info: 'NerveArcs.subsingleton_redHom_inter_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.subsingleton_redHom_inter_lt

#check NerveArcs.subsingleton_redHom_inter_top

/--
info: 'NerveArcs.subsingleton_redHom_inter_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.subsingleton_redHom_inter_top

#check NerveArcs.subsingleton_redHom_inter_ge

/--
info: 'NerveArcs.subsingleton_redHom_inter_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.subsingleton_redHom_inter_ge

#check NerveArcs.bijective_redHomInclusion_two_mul

/--
info: 'NerveArcs.bijective_redHomInclusion_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.bijective_redHomInclusion_two_mul

#check NerveArcs.bijective_redHomInclusion

/--
info: 'NerveArcs.bijective_redHomInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.bijective_redHomInclusion

#check NerveArcs.inclusionHomotopyEquiv_inter

/--
info: 'NerveArcs.inclusionHomotopyEquiv_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.inclusionHomotopyEquiv_inter

#check NerveArcs.remark_6_2_mayerVietoris

/--
info: 'NerveArcs.remark_6_2_mayerVietoris' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_6_2_mayerVietoris

#check NerveArcs.remark_6_2_homotopy

/--
info: 'NerveArcs.remark_6_2_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_6_2_homotopy

#check NerveArcs.pureBoundary
#check NerveArcs.bdFacet
#check NerveArcs.TwistedSphereProduct
#check NerveArcs.twistedCover

#check NerveArcs.isPure_nervePre

/--
info: 'NerveArcs.isPure_nervePre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.isPure_nervePre

#check NerveArcs.maximal_nervePre_iff

/--
info: 'NerveArcs.maximal_nervePre_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.maximal_nervePre_iff

#check NerveArcs.mem_pureBoundary_nervePre_iff

/--
info: 'NerveArcs.mem_pureBoundary_nervePre_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.mem_pureBoundary_nervePre_iff

#check NerveArcs.twistedCover_mem

/--
info: 'NerveArcs.twistedCover_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.twistedCover_mem

#check NerveArcs.twistedCover_surjective

/--
info: 'NerveArcs.twistedCover_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.twistedCover_surjective

#check NerveArcs.twistedCover_eq_iff

/--
info: 'NerveArcs.twistedCover_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.twistedCover_eq_iff

#check NerveArcs.remark_3_7

/--
info: 'NerveArcs.remark_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NerveArcs.remark_3_7
