import TopComb.ShatterHelly.Main
import TopComb.ShatterHelly.TopManifold
import TopComb.ShatterHelly.TopClopen
import TopComb.ShatterHelly.TopBaseChange
import TopComb.ShatterHelly.ExConstant
import TopComb.ShatterHelly.ExFractional
import TopComb.ShatterHelly.ExGrowthMain
import TopComb.ShatterHelly.ExProjective
import TopComb.BoundaryMinor.Helly

/-! # Axiom audit for fractional Helly theorems over every field and with forbidden minors -/

/-- info:
  'TopComb.ShatterHelly.HellyData.strong_inequality'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.HellyData.strong_inequality

/-- info:
  'TopComb.ShatterHelly.strong_inequality'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.strong_inequality

/-- info:
  'TopComb.ShatterHelly.intersectingCount_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.intersectingCount_le

/-- info:
  'TopComb.ShatterHelly.fractional_helly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.fractional_helly

/-- info:
  'TopComb.ShatterHelly.fractional_helly_of_shatterFunction'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.fractional_helly_of_shatterFunction

/-- info:
  'TopComb.ShatterHelly.kalai_meshulam'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.kalai_meshulam

/-- info:
  'TopComb.ShatterHelly.fractional_helly_of_totalReducedBetti'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.fractional_helly_of_totalReducedBetti

/-- info:
  'TopComb.ShatterHelly.barany_kalai'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.barany_kalai

/-- info:
  'TopComb.ShatterHelly.isThin_normedSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.isThin_normedSpace

/-- info:
  'TopComb.ShatterHelly.isThin_of_chartedSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.isThin_of_chartedSpace

/-- info:
  'TopComb.ShatterHelly.isThin_of_manifoldWithBoundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.isThin_of_manifoldWithBoundary

/-- info:
  'TopComb.ShatterHelly.isThin_compl_of_manifoldWithBoundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.isThin_compl_of_manifoldWithBoundary

/-- info:
  'TopComb.ShatterHelly.betti_baseChange'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.betti_baseChange

/-- info:
  'TopComb.ShatterHelly.IsThin.baseChange'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.IsThin.baseChange

/-- info:
  'TopComb.ShatterHelly.cechExact_familyDiagram'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.cechExact_familyDiagram

/-- info:
  'TopComb.ShatterHelly.exists_stages'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_stages

/-- info:
  'TopComb.ShatterHelly.exists_hellyData'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_hellyData

/-- info:
  'TopComb.ShatterHelly.intersectingCount_le_of_manifold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.intersectingCount_le_of_manifold

/-- info:
  'TopComb.ShatterHelly.intersectingCount_le_of_metrizable_manifold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.intersectingCount_le_of_metrizable_manifold

/-- info:
  'TopComb.ShatterHelly.fractional_helly_of_manifold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.fractional_helly_of_manifold

/-- info:
  'TopComb.ShatterHelly.intersectingCount_le_of_chartedSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.intersectingCount_le_of_chartedSpace

/-- info:
  'TopComb.ShatterHelly.fractional_helly_of_chartedSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.fractional_helly_of_chartedSpace

/-- info:
  'TopComb.ShatterHelly.le_of_hasFractionalHellyConst_euclidean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.le_of_hasFractionalHellyConst_euclidean

/-- info:
  'TopComb.ShatterHelly.exists_weights_of_hasFractionalHellyConst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_weights_of_hasFractionalHellyConst

/-- info:
  'TopComb.ShatterHelly.exists_measure_of_hasFractionalHellyConst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_measure_of_hasFractionalHellyConst

/-- info:
  'TopComb.ShatterHelly.exists_weights_euclidean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_weights_euclidean

/-- info:
  'TopComb.ShatterHelly.exists_measure_euclidean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.exists_measure_euclidean

/-- info:
  'TopComb.ShatterHelly.betti_inter_le_growth'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.betti_inter_le_growth

/-- info:
  'TopComb.ShatterHelly.betti_inter_lt_growth'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.betti_inter_lt_growth

/-- info:
  'TopComb.ShatterHelly.betti_inter_le_growth_euclidean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.betti_inter_le_growth_euclidean

/-- info:
  'TopComb.ShatterHelly.projective_example'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShatterHelly.projective_example

/-- info:
  'TopComb.BoundaryMinor.nonzero_cycle_canonical_boundary_minor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.nonzero_cycle_canonical_boundary_minor

/-- info:
  'TopComb.BoundaryMinor.hereditary_hZero_of_forbidden'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.hereditary_hZero_of_forbidden

/-- info:
  'TopComb.BoundaryMinor.hereditary_hZero_of_forbidden_subcomplex'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.hereditary_hZero_of_forbidden_subcomplex

/-- info:
  'TopComb.BoundaryMinor.singular_homology_zero_of_forbidden'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.singular_homology_zero_of_forbidden

/-- info:
  'TopComb.BoundaryMinor.hereditary_hZero_over_extension'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.hereditary_hZero_over_extension

/-- info:
  'TopComb.BoundaryMinor.MinorMap.comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.MinorMap.comp

/-- info:
  'TopComb.BoundaryMinor.coordinateTotal_open_weight_acyclic_topological'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.coordinateTotal_open_weight_acyclic_topological

/-- info:
  'TopComb.BoundaryMinor.top_open_faces_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.top_open_faces_bound

/-- info:
  'TopComb.BoundaryMinor.top_open_fractionalHelly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.top_open_fractionalHelly

/-- info:
  'TopComb.BoundaryMinor.boundary_minor_fractionalHelly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.boundary_minor_fractionalHelly

/-- info:
  'TopComb.BoundaryMinor.forbidden_boundary_subcomplex_fractionalHelly_polynomial'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.forbidden_boundary_subcomplex_fractionalHelly_polynomial

/-- info:
  'TopComb.BoundaryMinor.forbidden_boundary_subcomplex_fractionalHelly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.forbidden_boundary_subcomplex_fractionalHelly

/-- info:
  'TopComb.BoundaryMinor.forbidden_source_dplus2_fractionalHelly'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryMinor.forbidden_source_dplus2_fractionalHelly
