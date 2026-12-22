module

import TopComb.MassPartition.OrthantMarginal
import TopComb.MassPartition.DimensionDrop
import TopComb.Convex.Expectation
import TopComb.FairDivision.WeakKKM
import TopComb.Kneser.ColorfulParts
import TopComb.MassPartition.Atomic
import TopComb.MetricThickening.LipschitzBarycenter
import TopComb.MetricThickening.Reach
import TopComb.MetricThickening.ReachNormal
import TopComb.MetricThickening.ReachVariance
import TopComb.Nerve.Dowker
import TopComb.Index.Hyperoctahedral.Homotopy
import TopComb.BurnsideRing.Connected
import TopComb.BurnsideRing.RationalIdempotents
import TopComb.Cech.PeriodicHomeomorphism
import TopComb.Cohomology.DeRham.Periods
import TopComb.Cohomology.Grassmann.HeightBounds
import TopComb.Adams.MatrixPencil
import TopComb.Adams.ComplexCliffordPencil
import TopComb.Adams.ComplexHopf
import TopComb.Adams.ProjectiveRestriction
import TopComb.Adams.ProjectiveCell
import TopComb.Cohomology.Grassmann.MaximalPower
import TopComb.Cohomology.Grassmann.CategoricalCover
import TopComb.Convex.HellyBounded
import TopComb.Convex.MinimaxDeterminant
import TopComb.Convex.StrictKirchberger
import TopComb.Convex.UniformApproximation
import TopComb.FairDivision.ConsensusHalving
import TopComb.FairDivision.Multilabeled
import TopComb.Index.SeparatedRanks
import TopComb.Index.OrbitCoincidence
import TopComb.MetricThickening.PowerDiameter
import TopComb.Nerve.CoverMorphism
import TopComb.Nerve.FacetNerve
import TopComb.Nerve.StrongCore
import TopComb.Dimension.FreeSphereMaps
import TopComb.Index.Hyperoctahedral.ExistsZero
import TopComb.Manifold.CompactCircle
import TopComb.Manifold.StrongWhitney.CompactWhitney
import TopComb.MassPartition.DihedralPowers
import TopComb.MassPartition.ThirdBisector
import TopComb.Riemannian.Jung.PlanarJung
import TopComb.BurnsideRing.MarkExpansion
import TopComb.MetricThickening.ReachBall

/-! Axiom audit for results from the literature. -/

#check TopComb.Adams.pencil_injective
/--
info: 'TopComb.Adams.pencil_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.pencil_injective

#check TopComb.Adams.hasComplexPencil_iff_subspace
/--
info: 'TopComb.Adams.hasComplexPencil_iff_subspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.hasComplexPencil_iff_subspace

#check TopComb.Adams.HasComplexPencil.restrict
/--
info: 'TopComb.Adams.HasComplexPencil.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.restrict

#check TopComb.Adams.HasComplexPencil.oddGL
/--
info: 'TopComb.Adams.HasComplexPencil.oddGL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.oddGL

#check TopComb.Adams.HasComplexPencil.two_pow_dvd
/--
info: 'TopComb.Adams.HasComplexPencil.two_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.two_pow_dvd

#check TopComb.Adams.HasComplexPencil.dim_le
/--
info: 'TopComb.Adams.HasComplexPencil.dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.dim_le

#check TopComb.Adams.HasComplexPencil.dim_le_of_even
/--
info: 'TopComb.Adams.HasComplexPencil.dim_le_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.dim_le_of_even

#check TopComb.Adams.HasComplexPencil.dim_le_two_of_odd_size
/--
info: 'TopComb.Adams.HasComplexPencil.dim_le_two_of_odd_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.dim_le_two_of_odd_size

#check TopComb.Adams.ComplexPencil.double_add
/--
info: 'TopComb.Adams.ComplexPencil.double_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.double_add

#check TopComb.Adams.ComplexPencil.double_smul
/--
info: 'TopComb.Adams.ComplexPencil.double_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.double_smul

#check TopComb.Adams.ComplexPencil.double_products
/--
info: 'TopComb.Adams.ComplexPencil.double_products' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.double_products

#check TopComb.Adams.ComplexPencil.HasScalarProducts.step
/--
info: 'TopComb.Adams.ComplexPencil.HasScalarProducts.step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.HasScalarProducts.step

#check TopComb.Adams.ComplexPencil.hasScalarProducts_two_pow
/--
info: 'TopComb.Adams.ComplexPencil.hasScalarProducts_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.hasScalarProducts_two_pow

#check TopComb.Adams.ComplexPencil.HasScalarProducts.hasComplexPencil
/--
info: 'TopComb.Adams.ComplexPencil.HasScalarProducts.hasComplexPencil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.ComplexPencil.HasScalarProducts.hasComplexPencil

#check TopComb.Adams.HasComplexPencil.multiple
/--
info: 'TopComb.Adams.HasComplexPencil.multiple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.HasComplexPencil.multiple

#check TopComb.Adams.hasComplexPencil_factorization
/--
info: 'TopComb.Adams.hasComplexPencil_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.hasComplexPencil_factorization

#check TopComb.Adams.hasComplexPencil_iff_of_even
/--
info: 'TopComb.Adams.hasComplexPencil_iff_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.hasComplexPencil_iff_of_even

#check TopComb.Adams.hasComplexPencil_iff_of_odd_size
/--
info: 'TopComb.Adams.hasComplexPencil_iff_of_odd_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.hasComplexPencil_iff_of_odd_size

#check TopComb.Adams.even_dim_nonsingular_subspace_iff
/--
info: 'TopComb.Adams.even_dim_nonsingular_subspace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.even_dim_nonsingular_subspace_iff

#check TopComb.Adams.odd_size_nonsingular_subspace_iff
/--
info: 'TopComb.Adams.odd_size_nonsingular_subspace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.odd_size_nonsingular_subspace_iff

#check TopComb.Adams.OddGL.lt_of_disjointBits
/--
info: 'TopComb.Adams.OddGL.lt_of_disjointBits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.lt_of_disjointBits

#check TopComb.Adams.OddGL.lt_two_pow_factorization
/--
info: 'TopComb.Adams.OddGL.lt_two_pow_factorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.lt_two_pow_factorization

#check TopComb.Adams.hasComplexPencil_iff_of_four_not_dvd
/--
info: 'TopComb.Adams.hasComplexPencil_iff_of_four_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.hasComplexPencil_iff_of_four_not_dvd

#check TopComb.Adams.four_not_dvd_nonsingular_subspace_iff
/--
info: 'TopComb.Adams.four_not_dvd_nonsingular_subspace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.four_not_dvd_nonsingular_subspace_iff

#check TopComb.KTheory.oddProjectivization_mk
/--
info: 'TopComb.KTheory.oddProjectivization_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.oddProjectivization_mk

#check TopComb.KTheory.pull_oddProjectivization_rpLineC
/--
info: 'TopComb.KTheory.pull_oddProjectivization_rpLineC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_oddProjectivization_rpLineC

#check TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd_of_le
/--
info: 'TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd_of_le

#check TopComb.KTheory.addOrderOf_rpLineC_sub_one_even_cases
/--
info: 'TopComb.KTheory.addOrderOf_rpLineC_sub_one_even_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_rpLineC_sub_one_even_cases

#check TopComb.Adams.OddGL.nonzero_class_killed_by_restriction
/--
info: 'TopComb.Adams.OddGL.nonzero_class_killed_by_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.nonzero_class_killed_by_restriction

#check TopComb.KTheory.KRel.pull_injective_of_quotient
/--
info: 'TopComb.KTheory.KRel.pull_injective_of_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.pull_injective_of_quotient

#check TopComb.KTheory.equator_odd
/--
info: 'TopComb.KTheory.equator_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.equator_odd

#check TopComb.KTheory.rpHyperplane_injective
/--
info: 'TopComb.KTheory.rpHyperplane_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rpHyperplane_injective

#check TopComb.KTheory.exists_reduced_sphere_class_of_rp_kernel
/--
info: 'TopComb.KTheory.exists_reduced_sphere_class_of_rp_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_reduced_sphere_class_of_rp_kernel

#check TopComb.Adams.OddGL.dvd_or_reduced_sphere_class
/--
info: 'TopComb.Adams.OddGL.dvd_or_reduced_sphere_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.dvd_or_reduced_sphere_class

#check TopComb.Geometry.dimension_le_stongHeight_iff
/--
info: 'TopComb.Geometry.dimension_le_stongHeight_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.dimension_le_stongHeight_iff

#check TopComb.Geometry.orientation_top_power_ne_zero_iff
/--
info: 'TopComb.Geometry.orientation_top_power_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.orientation_top_power_ne_zero_iff

#check TopComb.Height.power_isPositiveDegreeCupProduct
/--
info: 'TopComb.Height.power_isPositiveDegreeCupProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.power_isPositiveDegreeCupProduct

#check TopComb.Height.le_lsCupLength_of_mono_ne_zero
/--
info: 'TopComb.Height.le_lsCupLength_of_mono_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.le_lsCupLength_of_mono_ne_zero

#check TopComb.Height.mono_eq_zero_of_categoricalCover
/--
info: 'TopComb.Height.mono_eq_zero_of_categoricalCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.mono_eq_zero_of_categoricalCover

#check TopComb.Geometry.stongHeight_le_lsCupLength
/--
info: 'TopComb.Geometry.stongHeight_le_lsCupLength' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.stongHeight_le_lsCupLength

#check TopComb.Geometry.stongHeight_le_normalizedLSCategory
/--
info: 'TopComb.Geometry.stongHeight_le_normalizedLSCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.stongHeight_le_normalizedLSCategory

#check TopComb.Geometry.dimension_le_normalizedLSCategory
/--
info: 'TopComb.Geometry.dimension_le_normalizedLSCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.dimension_le_normalizedLSCategory

#check TopComb.Geometry.stongHeight_lt_categoricalCover_size
/--
info: 'TopComb.Geometry.stongHeight_lt_categoricalCover_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.stongHeight_lt_categoricalCover_size

#check TopComb.Geometry.dimension_lt_categoricalCover_size
/--
info: 'TopComb.Geometry.dimension_lt_categoricalCover_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.dimension_lt_categoricalCover_size

#check TopComb.helly_of_bounded_finset
/--
info: 'TopComb.helly_of_bounded_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.helly_of_bounded_finset

#check TopComb.helly_of_bounded_finset_exact
/--
info: 'TopComb.helly_of_bounded_finset_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.helly_of_bounded_finset_exact

#check TopComb.evalCoefficients_apply
/--
info: 'TopComb.evalCoefficients_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evalCoefficients_apply

#check TopComb.evalCoefficients_of_poly
/--
info: 'TopComb.evalCoefficients_of_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evalCoefficients_of_poly

#check TopComb.polynomial_vertical_intervals
/--
info: 'TopComb.polynomial_vertical_intervals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polynomial_vertical_intervals

#check TopComb.Minimax.denominator_pos
/--
info: 'TopComb.Minimax.denominator_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.denominator_pos

#check TopComb.Minimax.augmented_eval_eq_zero
/--
info: 'TopComb.Minimax.augmented_eval_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.augmented_eval_eq_zero

#check TopComb.Minimax.localError_le
/--
info: 'TopComb.Minimax.localError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.localError_le

#check TopComb.Minimax.exists_local_minimizer
/--
info: 'TopComb.Minimax.exists_local_minimizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.exists_local_minimizer

#check TopComb.Minimax.localError_isLeast
/--
info: 'TopComb.Minimax.localError_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.localError_isLeast

#check TopComb.strict_kirchberger
/--
info: 'TopComb.strict_kirchberger' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strict_kirchberger

#check TopComb.strict_kirchberger_exact
/--
info: 'TopComb.strict_kirchberger_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strict_kirchberger_exact

#check TopComb.Minimax.localErrors_nonempty
/--
info: 'TopComb.Minimax.localErrors_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.localErrors_nonempty

#check TopComb.Minimax.exists_approximation_iff
/--
info: 'TopComb.Minimax.exists_approximation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.exists_approximation_iff

#check TopComb.Minimax.isLeast_approximation
/--
info: 'TopComb.Minimax.isLeast_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.isLeast_approximation

#check TopComb.Minimax.rademacher_schoenberg_theorem_4
/--
info: 'TopComb.Minimax.rademacher_schoenberg_theorem_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Minimax.rademacher_schoenberg_theorem_4

#check TopComb.FairDivision.ContinuousValuation.congr
/--
info: 'TopComb.FairDivision.ContinuousValuation.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.ContinuousValuation.congr

#check TopComb.FairDivision.continuousValuation_of_symmDiff
/--
info: 'TopComb.FairDivision.continuousValuation_of_symmDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.continuousValuation_of_symmDiff

#check TopComb.FairDivision.continuousValuation_measure
/--
info: 'TopComb.FairDivision.continuousValuation_measure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.continuousValuation_measure

#check TopComb.FairDivision.ContinuousValuation.comp
/--
info: 'TopComb.FairDivision.ContinuousValuation.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.ContinuousValuation.comp

#check TopComb.FairDivision.Halving.poly_ne_zero
/--
info: 'TopComb.FairDivision.Halving.poly_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.Halving.poly_ne_zero

#check TopComb.FairDivision.Halving.poly_natDegree_le
/--
info: 'TopComb.FairDivision.Halving.poly_natDegree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.Halving.poly_natDegree_le

#check TopComb.FairDivision.Halving.poly_neg
/--
info: 'TopComb.FairDivision.Halving.poly_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.Halving.poly_neg

#check TopComb.FairDivision.Halving.measurableSet_cutPortion
/--
info: 'TopComb.FairDivision.Halving.measurableSet_cutPortion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.Halving.measurableSet_cutPortion

#check TopComb.FairDivision.consensus_halving
/--
info: 'TopComb.FairDivision.consensus_halving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.consensus_halving

#check TopComb.FairDivision.consensus_halving_measures
/--
info: 'TopComb.FairDivision.consensus_halving_measures' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.consensus_halving_measures

#check TopComb.FairDivision.exists_label_transport
/--
info: 'TopComb.FairDivision.exists_label_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_label_transport

#check TopComb.FairDivision.multilabeled_sperner_rows
/--
info: 'TopComb.FairDivision.multilabeled_sperner_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.multilabeled_sperner_rows

#check TopComb.FairDivision.multilabeled_sperner_columns
/--
info: 'TopComb.FairDivision.multilabeled_sperner_columns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.multilabeled_sperner_columns

#check TopComb.GroupGenus.exists_openSlice_of_separated
/--
info: 'TopComb.GroupGenus.exists_openSlice_of_separated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.exists_openSlice_of_separated

#check TopComb.GroupGenus.genusLE_of_separatedRanks
/--
info: 'TopComb.GroupGenus.genusLE_of_separatedRanks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_of_separatedRanks

#check TopComb.OrbitCoincidence.smul_apply
/--
info: 'TopComb.OrbitCoincidence.smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.smul_apply

#check TopComb.OrbitCoincidence.rank_le
/--
info: 'TopComb.OrbitCoincidence.rank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.rank_le

#check TopComb.OrbitCoincidence.rank_smul
/--
info: 'TopComb.OrbitCoincidence.rank_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.rank_smul

#check TopComb.OrbitCoincidence.exists_first
/--
info: 'TopComb.OrbitCoincidence.exists_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.exists_first

#check TopComb.OrbitCoincidence.first_le
/--
info: 'TopComb.OrbitCoincidence.first_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.first_le

#check TopComb.OrbitCoincidence.first_smul
/--
info: 'TopComb.OrbitCoincidence.first_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.first_smul

#check TopComb.OrbitCoincidence.eventually_initial
/--
info: 'TopComb.OrbitCoincidence.eventually_initial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.eventually_initial

#check TopComb.OrbitCoincidence.eventually_first
/--
info: 'TopComb.OrbitCoincidence.eventually_first' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.eventually_first

#check TopComb.OrbitCoincidence.genusLE_configuration
/--
info: 'TopComb.OrbitCoincidence.genusLE_configuration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.genusLE_configuration

#check TopComb.OrbitCoincidence.gIndex_configuration_le
/--
info: 'TopComb.OrbitCoincidence.gIndex_configuration_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.gIndex_configuration_le

#check TopComb.OrbitCoincidence.exists_coincidence
/--
info: 'TopComb.OrbitCoincidence.exists_coincidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.exists_coincidence

#check TopComb.OrbitCoincidence.cohen_connett_theorem_1
/--
info: 'TopComb.OrbitCoincidence.cohen_connett_theorem_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitCoincidence.cohen_connett_theorem_1

#check TopComb.FiniteProbability.powerDiameter_nonneg
/--
info: 'TopComb.FiniteProbability.powerDiameter_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_nonneg

#check TopComb.FiniteProbability.powerDiameter_two_atoms
/--
info: 'TopComb.FiniteProbability.powerDiameter_two_atoms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_two_atoms

#check TopComb.FiniteProbability.powerDiameter_dirac
/--
info: 'TopComb.FiniteProbability.powerDiameter_dirac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_dirac

#check TopComb.FiniteProbability.powerDiameter_map_of_isometry
/--
info: 'TopComb.FiniteProbability.powerDiameter_map_of_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_map_of_isometry

#check TopComb.FiniteProbability.powerDiameter_map_const
/--
info: 'TopComb.FiniteProbability.powerDiameter_map_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_map_const

#check TopComb.FiniteProbability.powerDiameter_le_of_coupling
/--
info: 'TopComb.FiniteProbability.powerDiameter_le_of_coupling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_le_of_coupling

#check TopComb.FiniteProbability.powerDiameter_map_le
/--
info: 'TopComb.FiniteProbability.powerDiameter_map_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_map_le

#check TopComb.FiniteProbability.powerDiameter_mix_map_le
/--
info: 'TopComb.FiniteProbability.powerDiameter_mix_map_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.powerDiameter_mix_map_le

#check TopComb.Nerve.CoverMorphism.mem_image_inter
/--
info: 'TopComb.Nerve.CoverMorphism.mem_image_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.mem_image_inter

#check TopComb.Nerve.CoverMorphism.onNerve_apply
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_apply

#check TopComb.Nerve.CoverMorphism.onNerve_support
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_support

#check TopComb.Nerve.CoverMorphism.onNerve_eq_vertex
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_eq_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_eq_vertex

#check TopComb.Nerve.CoverMorphism.onNerve_identity
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_identity

#check TopComb.Nerve.CoverMorphism.onNerve_comp
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_comp

#check TopComb.Nerve.CoverMorphism.contiguous_of_base_eq
/--
info: 'TopComb.Nerve.CoverMorphism.contiguous_of_base_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.contiguous_of_base_eq

#check TopComb.Nerve.CoverMorphism.onNerve_homotopic
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_homotopic

#check TopComb.Nerve.CoverMorphism.projSpace_comp
/--
info: 'TopComb.Nerve.CoverMorphism.projSpace_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.projSpace_comp

#check TopComb.Nerve.CoverMorphism.projRealization_comp
/--
info: 'TopComb.Nerve.CoverMorphism.projRealization_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.projRealization_comp

#check TopComb.Nerve.CoverMorphism.onColimit_identity
/--
info: 'TopComb.Nerve.CoverMorphism.onColimit_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onColimit_identity

#check TopComb.Nerve.CoverMorphism.onColimit_comp
/--
info: 'TopComb.Nerve.CoverMorphism.onColimit_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onColimit_comp

#check TopComb.Nerve.CoverMorphism.onNerve_homotopyEquiv_iff
/--
info: 'TopComb.Nerve.CoverMorphism.onNerve_homotopyEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.onNerve_homotopyEquiv_iff

#check TopComb.Nerve.CoverMorphism.refinement_homotopyEquiv
/--
info: 'TopComb.Nerve.CoverMorphism.refinement_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.CoverMorphism.refinement_homotopyEquiv

#check TopComb.FacetNerve.extend_to_facet
/--
info: 'TopComb.FacetNerve.extend_to_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.extend_to_facet

#check TopComb.FacetNerve.mem_nerve
/--
info: 'TopComb.FacetNerve.mem_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_nerve

#check TopComb.FacetNerve.mem_family_iff
/--
info: 'TopComb.FacetNerve.mem_family_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_family_iff

#check TopComb.FacetNerve.rep_injective
/--
info: 'TopComb.FacetNerve.rep_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.rep_injective

#check TopComb.FacetNerve.mem_incidence
/--
info: 'TopComb.FacetNerve.mem_incidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_incidence

#check TopComb.FacetNerve.incidence_mem
/--
info: 'TopComb.FacetNerve.incidence_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.incidence_mem

#check TopComb.FacetNerve.mem_extend
/--
info: 'TopComb.FacetNerve.mem_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_extend

#check TopComb.FacetNerve.extend_rep
/--
info: 'TopComb.FacetNerve.extend_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.extend_rep

#check TopComb.FacetNerve.mem_double_iff
/--
info: 'TopComb.FacetNerve.mem_double_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_double_iff

#check TopComb.FacetNerve.retraction_embedding
/--
info: 'TopComb.FacetNerve.retraction_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.retraction_embedding

#check TopComb.FacetNerve.embedding_retraction_contiguous
/--
info: 'TopComb.FacetNerve.embedding_retraction_contiguous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.embedding_retraction_contiguous

#check TopComb.FacetNerve.sameStrongHomotopyType_double
/--
info: 'TopComb.FacetNerve.sameStrongHomotopyType_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.sameStrongHomotopyType_double

#check TopComb.FacetNerve.collapsesTo_of_strongCollapse
/--
info: 'TopComb.FacetNerve.collapsesTo_of_strongCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.collapsesTo_of_strongCollapse

#check TopComb.FacetNerve.mem_away
/--
info: 'TopComb.FacetNerve.mem_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.mem_away

#check TopComb.FacetNerve.deletes_away_insert
/--
info: 'TopComb.FacetNerve.deletes_away_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.deletes_away_insert

#check TopComb.FacetNerve.strongCollapse_away
/--
info: 'TopComb.FacetNerve.strongCollapse_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.strongCollapse_away

#check TopComb.FacetNerve.map_rep_eq_away
/--
info: 'TopComb.FacetNerve.map_rep_eq_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.map_rep_eq_away

#check TopComb.FacetNerve.strongCollapse_double
/--
info: 'TopComb.FacetNerve.strongCollapse_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.strongCollapse_double

#check TopComb.FacetNerve.collapsesTo_double
/--
info: 'TopComb.FacetNerve.collapsesTo_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.collapsesTo_double

#check TopComb.FacetNerve.Deletes.sameStrongHomotopyType
/--
info: 'TopComb.FacetNerve.Deletes.sameStrongHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Deletes.sameStrongHomotopyType

#check TopComb.FacetNerve.strong_type_of_strongCollapse
/--
info: 'TopComb.FacetNerve.strong_type_of_strongCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.strong_type_of_strongCollapse

#check TopComb.FacetNerve.Deletes.map
/--
info: 'TopComb.FacetNerve.Deletes.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Deletes.map

#check TopComb.FacetNerve.strongCollapse_map
/--
info: 'TopComb.FacetNerve.strongCollapse_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.strongCollapse_map

#check TopComb.FacetNerve.fixed_of_contiguous
/--
info: 'TopComb.FacetNerve.fixed_of_contiguous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.fixed_of_contiguous

#check TopComb.FacetNerve.fixed_of_sameContiguityClass
/--
info: 'TopComb.FacetNerve.fixed_of_sameContiguityClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.fixed_of_sameContiguityClass

#check TopComb.FacetNerve.isomorphism_of_minimal
/--
info: 'TopComb.FacetNerve.isomorphism_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.isomorphism_of_minimal

#check TopComb.FacetNerve.card_one_of_minimal
/--
info: 'TopComb.FacetNerve.card_one_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.card_one_of_minimal

#check TopComb.FacetNerve.stronglyCollapsible_of_card_one
/--
info: 'TopComb.FacetNerve.stronglyCollapsible_of_card_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.stronglyCollapsible_of_card_one

#check TopComb.FacetNerve.minimal_iff_rep_surjective
/--
info: 'TopComb.FacetNerve.minimal_iff_rep_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.minimal_iff_rep_surjective

#check TopComb.FacetNerve.minimal_iff_card_double
/--
info: 'TopComb.FacetNerve.minimal_iff_card_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.minimal_iff_card_double

#check TopComb.FacetNerve.minimal_iff_double_iso
/--
info: 'TopComb.FacetNerve.minimal_iff_double_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.minimal_iff_double_iso

#check TopComb.FacetNerve.facet_card_one
/--
info: 'TopComb.FacetNerve.facet_card_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.facet_card_one

#check TopComb.FacetNerve.Complex.sameStrongHomotopyType_step_step
/--
info: 'TopComb.FacetNerve.Complex.sameStrongHomotopyType_step_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.sameStrongHomotopyType_step_step

#check TopComb.FacetNerve.Complex.strongCollapse_step_step
/--
info: 'TopComb.FacetNerve.Complex.strongCollapse_step_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.strongCollapse_step_step

#check TopComb.FacetNerve.Complex.lift_core
/--
info: 'TopComb.FacetNerve.Complex.lift_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.lift_core

#check TopComb.FacetNerve.Complex.card_step_step_lt
/--
info: 'TopComb.FacetNerve.Complex.card_step_step_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.card_step_step_lt

#check TopComb.FacetNerve.Complex.exists_even_iterate_core
/--
info: 'TopComb.FacetNerve.Complex.exists_even_iterate_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.exists_even_iterate_core

#check TopComb.FacetNerve.Complex.exists_positive_iterate_core
/--
info: 'TopComb.FacetNerve.Complex.exists_positive_iterate_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.exists_positive_iterate_core

#check TopComb.FacetNerve.Complex.sameStrongHomotopyType_even
/--
info: 'TopComb.FacetNerve.Complex.sameStrongHomotopyType_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.sameStrongHomotopyType_even

#check TopComb.FacetNerve.Complex.stronglyCollapsible_of_iterate_point
/--
info: 'TopComb.FacetNerve.Complex.stronglyCollapsible_of_iterate_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.stronglyCollapsible_of_iterate_point

#check TopComb.FacetNerve.Complex.stronglyCollapsible_iff_iterate_point
/--
info: 'TopComb.FacetNerve.Complex.stronglyCollapsible_iff_iterate_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.Complex.stronglyCollapsible_iff_iterate_point

#check TopComb.Hyperoctahedral.joinHom_ne_zero_of_nonfree_of_endpoint
/--
info: 'TopComb.Hyperoctahedral.joinHom_ne_zero_of_nonfree_of_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinHom_ne_zero_of_nonfree_of_endpoint

#check TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree
/--
info: 'TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.joinHom_ne_zero_of_mem_joinNonFree

#check TopComb.BurnsideRing.isSolvable_iff_connected_spectrum
/--
info: 'TopComb.BurnsideRing.isSolvable_iff_connected_spectrum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isSolvable_iff_connected_spectrum

#check TopComb.BurnsideRing.isSemisimpleRing_rationalBurnside
/--
info: 'TopComb.BurnsideRing.isSemisimpleRing_rationalBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isSemisimpleRing_rationalBurnside

#check TopComb.BurnsideRing.rationalGhost_idempotent
/--
info: 'TopComb.BurnsideRing.rationalGhost_idempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalGhost_idempotent

#check TopComb.BurnsideRing.rationalMark_idempotent
/--
info: 'TopComb.BurnsideRing.rationalMark_idempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalMark_idempotent

#check TopComb.BurnsideRing.rationalIdempotent_orthogonal
/--
info: 'TopComb.BurnsideRing.rationalIdempotent_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalIdempotent_orthogonal

#check TopComb.BurnsideRing.sum_rationalIdempotent
/--
info: 'TopComb.BurnsideRing.sum_rationalIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_rationalIdempotent

#check TopComb.BurnsideRing.rationalIdempotent_primitive
/--
info: 'TopComb.BurnsideRing.rationalIdempotent_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalIdempotent_primitive

#check TopComb.BurnsideRing.rational_primitive_iff
/--
info: 'TopComb.BurnsideRing.rational_primitive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rational_primitive_iff

#check TopComb.Cech.periodicAction
/--
info: 'TopComb.Cech.periodicAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodicAction

#check TopComb.Cech.periodic_fixed_isNowhereDense
/--
info: 'TopComb.Cech.periodic_fixed_isNowhereDense' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_fixed_isNowhereDense

#check TopComb.Cech.periodic_orbit_diameter
/--
info: 'TopComb.Cech.periodic_orbit_diameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_orbit_diameter

#check TopComb.Cech.periodic_orbit_diameter_unbounded
/--
info: 'TopComb.Cech.periodic_orbit_diameter_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_orbit_diameter_unbounded

#check TopComb.Geometry.DeRham.real_injective
/--
info: 'TopComb.Geometry.DeRham.real_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.real_injective

#check TopComb.Geometry.DeRham.evaluation_on_cycles
/--
info: 'TopComb.Geometry.DeRham.evaluation_on_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.evaluation_on_cycles

#check TopComb.Geometry.DeRham.periods_equiv_mk
/--
info: 'TopComb.Geometry.DeRham.periods_equiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.periods_equiv_mk

#check TopComb.Geometry.DeRham.periods_equiv_sum
/--
info: 'TopComb.Geometry.DeRham.periods_equiv_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.periods_equiv_sum

#check TopComb.Geometry.DeRham.exact_iff_periods_zero
/--
info: 'TopComb.Geometry.DeRham.exact_iff_periods_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.exact_iff_periods_zero

#check TopComb.Geometry.DeRham.exists_prescribed_periods
/--
info: 'TopComb.Geometry.DeRham.exists_prescribed_periods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.exists_prescribed_periods

#check TopComb.Geometry.DeRham.exists_primitive_iff_periods_zero
/--
info: 'TopComb.Geometry.DeRham.exists_primitive_iff_periods_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.exists_primitive_iff_periods_zero

#check TopComb.Geometry.DeRham.existsUnique_class_prescribed_periods
/--
info: 'TopComb.Geometry.DeRham.existsUnique_class_prescribed_periods' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.existsUnique_class_prescribed_periods

#check TopComb.Geometry.DeRham.exists_unit_period
/--
info: 'TopComb.Geometry.DeRham.exists_unit_period' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.exists_unit_period

#check TopComb.Geometry.DeRham.integral_boundary_zero
/--
info: 'TopComb.Geometry.DeRham.integral_boundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.integral_boundary_zero

#check TopComb.Geometry.DeRham.cohomology_equiv_dual_homology
/--
info: 'TopComb.Geometry.DeRham.cohomology_equiv_dual_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.cohomology_equiv_dual_homology

#check TopComb.Geometry.DeRham.periods_equiv
/--
info: 'TopComb.Geometry.DeRham.periods_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.DeRham.periods_equiv

#check TopComb.Geometry.grassmann_orientation_height_rank_corank
/--
info: 'TopComb.Geometry.grassmann_orientation_height_rank_corank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_height_rank_corank

#check TopComb.Geometry.grassmann_orientation_power_nonzero_in_range
/--
info: 'TopComb.Geometry.grassmann_orientation_power_nonzero_in_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_power_nonzero_in_range

#check TopComb.Geometry.grassmann_orientation_dyadic_bounds
/--
info: 'TopComb.Geometry.grassmann_orientation_dyadic_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_dyadic_bounds

#check TopComb.Geometry.grassmann_orientation_dyadic_pred_zero_iff
/--
info: 'TopComb.Geometry.grassmann_orientation_dyadic_pred_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_dyadic_pred_zero_iff

#check TopComb.Geometry.grassmann_orientation_last_nonzero_iff
/--
info: 'TopComb.Geometry.grassmann_orientation_last_nonzero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_last_nonzero_iff

#check TopComb.Geometry.grassmannDeterminantUnit_deck
/--
info: 'TopComb.Geometry.grassmannDeterminantUnit_deck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannDeterminantUnit_deck

#check TopComb.Geometry.grassmannDeterminantUnit_factors
/--
info: 'TopComb.Geometry.grassmannDeterminantUnit_factors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannDeterminantUnit_factors

#check TopComb.Geometry.grassmannDeterminantLine_proj
/--
info: 'TopComb.Geometry.grassmannDeterminantLine_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannDeterminantLine_proj

#check TopComb.Geometry.grassmannDeterminantLine_fiber
/--
info: 'TopComb.Geometry.grassmannDeterminantLine_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannDeterminantLine_fiber

#check TopComb.Geometry.grassmannOrientationClass_pull_determinant
/--
info: 'TopComb.Geometry.grassmannOrientationClass_pull_determinant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationClass_pull_determinant

#check TopComb.coveringDimLE_sphere
/--
info: 'TopComb.coveringDimLE_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDimLE_sphere

#check TopComb.le_of_equivariantMap_sphere
/--
info: 'TopComb.le_of_equivariantMap_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_equivariantMap_sphere

#check TopComb.le_of_free_cyclic_sphere_map
/--
info: 'TopComb.le_of_free_cyclic_sphere_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_free_cyclic_sphere_map

#check TopComb.Hyperoctahedral.exists_zero_on_slice_of_isReferenceK
/--
info: 'TopComb.Hyperoctahedral.exists_zero_on_slice_of_isReferenceK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.exists_zero_on_slice_of_isReferenceK

#check TopComb.Hyperoctahedral.exists_zero_of_isReferenceK
/--
info: 'TopComb.Hyperoctahedral.exists_zero_of_isReferenceK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.exists_zero_of_isReferenceK

#check TopComb.OneManifold.exists_arc_of_nhds_homeomorph_real
/--
info: 'TopComb.OneManifold.exists_arc_of_nhds_homeomorph_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.exists_arc_of_nhds_homeomorph_real

#check TopComb.OneManifold.secondCountable_of_compact_charts
/--
info: 'TopComb.OneManifold.secondCountable_of_compact_charts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.secondCountable_of_compact_charts

#check TopComb.OneManifold.nonempty_homeomorph_circle_of_compactSpace
/--
info: 'TopComb.OneManifold.nonempty_homeomorph_circle_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.nonempty_homeomorph_circle_of_compactSpace

#check TopComb.OneManifold.compact_one_manifold_circle
/--
info: 'TopComb.OneManifold.compact_one_manifold_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneManifold.compact_one_manifold_circle

#check TopComb.StrongWhitney.proper_height
/--
info: 'TopComb.StrongWhitney.proper_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.proper_height

#check TopComb.StrongWhitney.compact_embedding_immersion
/--
info: 'TopComb.StrongWhitney.compact_embedding_immersion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongWhitney.compact_embedding_immersion

#check TopComb.MassPartition.massDelta_four_pow_add_one
/--
info: 'TopComb.MassPartition.massDelta_four_pow_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_four_pow_add_one

#check TopComb.MassPartition.massEquipart_four_pow_add_one
/--
info: 'TopComb.MassPartition.massEquipart_four_pow_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipart_four_pow_add_one

#check TopComb.Dihedral.not_exists_orthant_sphere_map
/--
info: 'TopComb.Dihedral.not_exists_orthant_sphere_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.not_exists_orthant_sphere_map

#check TopComb.MassPartition.equipart_two_bisect_third
/--
info: 'TopComb.MassPartition.equipart_two_bisect_third' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipart_two_bisect_third

#check TopComb.radiusAt_closure
/--
info: 'TopComb.radiusAt_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radiusAt_closure

#check TopComb.circumradius_closure
/--
info: 'TopComb.circumradius_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circumradius_closure

#check TopComb.Jung.planar_jung
/--
info: 'TopComb.Jung.planar_jung' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.planar_jung

#check TopComb.Jung.exists_enclosing_disk
/--
info: 'TopComb.Jung.exists_enclosing_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.exists_enclosing_disk

#check TopComb.Jung.equality_implies_triangle_in_closure
/--
info: 'TopComb.Jung.equality_implies_triangle_in_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.equality_implies_triangle_in_closure

#check TopComb.Jung.equilateral_radius_le
/--
info: 'TopComb.Jung.equilateral_radius_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.equilateral_radius_le

#check TopComb.Jung.planar_jung_eq_iff
/--
info: 'TopComb.Jung.planar_jung_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.planar_jung_eq_iff

#check TopComb.Jung.planar_jung_eq_iff_of_isCompact
/--
info: 'TopComb.Jung.planar_jung_eq_iff_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.planar_jung_eq_iff_of_isCompact

#check TopComb.Jung.equilateral_sharp
/--
info: 'TopComb.Jung.equilateral_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Jung.equilateral_sharp

#check TopComb.BurnsideRing.card_mul_mark_orbitClass
/--
info: 'TopComb.BurnsideRing.card_mul_mark_orbitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_mul_mark_orbitClass

#check TopComb.BurnsideRing.rational_mark_expansion
/--
info: 'TopComb.BurnsideRing.rational_mark_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rational_mark_expansion

#check TopComb.BurnsideRing.rationalIdempotent_coeff
/--
info: 'TopComb.BurnsideRing.rationalIdempotent_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalIdempotent_coeff

#check TopComb.BurnsideRing.rationalIdempotent_bot
/--
info: 'TopComb.BurnsideRing.rationalIdempotent_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.rationalIdempotent_bot

#check TopComb.MassPartition.IsEquipartitionK.isBisector
/--
info: 'TopComb.MassPartition.IsEquipartitionK.isBisector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsEquipartitionK.isBisector

#check TopComb.MassPartition.continuous_radialPoint
/--
info: 'TopComb.MassPartition.continuous_radialPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_radialPoint

#check TopComb.MassPartition.inner_radialPoint
/--
info: 'TopComb.MassPartition.inner_radialPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.inner_radialPoint

#check TopComb.MassPartition.IsMass.radialLift_mass
/--
info: 'TopComb.MassPartition.IsMass.radialLift_mass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.radialLift_mass

#check TopComb.MassPartition.radialLift_orthant
/--
info: 'TopComb.MassPartition.radialLift_orthant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.radialLift_orthant

#check TopComb.MassPartition.radialLift_univ
/--
info: 'TopComb.MassPartition.radialLift_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.radialLift_univ

#check TopComb.MassPartition.IsEquipartitionK.of_radialLift
/--
info: 'TopComb.MassPartition.IsEquipartitionK.of_radialLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsEquipartitionK.of_radialLift

#check TopComb.MassPartition.isMass_stdGaussian
/--
info: 'TopComb.MassPartition.isMass_stdGaussian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isMass_stdGaussian

#check TopComb.MassPartition.IsBisector.stdGaussian_offset
/--
info: 'TopComb.MassPartition.IsBisector.stdGaussian_offset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsBisector.stdGaussian_offset

#check TopComb.MassPartition.MassEquipartPropK.dimension_drop
/--
info: 'TopComb.MassPartition.MassEquipartPropK.dimension_drop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.MassEquipartPropK.dimension_drop

#check TopComb.MassPartition.massDelta_add_one_le_succ
/--
info: 'TopComb.MassPartition.massDelta_add_one_le_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_add_one_le_succ

#check TopComb.MassPartition.massDelta_add_le
/--
info: 'TopComb.MassPartition.massDelta_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_add_le

#check TopComb.average_mem_convex
/--
info: 'TopComb.average_mem_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.average_mem_convex

#check TopComb.average_mem_convexHull_image
/--
info: 'TopComb.average_mem_convexHull_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.average_mem_convexHull_image

#check TopComb.FairDivision.matching_after_deletions_of_row_bound
/--
info: 'TopComb.FairDivision.matching_after_deletions_of_row_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.matching_after_deletions_of_row_bound

#check TopComb.FairDivision.matching_after_deletions
/--
info: 'TopComb.FairDivision.matching_after_deletions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.matching_after_deletions

#check TopComb.FairDivision.isWeakKKMCover_iff
/--
info: 'TopComb.FairDivision.isWeakKKMCover_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.isWeakKKMCover_iff

#check TopComb.FairDivision.weighted_matching_after_deletions
/--
info: 'TopComb.FairDivision.weighted_matching_after_deletions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.weighted_matching_after_deletions

#check TopComb.FairDivision.weak_kkm_after_deletions
/--
info: 'TopComb.FairDivision.weak_kkm_after_deletions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.weak_kkm_after_deletions

#check TopComb.FairDivision.weak_kkm
/--
info: 'TopComb.FairDivision.weak_kkm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.weak_kkm

#check TopComb.FairDivision.cakeCuts_spec
/--
info: 'TopComb.FairDivision.cakeCuts_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.cakeCuts_spec

#check TopComb.FairDivision.fair_partition_after_deletions
/--
info: 'TopComb.FairDivision.fair_partition_after_deletions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.fair_partition_after_deletions

#check TopComb.ColorfulParts.colorful_parts
/--
info: 'TopComb.ColorfulParts.colorful_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulParts.colorful_parts

#check TopComb.MassPartition.measure_orthant_le_of_smoothMeasure_le
/--
info: 'TopComb.MassPartition.measure_orthant_le_of_smoothMeasure_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measure_orthant_le_of_smoothMeasure_le

#check TopComb.MassPartition.EquipartPropK.exists_affineOrthant_le
/--
info: 'TopComb.MassPartition.EquipartPropK.exists_affineOrthant_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.EquipartPropK.exists_affineOrthant_le

#check TopComb.MassPartition.card_mul_le_of_empiricalMass_le
/--
info: 'TopComb.MassPartition.card_mul_le_of_empiricalMass_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_mul_le_of_empiricalMass_le

#check TopComb.MassPartition.MassEquipartPropK.discrete
/--
info: 'TopComb.MassPartition.MassEquipartPropK.discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.MassEquipartPropK.discrete

#check TopComb.FiniteProbability.linearExtVec_dirac
/--
info: 'TopComb.FiniteProbability.linearExtVec_dirac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.linearExtVec_dirac

#check TopComb.FiniteProbability.Coupling.dist_linearExtVec_le_mul_cost
/--
info: 'TopComb.FiniteProbability.Coupling.dist_linearExtVec_le_mul_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.Coupling.dist_linearExtVec_le_mul_cost

#check TopComb.FiniteProbability.lipschitzWith_linearExtVec
/--
info: 'TopComb.FiniteProbability.lipschitzWith_linearExtVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.lipschitzWith_linearExtVec

#check TopComb.FiniteProbability.lipschitzWith_barycenter
/--
info: 'TopComb.FiniteProbability.lipschitzWith_barycenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.lipschitzWith_barycenter

#check TopComb.FiniteProbability.continuous_barycenter
/--
info: 'TopComb.FiniteProbability.continuous_barycenter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.continuous_barycenter

#check TopComb.HasReachAtLeast.proj_mem
/--
info: 'TopComb.HasReachAtLeast.proj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_mem

#check TopComb.HasReachAtLeast.proj_dist_le
/--
info: 'TopComb.HasReachAtLeast.proj_dist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_dist_le

#check TopComb.HasReachAtLeast.proj_dist_lt
/--
info: 'TopComb.HasReachAtLeast.proj_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_dist_lt

#check TopComb.HasReachAtLeast.proj_eq_of_min
/--
info: 'TopComb.HasReachAtLeast.proj_eq_of_min' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_eq_of_min

#check TopComb.HasReachAtLeast.proj_eq_self
/--
info: 'TopComb.HasReachAtLeast.proj_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_eq_self

#check TopComb.HasReachAtLeast.isClosed
/--
info: 'TopComb.HasReachAtLeast.isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.isClosed

#check TopComb.HasReachAtLeast.continuousOn_proj
/--
info: 'TopComb.HasReachAtLeast.continuousOn_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.continuousOn_proj

#check TopComb.HasReachAtLeast.normal_inequality
/--
info: 'TopComb.HasReachAtLeast.normal_inequality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.normal_inequality

#check TopComb.MetricThickening.dist_weightedMean_le
/--
info: 'TopComb.MetricThickening.dist_weightedMean_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_weightedMean_le

#check TopComb.MetricThickening.dist_weightedMean_lt
/--
info: 'TopComb.MetricThickening.dist_weightedMean_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_weightedMean_lt

#check TopComb.MetricThickening.dist_reach_le
/--
info: 'TopComb.MetricThickening.dist_reach_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_reach_le

#check TopComb.MetricThickening.dist_reach_lt
/--
info: 'TopComb.MetricThickening.dist_reach_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_reach_lt

#check TopComb.Nerve.nonempty_homotopyEquiv_dowker
/--
info: 'TopComb.Nerve.nonempty_homotopyEquiv_dowker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_dowker

#check TopComb.HasReachAtLeast.moment_eq
/--
info: 'TopComb.HasReachAtLeast.moment_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.moment_eq

#check TopComb.HasReachAtLeast.mean_mem_thickening_of_moment_lt
/--
info: 'TopComb.HasReachAtLeast.mean_mem_thickening_of_moment_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.mean_mem_thickening_of_moment_lt

#check TopComb.HasReachAtLeast.proj_dist_sq_le_moment
/--
info: 'TopComb.HasReachAtLeast.proj_dist_sq_le_moment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.proj_dist_sq_le_moment

#check TopComb.HasReachAtLeast.closure_ball_eq_closedBall
/--
info: 'TopComb.HasReachAtLeast.closure_ball_eq_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasReachAtLeast.closure_ball_eq_closedBall
