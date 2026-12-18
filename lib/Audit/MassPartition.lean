module

import TopComb.MassPartition.Compression
import TopComb.MassPartition.Density
import TopComb.MassPartition.Projection
import TopComb.MassPartition.TestMap
import TopComb.MassPartition.Ellipsoid

/-! # Axiom audit of the library: Gaussian equipartitions by two hyperplanes

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/MassPartition.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`), the Gaussian criterion (3)
and the parts of Proposition 3.1 and Theorem 3.3 that are not specific to the paper; the test map
for equipartitions of measures and the bound of Mani-Levitska, Vrećica and Živaljević behind the
upper bound of Corollary 1.2; smooth Gaussian densities; and the equipartition criterion for
uniform measures on ellipsoids with their center and covariance (end of Section 4). -/

#check TopComb.MassPartition.isEquipartition_stdGaussian_iff
/-- info: 'TopComb.MassPartition.isEquipartition_stdGaussian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_stdGaussian_iff

#check TopComb.MassPartition.isEquipartition_multivariateGaussian_iff
/-- info: 'TopComb.MassPartition.isEquipartition_multivariateGaussian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_multivariateGaussian_iff

#check TopComb.MassPartition.isEquipartition_multivariateGaussian_iff_nonzero
/-- info: 'TopComb.MassPartition.isEquipartition_multivariateGaussian_iff_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_multivariateGaussian_iff_nonzero

#check TopComb.MassPartition.normalSpace_finrank_lower
/-- info: 'TopComb.MassPartition.normalSpace_finrank_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.normalSpace_finrank_lower

#check TopComb.MassPartition.compressedMatrix_pairing
/-- info: 'TopComb.MassPartition.compressedMatrix_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.compressedMatrix_pairing

#check TopComb.MassPartition.not_doesPR_compressed_iff
/-- info: 'TopComb.MassPartition.not_doesPR_compressed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.not_doesPR_compressed_iff

#check TopComb.MassPartition.GaussEquipartProp.mono_dimension
/-- info: 'TopComb.MassPartition.GaussEquipartProp.mono_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.GaussEquipartProp.mono_dimension

#check TopComb.MassPartition.multivariateGaussian_absolutelyContinuous
/-- info: 'TopComb.MassPartition.multivariateGaussian_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.multivariateGaussian_absolutelyContinuous

#check TopComb.MassPartition.multivariateGaussian_has_positive_density
/-- info: 'TopComb.MassPartition.multivariateGaussian_has_positive_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.multivariateGaussian_has_positive_density

#check TopComb.MassPartition.EquipartProp.gaussian
/-- info: 'TopComb.MassPartition.EquipartProp.gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.EquipartProp.gaussian

#check TopComb.MassPartition.volume_setOf_inner_eq
/-- info: 'TopComb.MassPartition.volume_setOf_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.volume_setOf_inner_eq

#check TopComb.MassPartition.sum_measureReal_orthant
/-- info: 'TopComb.MassPartition.sum_measureReal_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sum_measureReal_orthant

#check TopComb.MassPartition.continuous_measureReal_orthant
/-- info: 'TopComb.MassPartition.continuous_measureReal_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_measureReal_orthant

#check TopComb.MassPartition.orthant_update_neg
/-- info: 'TopComb.MassPartition.orthant_update_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.orthant_update_neg

#check TopComb.MassPartition.exists_orthant_equipartition_of_admissibleOdd
/-- info: 'TopComb.MassPartition.exists_orthant_equipartition_of_admissibleOdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_orthant_equipartition_of_admissibleOdd

#check TopComb.MassPartition.exists_orthant_equipartition_mlvz
/-- info: 'TopComb.MassPartition.exists_orthant_equipartition_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_orthant_equipartition_mlvz

#check TopComb.MassPartition.isEquipartition_of_orthant
/-- info: 'TopComb.MassPartition.isEquipartition_of_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_of_orthant

#check TopComb.MassPartition.equipartProp_mlvz
/-- info: 'TopComb.MassPartition.equipartProp_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.equipartProp_mlvz

#check TopComb.MassPartition.EquipartProp.mono_dimension
/-- info: 'TopComb.MassPartition.EquipartProp.mono_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.EquipartProp.mono_dimension

#check TopComb.MassPartition.not_equipartProp_of_le
/-- info: 'TopComb.MassPartition.not_equipartProp_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.not_equipartProp_of_le

#check TopComb.MassPartition.contDiff_multivariateGaussianPDFReal
/-- info: 'TopComb.MassPartition.contDiff_multivariateGaussianPDFReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.contDiff_multivariateGaussianPDFReal

#check TopComb.MassPartition.multivariateGaussian_has_smooth_positive_density
/-- info: 'TopComb.MassPartition.multivariateGaussian_has_smooth_positive_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.multivariateGaussian_has_smooth_positive_density

#check TopComb.MassPartition.lintegral_cone_radial
/-- info: 'TopComb.MassPartition.lintegral_cone_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.lintegral_cone_radial

#check TopComb.MassPartition.measure_cone_eq_of_radial
/-- info: 'TopComb.MassPartition.measure_cone_eq_of_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measure_cone_eq_of_radial

#check TopComb.MassPartition.uniformBall_cone_eq_stdGaussian
/-- info: 'TopComb.MassPartition.uniformBall_cone_eq_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformBall_cone_eq_stdGaussian

#check TopComb.MassPartition.uniformBall_halfspace_eq_half_iff
/-- info: 'TopComb.MassPartition.uniformBall_halfspace_eq_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformBall_halfspace_eq_half_iff

#check TopComb.MassPartition.isEquipartition_uniformBall_iff
/-- info: 'TopComb.MassPartition.isEquipartition_uniformBall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_uniformBall_iff

#check TopComb.MassPartition.uniformEllipsoid_eq_map
/-- info: 'TopComb.MassPartition.uniformEllipsoid_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformEllipsoid_eq_map

#check TopComb.MassPartition.isProbabilityMeasure_uniformEllipsoid
/-- info: 'TopComb.MassPartition.isProbabilityMeasure_uniformEllipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isProbabilityMeasure_uniformEllipsoid

#check TopComb.MassPartition.uniformEllipsoid_absolutelyContinuous
/-- info: 'TopComb.MassPartition.uniformEllipsoid_absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformEllipsoid_absolutelyContinuous

#check TopComb.MassPartition.uniformEllipsoid_compl
/-- info: 'TopComb.MassPartition.uniformEllipsoid_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformEllipsoid_compl

#check TopComb.MassPartition.isCompact_ellipsoid
/-- info: 'TopComb.MassPartition.isCompact_ellipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isCompact_ellipsoid

#check TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff_gaussian
/-- info: 'TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff_gaussian

#check TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff
/-- info: 'TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff

#check TopComb.MassPartition.uniformEllipsoid_halfspace_eq_half_iff
/-- info: 'TopComb.MassPartition.uniformEllipsoid_halfspace_eq_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformEllipsoid_halfspace_eq_half_iff

#check TopComb.MassPartition.commonEquipartition_uniformEllipsoid_iff
/-- info: 'TopComb.MassPartition.commonEquipartition_uniformEllipsoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.commonEquipartition_uniformEllipsoid_iff

#check TopComb.MassPartition.uniformBall_map_linearIsometryEquiv
/-- info: 'TopComb.MassPartition.uniformBall_map_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.uniformBall_map_linearIsometryEquiv

#check TopComb.MassPartition.integral_id_uniformBall
/-- info: 'TopComb.MassPartition.integral_id_uniformBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.integral_id_uniformBall

#check TopComb.MassPartition.integral_norm_sq_uniformBall
/-- info: 'TopComb.MassPartition.integral_norm_sq_uniformBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.integral_norm_sq_uniformBall

#check TopComb.MassPartition.covarianceBilin_uniformBall
/-- info: 'TopComb.MassPartition.covarianceBilin_uniformBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.covarianceBilin_uniformBall

#check TopComb.MassPartition.integral_id_uniformEllipsoid
/-- info: 'TopComb.MassPartition.integral_id_uniformEllipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.integral_id_uniformEllipsoid

#check TopComb.MassPartition.covarianceBilin_uniformEllipsoid
/-- info: 'TopComb.MassPartition.covarianceBilin_uniformEllipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.covarianceBilin_uniformEllipsoid
