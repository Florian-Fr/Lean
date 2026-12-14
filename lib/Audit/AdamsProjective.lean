import TopComb.KTheory.LineBundles
import TopComb.KTheory.ComplexProjectiveGeometry
import TopComb.KTheory.ProjectiveAlgebra
import TopComb.KTheory.RealProjectiveGeometry
import TopComb.Adams.Arithmetic
import TopComb.Adams.Families

/-! # Axiom audit of the library: projective spaces for complex K-theory

Prints the line bundles on real and complex projective spaces given by rank-one projection
families, the disc and sphere bundles of a projection family, and the geometric, algebraic and
arithmetic facts about projective spaces used for the order of `[L_ℂ] − 1` in `K(ℝP^{2k+1})`,
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/AdamsProjective.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Line bundles: `L_ℂ` on ℝPⁿ, `H` and `H²` on ℂPⁿ (KTheory/LineBundles.lean).
#check TopComb.KTheory.rpLineC
#check TopComb.KTheory.cpLine
#check TopComb.KTheory.cpLineSq

-- `L_ℂ` is the complexification of the real tautological bundle (KTheory/LineBundles.lean).
#check TopComb.KTheory.rpLineC_eq_map

/--
info: 'TopComb.KTheory.rpLineC_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rpLineC_eq_map

-- `H²` is the Kronecker square of `H` (KTheory/LineBundles.lean).
#check TopComb.KTheory.cpLineSq_eq_kronecker

/--
info: 'TopComb.KTheory.cpLineSq_eq_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpLineSq_eq_kronecker

-- Disc bundles of projection families over a compact base are compact (KTheory/LineBundles.lean).
#check TopComb.KTheory.Proj.isCompact_discBundle

/--
info: 'TopComb.KTheory.Proj.isCompact_discBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.isCompact_discBundle

-- The class of y in ℤ[y]/(y^{k+1}, 2y + y²) has order 2^k (KTheory/ProjectiveAlgebra.lean).
#check TopComb.KTheory.addOrderOf_X_quot

/--
info: 'TopComb.KTheory.addOrderOf_X_quot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_X_quot

-- Gysin form of the order 2^k (KTheory/ProjectiveAlgebra.lean).
#check TopComb.KTheory.addOrderOf_eq_two_pow_of_ker_eq

/--
info: 'TopComb.KTheory.addOrderOf_eq_two_pow_of_ker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_eq_two_pow_of_ker_eq

-- The order of y in ℤ[y]/(y^{k+1}) ⧸ (2y + y²) (KTheory/ProjectiveAlgebra.lean).
#check TopComb.KTheory.addOrderOf_truncPoly_gysin

/--
info: 'TopComb.KTheory.addOrderOf_truncPoly_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_truncPoly_gysin

-- For even q > 0: 2^{q/2-1} ∣ q iff q ∈ {2, 4, 8} (Adams/Arithmetic.lean).
#check TopComb.Adams.two_pow_half_sub_one_dvd_iff

/--
info: 'TopComb.Adams.two_pow_half_sub_one_dvd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.two_pow_half_sub_one_dvd_iff

-- Hopf plus the divisibility give q ∈ {1, 2, 4, 8} (Adams/Arithmetic.lean).
#check TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd

/--
info: 'TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd

-- Odd real families on S^{q-1}, q even, as complex families on S^{2k+1} (Adams/Families.lean).
#check TopComb.Adams.OddGL.toComplexOdd

/--
info: 'TopComb.Adams.OddGL.toComplexOdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.toComplexOdd

-- Bilinear maps without zero divisors give odd families (Adams/Families.lean).
#check TopComb.Adams.OddGL.ofBilinear

/--
info: 'TopComb.Adams.OddGL.ofBilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.ofBilinear

-- Odd tangent frames give odd families (Adams/Families.lean).
#check TopComb.Adams.OddGL.ofFrame

/--
info: 'TopComb.Adams.OddGL.ofFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.ofFrame

-- Disc bundles retract onto the zero section (KTheory/LineBundles.lean).
#check TopComb.KTheory.Proj.discHomotopyEquiv

/--
info: 'TopComb.KTheory.Proj.discHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.discHomotopyEquiv

-- ℝP^{2k+1} ≃ₜ S(H²) over ℂPᵏ (KTheory/RealProjectiveGeometry.lean).
#check TopComb.KTheory.rpSphereBundleHomeomorph

/--
info: 'TopComb.KTheory.rpSphereBundleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rpSphereBundleHomeomorph

-- The homeomorphism lies over ℂPᵏ (KTheory/RealProjectiveGeometry.lean).
#check TopComb.KTheory.sphereProj_rpSphereBundleHomeomorph

/--
info: 'TopComb.KTheory.sphereProj_rpSphereBundleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.sphereProj_rpSphereBundleHomeomorph

-- Vᴴ V = L_ℂ (KTheory/RealProjectiveGeometry.lean).
#check TopComb.KTheory.conjTranspose_mul_rpLinePartialIsometry

/--
info: 'TopComb.KTheory.conjTranspose_mul_rpLinePartialIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjTranspose_mul_rpLinePartialIsometry

-- V Vᴴ = H ∘ rpToCP (KTheory/RealProjectiveGeometry.lean).
#check TopComb.KTheory.rpLinePartialIsometry_mul_conjTranspose

/--
info: 'TopComb.KTheory.rpLinePartialIsometry_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rpLinePartialIsometry_mul_conjTranspose

-- Column partial isometries of unit vectors (KTheory/LineBundles.lean).
#check TopComb.KTheory.conjTranspose_unitCol_mul

/--
info: 'TopComb.KTheory.conjTranspose_unitCol_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjTranspose_unitCol_mul

-- H is trivial on the affine charts of ℂPᵏ (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpLine_comp_affineOpen

/--
info: 'TopComb.KTheory.cpLine_comp_affineOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpLine_comp_affineOpen

-- The closed charts cover ℂPᵏ (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.iUnion_cpChartClosed

/--
info: 'TopComb.KTheory.iUnion_cpChartClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.iUnion_cpChartClosed

-- Closed charts lie in the affine charts (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpChartClosed_subset_affineOpen

/--
info: 'TopComb.KTheory.cpChartClosed_subset_affineOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpChartClosed_subset_affineOpen

-- The closed charts are closed (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.isClosed_cpChartClosed

/--
info: 'TopComb.KTheory.isClosed_cpChartClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isClosed_cpChartClosed

-- The cap of ℂP^{k+1} is a closed cell (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpCapHomeomorph

/--
info: 'TopComb.KTheory.cpCapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpCapHomeomorph

-- Its boundary sphere is the intersection with the tube (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpCapHomeomorph_mem_cpTube_iff

/--
info: 'TopComb.KTheory.cpCapHomeomorph_mem_cpTube_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpCapHomeomorph_mem_cpTube_iff

-- The cap is contractible (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.contractibleSpace_cpCap

/--
info: 'TopComb.KTheory.contractibleSpace_cpCap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.contractibleSpace_cpCap

-- The tube of ℂP^{k+1} is the disc bundle of H over ℂPᵏ (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpTubeHomeomorph

/--
info: 'TopComb.KTheory.cpTubeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpTubeHomeomorph

-- The zero section goes to the hyperplane (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpTubeHomeomorph_zeroSection

/--
info: 'TopComb.KTheory.cpTubeHomeomorph_zeroSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpTubeHomeomorph_zeroSection

-- S(H) goes to the intersection with the cap (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpTubeHomeomorph_mem_cpCap_iff

/--
info: 'TopComb.KTheory.cpTubeHomeomorph_mem_cpCap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpTubeHomeomorph_mem_cpCap_iff

-- H restricts to H on the hyperplane (KTheory/ComplexProjectiveGeometry.lean).
#check TopComb.KTheory.cpHyperplanePartialIsometry_mul_conjTranspose

/--
info: 'TopComb.KTheory.cpHyperplanePartialIsometry_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpHyperplanePartialIsometry_mul_conjTranspose
