module

import TopComb.TransformationGroups.PlumbingChainDisk
import TopComb.TransformationGroups.UnitaryOverDiskChernTheorem

/-!
# Axiom audit: plumbing according to a chain and the homology spheres among `U(n)`-spaces over `D³`

The statements for Theorem V.8.1 and Example V.5.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups*: each `#print axioms` is guarded to list only Lean's three standard axioms.
-/

#check TopComb.nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace
/-- info: 'TopComb.nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace

#check TopComb.nonempty_plumbingBoundary_spaceOver
/-- info: 'TopComb.nonempty_plumbingBoundary_spaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_plumbingBoundary_spaceOver

#check TopComb.nonempty_addEquiv_singularH₁_plumbingBoundary
/-- info: 'TopComb.nonempty_addEquiv_singularH₁_plumbingBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_addEquiv_singularH₁_plumbingBoundary

#check TopComb.sigmaSpaceOver_equivalent_plumbingBoundary
/-- info: 'TopComb.sigmaSpaceOver_equivalent_plumbingBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaSpaceOver_equivalent_plumbingBoundary

#check TopComb.Plumbing.mk_eq_iff
/-- info: 'TopComb.Plumbing.mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.mk_eq_iff

#check TopComb.Plumbing.mk_reflect_chart
/-- info: 'TopComb.Plumbing.mk_reflect_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.mk_reflect_chart

#check TopComb.Plumbing.isQuotientMap_mk
/-- info: 'TopComb.Plumbing.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.isQuotientMap_mk

#check TopComb.Plumbing.mk_mem_plumbingBoundary_iff
/-- info: 'TopComb.Plumbing.mk_mem_plumbingBoundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.mk_mem_plumbingBoundary_iff

#check TopComb.Plumbing.plumbingBoundary_eq_image
/-- info: 'TopComb.Plumbing.plumbingBoundary_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.plumbingBoundary_eq_image

#check TopComb.PlumbingBoundary.isQuotientMap_mk
/-- info: 'TopComb.PlumbingBoundary.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingBoundary.isQuotientMap_mk

#check TopComb.plumbingBoundaryOneEquiv
/-- info: 'TopComb.plumbingBoundaryOneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plumbingBoundaryOneEquiv

#check TopComb.TangentDisk.chart_injective
/-- info: 'TopComb.TangentDisk.chart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.chart_injective

#check TopComb.TangentDisk.mem_range_chart_iff
/-- info: 'TopComb.TangentDisk.mem_range_chart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.mem_range_chart_iff

#check TopComb.TangentDisk.chart_smul
/-- info: 'TopComb.TangentDisk.chart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.chart_smul

#check TopComb.TangentDisk.val_chart
/-- info: 'TopComb.TangentDisk.val_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.val_chart

#check TopComb.exists_signs_sigmaPhi_pow
/-- info: 'TopComb.exists_signs_sigmaPhi_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_signs_sigmaPhi_pow

#check TopComb.Cech.torusLoops
/-- info: 'TopComb.Cech.torusLoops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusLoops

#check TopComb.Cech.intPull_mul_circleClass
/-- info: 'TopComb.Cech.intPull_mul_circleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intPull_mul_circleClass

#check TopComb.Cech.intPull_circleClass
/-- info: 'TopComb.Cech.intPull_circleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intPull_circleClass

#check TopComb.SolidTori.nonempty_cohomologyTwoEquiv
/-- info: 'TopComb.SolidTori.nonempty_cohomologyTwoEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidTori.nonempty_cohomologyTwoEquiv

#check TopComb.SolidTori.cohomologyThreeEquiv
/-- info: 'TopComb.SolidTori.cohomologyThreeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidTori.cohomologyThreeEquiv

#check TopComb.SolidTori.natAbs_eq_one
/-- info: 'TopComb.SolidTori.natAbs_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SolidTori.natAbs_eq_one

#check TopComb.UnitarySphere.homeomorphSphere
/-- info: 'TopComb.UnitarySphere.homeomorphSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitarySphere.homeomorphSphere

#check TopComb.UnitarySphere.isIntCohomologySphere
/-- info: 'TopComb.UnitarySphere.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitarySphere.isIntCohomologySphere

#check TopComb.UnitarySphere.orbitTypeOf_eq
/-- info: 'TopComb.UnitarySphere.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitarySphere.orbitTypeOf_eq

#check TopComb.unitarySphereSpaceOver
/-- info: 'TopComb.unitarySphereSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitarySphereSpaceOver

#check TopComb.clutchingDegree_unitarySphere
/-- info: 'TopComb.clutchingDegree_unitarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree_unitarySphere

#check TopComb.mem_fixedPoints_unitaryTorus_iff
/-- info: 'TopComb.mem_fixedPoints_unitaryTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_unitaryTorus_iff

#check TopComb.fixedSolidTori
/-- info: 'TopComb.fixedSolidTori' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSolidTori

#check TopComb.nonempty_cohomologyTwoEquiv_fixedPoints
/-- info: 'TopComb.nonempty_cohomologyTwoEquiv_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomologyTwoEquiv_fixedPoints

#check TopComb.natAbs_clutchingDegree_eq_one
/-- info: 'TopComb.natAbs_clutchingDegree_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_clutchingDegree_eq_one

#check TopComb.clutchingDegree_reflect
/-- info: 'TopComb.clutchingDegree_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchingDegree_reflect

#check TopComb.natAbs_clutchingDegree_eq_one_iff
/-- info: 'TopComb.natAbs_clutchingDegree_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natAbs_clutchingDegree_eq_one_iff

#check TopComb.unitaryOverDisk_equivalent_or_reflect
/-- info: 'TopComb.unitaryOverDisk_equivalent_or_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_equivalent_or_reflect

#check TopComb.unitaryOverDisk_isIntCohomologySphere_iff
/-- info: 'TopComb.unitaryOverDisk_isIntCohomologySphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryOverDisk_isIntCohomologySphere_iff

#check TopComb.nonempty_equivariantHomeomorph_unitarySphere
/-- info: 'TopComb.nonempty_equivariantHomeomorph_unitarySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_unitarySphere
