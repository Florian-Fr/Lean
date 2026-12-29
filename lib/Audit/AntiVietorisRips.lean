module

import TopComb.AntiVietorisRips.BorsukGraph
import TopComb.AntiVietorisRips.TwoThirdsHomology

/-!
# Axiom audit: anti-Vietoris–Rips metric thickenings and Borsuk graphs

Results after H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric thickenings and
Borsuk graphs*, arXiv:2503.08862.
-/

#check @TopComb.AntiVietorisRips.complex
#check @TopComb.AntiVietorisRips.Thickening
#check @TopComb.AntiVietorisRips.farGraph
#check @TopComb.AntiVietorisRips.Bor
#check @TopComb.AntiVietorisRips.pack
#check @TopComb.AntiVietorisRips.TwoAtoms
#check @TopComb.AntiVietorisRips.TwoAtoms.core
#check @TopComb.AntiVietorisRips.centers
#check @TopComb.AntiVietorisRips.ThreeAtoms

#check @TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt

/-- info: 'TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt

#check @TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt

/-- info: 'TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt

#check @TopComb.AntiVietorisRips.le_pi_div_two_of_hom

/-- info: 'TopComb.AntiVietorisRips.le_pi_div_two_of_hom' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.le_pi_div_two_of_hom

#check @TopComb.AntiVietorisRips.exists_hom_pi_div_two

/-- info: 'TopComb.AntiVietorisRips.exists_hom_pi_div_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.exists_hom_pi_div_two

#check @TopComb.AntiVietorisRips.exists_forall_nonempty_hom_iff

/-- info: 'TopComb.AntiVietorisRips.exists_forall_nonempty_hom_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.exists_forall_nonempty_hom_iff

#check @TopComb.AntiVietorisRips.add_two_le_chromaticNumber

/-- info: 'TopComb.AntiVietorisRips.add_two_le_chromaticNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.add_two_le_chromaticNumber

#check @TopComb.AntiVietorisRips.exists_chromaticNumber_eq

/-- info: 'TopComb.AntiVietorisRips.exists_chromaticNumber_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.exists_chromaticNumber_eq

#check @TopComb.AntiVietorisRips.four_le_circularChromaticNumber

/-- info: 'TopComb.AntiVietorisRips.four_le_circularChromaticNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.four_le_circularChromaticNumber

#check @TopComb.AntiVietorisRips.Thickening.isometry_dirac

/-- info: 'TopComb.AntiVietorisRips.Thickening.isometry_dirac' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.Thickening.isometry_dirac

#check @TopComb.AntiVietorisRips.Thickening.isometryEquivOfForallDistLt

/-- info: 'TopComb.AntiVietorisRips.Thickening.isometryEquivOfForallDistLt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.Thickening.isometryEquivOfForallDistLt

#check @TopComb.AntiVietorisRips.Thickening.contractibleSpace_of_nonpos

/-- info: 'TopComb.AntiVietorisRips.Thickening.contractibleSpace_of_nonpos' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.Thickening.contractibleSpace_of_nonpos

#check @TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos

/-- info: 'TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.Thickening.compactSpace_of_pos

#check @TopComb.AntiVietorisRips.sphereIsometryEquiv

/-- info: 'TopComb.AntiVietorisRips.sphereIsometryEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.sphereIsometryEquiv

#check @TopComb.AntiVietorisRips.contractibleSpace_sphere

/-- info: 'TopComb.AntiVietorisRips.contractibleSpace_sphere' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.contractibleSpace_sphere

#check @TopComb.AntiVietorisRips.sphereHomotopyEquiv

/-- info: 'TopComb.AntiVietorisRips.sphereHomotopyEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.sphereHomotopyEquiv

#check @TopComb.AntiVietorisRips.weights_sphereHomotopyEquiv_symm

/-- info: 'TopComb.AntiVietorisRips.weights_sphereHomotopyEquiv_symm' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.weights_sphereHomotopyEquiv_symm

#check @TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv

/-- info: 'TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.sphere_inclusion_homotopyEquiv

#check @TopComb.AntiVietorisRips.TwoAtoms.homotopyEquiv

/-- info: 'TopComb.AntiVietorisRips.TwoAtoms.homotopyEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.TwoAtoms.homotopyEquiv

#check @TopComb.AntiVietorisRips.TwoAtoms.isEmbedding_core

/-- info: 'TopComb.AntiVietorisRips.TwoAtoms.isEmbedding_core' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.TwoAtoms.isEmbedding_core

#check @TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.nonempty_homotopyEquiv_two_pi_div_three

#check @TopComb.AntiVietorisRips.hasCoveringDimLE_thickening

/-- info: 'TopComb.AntiVietorisRips.hasCoveringDimLE_thickening' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.hasCoveringDimLE_thickening

#check @TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace

/-- info: 'TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace

#check @TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace

/-- info: 'TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace

#check @TopComb.AntiVietorisRips.isLocallyEuclideanAt_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.isLocallyEuclideanAt_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.isLocallyEuclideanAt_two_pi_div_three

#check @TopComb.AntiVietorisRips.coveringDim_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.coveringDim_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.coveringDim_two_pi_div_three

#check @TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.subsingleton_cohomology_two_pi_div_three

#check @TopComb.AntiVietorisRips.complCentersHomotopyEquiv

/-- info: 'TopComb.AntiVietorisRips.complCentersHomotopyEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.complCentersHomotopyEquiv

#check @TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three

#check @TopComb.AntiVietorisRips.projective_singularHomology_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.projective_singularHomology_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.projective_singularHomology_two_pi_div_three

#check @TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three

/-- info: 'TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three

#check @TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing

/-- info:
'TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing

/-! The coefficient ring `ℤ` is a principal ideal domain. -/

example : IsDomain ℤ ∧ IsPrincipalIdealRing ℤ := ⟨inferInstance, inferInstance⟩
