module

import TopComb.CompactLie.SpecialOrthogonalTorus
import TopComb.Index.RotationSphereGenus
import TopComb.RealAlg.HarmonicPolynomials
import TopComb.CompactLie.HarmonicRepresentation
import TopComb.CompactLie.HarmonicWeights
import TopComb.CompactLie.HarmonicWeightCount
import TopComb.CompactLie.HarmonicLowDegree
import TopComb.Index.HarmonicSphereGenus

/-!
# Axiom checks for the representation of the rotation group on spherical harmonics

Checks of the modules on the standard torus of `SO(2m + 1)`, on harmonic polynomials and the fixed
spaces of rotations, and on the genus of the free parts of the representation spheres.
-/

-- TopComb.CompactLie.SpecialOrthogonalTorus

#check @TopComb.BlockTorus.exists_conj_mem_torusAlgebra
/-- info: 'TopComb.BlockTorus.exists_conj_mem_torusAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.exists_conj_mem_torusAlgebra

#check @TopComb.BlockTorus.exists_countable_exp_mul_exp
/-- info: 'TopComb.BlockTorus.exists_countable_exp_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.exists_countable_exp_mul_exp

#check @TopComb.BlockTorus.exists_countable_conj
/-- info: 'TopComb.BlockTorus.exists_countable_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.exists_countable_conj

#check @TopComb.BlockTorus.finrank_offAlgebra_le
/-- info: 'TopComb.BlockTorus.finrank_offAlgebra_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.finrank_offAlgebra_le

#check @TopComb.BlockTorus.hasCoveringDimLE_specialOrthogonalGroup
/-- info: 'TopComb.BlockTorus.hasCoveringDimLE_specialOrthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.hasCoveringDimLE_specialOrthogonalGroup

-- TopComb.Index.RotationSphereGenus

#check @TopComb.freeLocus
/-- info: 'TopComb.freeLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeLocus

#check @TopComb.isClosed_compl_freeLocus
/-- info: 'TopComb.isClosed_compl_freeLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_compl_freeLocus

#check @TopComb.BlockTorus.isDiffImage_linearCone_compl_freeLocus
/-- info: 'TopComb.BlockTorus.isDiffImage_linearCone_compl_freeLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.isDiffImage_linearCone_compl_freeLocus

#check @TopComb.BlockTorus.finrank_le_genus_freeLocus
/-- info: 'TopComb.BlockTorus.finrank_le_genus_freeLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BlockTorus.finrank_le_genus_freeLocus

-- TopComb.RealAlg.HarmonicPolynomials

#check @TopComb.Harmonic.secondOrder_subst
/-- info: 'TopComb.Harmonic.secondOrder_subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.secondOrder_subst

#check @TopComb.Harmonic.laplacian_subst
/-- info: 'TopComb.Harmonic.laplacian_subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.laplacian_subst

#check @TopComb.Harmonic.harmonics
/-- info: 'TopComb.Harmonic.harmonics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.harmonics

#check @TopComb.Harmonic.finrank_homogeneousSubmodule
/-- info: 'TopComb.Harmonic.finrank_homogeneousSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.finrank_homogeneousSubmodule

#check @TopComb.Harmonic.multichoose_le_finrank
/-- info: 'TopComb.Harmonic.multichoose_le_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.multichoose_le_finrank

-- TopComb.CompactLie.HarmonicRepresentation

#check @TopComb.Harmonic.harmonicRep
/-- info: 'TopComb.Harmonic.harmonicRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.harmonicRep

#check @TopComb.Harmonic.eval_harmonicRep
/-- info: 'TopComb.Harmonic.eval_harmonicRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.eval_harmonicRep

#check @TopComb.Harmonic.exists_differentiable_action
/-- info: 'TopComb.Harmonic.exists_differentiable_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.exists_differentiable_action

#check @TopComb.Harmonic.exists_orthogonal_model
/-- info: 'TopComb.Harmonic.exists_orthogonal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.exists_orthogonal_model

-- TopComb.CompactLie.HarmonicWeights

#check @TopComb.Harmonic.exists_isDiagonalization
/-- info: 'TopComb.Harmonic.exists_isDiagonalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.exists_isDiagonalization

#check @TopComb.Harmonic.finrank_harmonics
/-- info: 'TopComb.Harmonic.finrank_harmonics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.finrank_harmonics

#check @TopComb.Harmonic.finrank_fixedHarmonics_le
/-- info: 'TopComb.Harmonic.finrank_fixedHarmonics_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.finrank_fixedHarmonics_le

#check @TopComb.Harmonic.finrank_fixedHarmonics_signRot
/-- info: 'TopComb.Harmonic.finrank_fixedHarmonics_signRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.finrank_fixedHarmonics_signRot

-- TopComb.CompactLie.HarmonicWeightCount

#check @TopComb.Harmonic.maxFixedDim
/-- info: 'TopComb.Harmonic.maxFixedDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.maxFixedDim

#check @TopComb.Harmonic.halfTurnCount_of_odd
/-- info: 'TopComb.Harmonic.halfTurnCount_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.halfTurnCount_of_odd

#check @TopComb.Harmonic.isGreatest_finrank_fixedHarmonics
/-- info: 'TopComb.Harmonic.isGreatest_finrank_fixedHarmonics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.isGreatest_finrank_fixedHarmonics

-- TopComb.CompactLie.HarmonicLowDegree

#check @TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_one
/-- info: 'TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_one

#check @TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_two
/-- info: 'TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.exists_ne_one_harmonicRep_eq_of_two

-- TopComb.Index.HarmonicSphereGenus

#check @TopComb.Harmonic.finrank_harmonics_le_genus
/-- info: 'TopComb.Harmonic.finrank_harmonics_le_genus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Harmonic.finrank_harmonics_le_genus
