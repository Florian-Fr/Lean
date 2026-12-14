module

import TopComb.MassPartition.MomentCurve.GrayCount

/-! # Axiom audit of the library: equipartitions of intervals on a moment curve

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/GrayCount.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

Sign regions of `k` polynomials on an interval, polynomial curves and their interval masses, the
zero structure of `k` polynomials equiparting `j` intervals and Theorem 1.3 of arXiv:1509.02959
(Lemmas 4.1 and 4.2): equipartitions of intervals on a moment curve up to `W_k` and
`ℓ`-equiparting matrices. -/

#check TopComb.MassPartition.two_pow_le_card_rootsBetween
/-- info: 'TopComb.MassPartition.two_pow_le_card_rootsBetween' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.two_pow_le_card_rootsBetween

#check TopComb.MassPartition.rootsBetween_eq_dyadic
/-- info: 'TopComb.MassPartition.rootsBetween_eq_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rootsBetween_eq_dyadic

#check TopComb.MassPartition.measureReal_signRegion_of_dyadic
/-- info: 'TopComb.MassPartition.measureReal_signRegion_of_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_signRegion_of_dyadic

#check TopComb.MassPartition.PolyCurve.valPoly_injective
/-- info: 'TopComb.MassPartition.PolyCurve.valPoly_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.PolyCurve.valPoly_injective

#check TopComb.MassPartition.PolyCurve.exists_valPoly_eq
/-- info: 'TopComb.MassPartition.PolyCurve.exists_valPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.PolyCurve.exists_valPoly_eq

#check TopComb.MassPartition.PolyCurve.moment_point
/-- info: 'TopComb.MassPartition.PolyCurve.moment_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.PolyCurve.moment_point

#check TopComb.MassPartition.PolyCurve.isMass_intervalMass
/-- info: 'TopComb.MassPartition.PolyCurve.isMass_intervalMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.PolyCurve.isMass_intervalMass

#check TopComb.MassPartition.PolyCurve.intervalMass_orthant_eq_iff
/-- info: 'TopComb.MassPartition.PolyCurve.intervalMass_orthant_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.PolyCurve.intervalMass_orthant_eq_iff

#check TopComb.MassPartition.transitionCount_eq_sum_transitions
/-- info: 'TopComb.MassPartition.transitionCount_eq_sum_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.transitionCount_eq_sum_transitions

#check TopComb.MassPartition.GrayZeros.of_measureReal_signRegion
/-- info: 'TopComb.MassPartition.GrayZeros.of_measureReal_signRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.GrayZeros.of_measureReal_signRegion

#check TopComb.MassPartition.GrayZeros.isEquipartingMatrix_signMatrix
/-- info: 'TopComb.MassPartition.GrayZeros.isEquipartingMatrix_signMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.GrayZeros.isEquipartingMatrix_signMatrix

#check TopComb.MassPartition.GrayZeros.roots_eq
/-- info: 'TopComb.MassPartition.GrayZeros.roots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.GrayZeros.roots_eq

#check TopComb.MassPartition.GrayZeros.measureReal_signRegion
/-- info: 'TopComb.MassPartition.GrayZeros.measureReal_signRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.GrayZeros.measureReal_signRegion

#check TopComb.MassPartition.grayZeros_matrixPoly
/-- info: 'TopComb.MassPartition.grayZeros_matrixPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.grayZeros_matrixPoly

#check TopComb.MassPartition.isEquipartingMatrix_curveSignMatrix
/-- info: 'TopComb.MassPartition.isEquipartingMatrix_curveSignMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartingMatrix_curveSignMatrix

#check TopComb.MassPartition.exists_mem_intervalEquiparts
/-- info: 'TopComb.MassPartition.exists_mem_intervalEquiparts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_mem_intervalEquiparts

#check TopComb.MassPartition.curveSignMatrix_injOn
/-- info: 'TopComb.MassPartition.curveSignMatrix_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.curveSignMatrix_injOn

#check TopComb.MassPartition.curveSignMatrix_smul
/-- info: 'TopComb.MassPartition.curveSignMatrix_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.curveSignMatrix_smul

#check TopComb.MassPartition.card_orbits_intervalEquiparts
/-- info: 'TopComb.MassPartition.card_orbits_intervalEquiparts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.card_orbits_intervalEquiparts
