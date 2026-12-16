module

import TopComb.MassPartition.Bisector

/-! # Axiom audit of the library: bisecting hyperplanes of a mass in a given direction

Prints the principal statements of `TopComb/MassPartition/Bisector.lean` (existence of bisecting
hyperplanes of a mass, continuity of the bisector under uniqueness, the perturbation by the
standard Gaussian and the reduction of `MassEquipartPropK` to masses whose first mass has unique
bisectors) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Bisector.lean`. -/

#check TopComb.MassPartition.isBisector_neg_iff
/-- info: 'TopComb.MassPartition.isBisector_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isBisector_neg_iff

#check TopComb.MassPartition.antitone_halfDiff
/-- info: 'TopComb.MassPartition.antitone_halfDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.antitone_halfDiff

#check TopComb.MassPartition.IsMass.continuousOn_halfDiff
/-- info: 'TopComb.MassPartition.IsMass.continuousOn_halfDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.continuousOn_halfDiff

#check TopComb.MassPartition.IsMass.continuous_halfDiff_offset
/-- info: 'TopComb.MassPartition.IsMass.continuous_halfDiff_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.continuous_halfDiff_offset

#check TopComb.MassPartition.IsMass.exists_halfDiff_nonneg
/-- info: 'TopComb.MassPartition.IsMass.exists_halfDiff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.exists_halfDiff_nonneg

#check TopComb.MassPartition.IsMass.exists_isBisector
/-- info: 'TopComb.MassPartition.IsMass.exists_isBisector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.exists_isBisector

#check TopComb.MassPartition.IsMass.isBisector_bisector
/-- info: 'TopComb.MassPartition.IsMass.isBisector_bisector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.isBisector_bisector

#check TopComb.MassPartition.HasUniqueBisectors.eq_bisector
/-- info: 'TopComb.MassPartition.HasUniqueBisectors.eq_bisector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.HasUniqueBisectors.eq_bisector

#check TopComb.MassPartition.HasUniqueBisectors.bisector_neg
/-- info: 'TopComb.MassPartition.HasUniqueBisectors.bisector_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.HasUniqueBisectors.bisector_neg

#check TopComb.MassPartition.HasUniqueBisectors.continuousOn_bisector
/-- info: 'TopComb.MassPartition.HasUniqueBisectors.continuousOn_bisector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.HasUniqueBisectors.continuousOn_bisector

#check TopComb.MassPartition.halfDiff_stdGaussian
/-- info: 'TopComb.MassPartition.halfDiff_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.halfDiff_stdGaussian

#check TopComb.MassPartition.strictAnti_halfDiff_stdGaussian
/-- info: 'TopComb.MassPartition.strictAnti_halfDiff_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.strictAnti_halfDiff_stdGaussian

#check TopComb.MassPartition.IsMass.add_smul_stdGaussian
/-- info: 'TopComb.MassPartition.IsMass.add_smul_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.IsMass.add_smul_stdGaussian

#check TopComb.MassPartition.measureReal_add_smul_stdGaussian
/-- info: 'TopComb.MassPartition.measureReal_add_smul_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_add_smul_stdGaussian

#check TopComb.MassPartition.hasUniqueBisectors_add_smul_stdGaussian
/-- info: 'TopComb.MassPartition.hasUniqueBisectors_add_smul_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.hasUniqueBisectors_add_smul_stdGaussian

#check TopComb.MassPartition.massEquipartPropK_of_hasUniqueBisectors
/-- info: 'TopComb.MassPartition.massEquipartPropK_of_hasUniqueBisectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massEquipartPropK_of_hasUniqueBisectors
