module

import TopComb.TransformationGroups.SliceTheorem

/-! # Axiom audit of the library: the slice theorem for compact Lie groups

Prints the results of `TopComb/TransformationGroups/SliceTheorem.lean` (Theorem II.5.4 of Bredon's
*Introduction to Compact Transformation Groups* and its consequences II.5.5–II.5.8 and II.5.13 for
compact Lie groups) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SliceTheorem.lean`. -/

#check TopComb.exists_isSlice_of_lieGroup
/-- info: 'TopComb.exists_isSlice_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSlice_of_lieGroup

#check TopComb.exists_isTube_of_lieGroup
/-- info: 'TopComb.exists_isTube_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTube_of_lieGroup

#check TopComb.exists_nhds_conj_le_of_lieGroup
/-- info: 'TopComb.exists_nhds_conj_le_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_conj_le_of_lieGroup

#check TopComb.exists_isOpen_conj_le_of_lieGroup
/-- info: 'TopComb.exists_isOpen_conj_le_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_conj_le_of_lieGroup

#check TopComb.subconjugateNear_of_lieGroup
/-- info: 'TopComb.subconjugateNear_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateNear_of_lieGroup

#check TopComb.subconjugateNear_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.subconjugateNear_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateNear_of_isFiniteDimRealLieGroup

#check TopComb.finite_orbitRel_fixedPointsNormalizer_of_lieGroup
/-- info: 'TopComb.finite_orbitRel_fixedPointsNormalizer_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitRel_fixedPointsNormalizer_of_lieGroup

#check TopComb.exists_localTrivialization_of_lieGroup
/-- info: 'TopComb.exists_localTrivialization_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localTrivialization_of_lieGroup

#check TopComb.exists_equivariantMap_equiv_section_of_lieGroup
/-- info: 'TopComb.exists_equivariantMap_equiv_section_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_equiv_section_of_lieGroup
