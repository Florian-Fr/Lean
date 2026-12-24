module

import TopComb.TransformationGroups.TorusNormalizers.BorelSerre
import TopComb.TransformationGroups.TorusNormalizers.CentralFixedPoints

/-! Axiom audit of subgroups of normalizers of maximal tori, tom Dieck IV (6.13). -/

#check @TopComb.IsTorusOrCyclicFactor
/--
info: 'TopComb.IsTorusOrCyclicFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusOrCyclicFactor

#check @TopComb.exists_closedZpowers_eq_top_pi_circle
/--
info: 'TopComb.exists_closedZpowers_eq_top_pi_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closedZpowers_eq_top_pi_circle

#check @TopComb.IsTorusOrCyclicFactor.exists_generator
/--
info: 'TopComb.IsTorusOrCyclicFactor.exists_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusOrCyclicFactor.exists_generator

#check @TopComb.exists_maximal_isTorus_le
/--
info: 'TopComb.exists_maximal_isTorus_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_maximal_isTorus_le

#check @TauCeti.Lie.IsTorus.exists_isTorus_le_of_centralizer
/--
info: 'TauCeti.Lie.IsTorus.exists_isTorus_le_of_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.Lie.IsTorus.exists_isTorus_le_of_centralizer

#check @TopComb.lie_eq_zero_of_Ad_fixed_central
/--
info: 'TopComb.lie_eq_zero_of_Ad_fixed_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lie_eq_zero_of_Ad_fixed_central

#check @TopComb.exists_maximal_isTorus_le_of_inf_centralizer
/--
info: 'TopComb.exists_maximal_isTorus_le_of_inf_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_maximal_isTorus_le_of_inf_centralizer

#check @TopComb.exists_isMaximalTorus_le_normalizer
/--
info: 'TopComb.exists_isMaximalTorus_le_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMaximalTorus_le_normalizer

#check @TopComb.isSemisimple_of_invariant_orthogonal
/--
info: 'TopComb.isSemisimple_of_invariant_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSemisimple_of_invariant_orthogonal

#check @TopComb.isSemisimple_of_isometry
/--
info: 'TopComb.isSemisimple_of_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSemisimple_of_isometry

#check @TopComb.eq_zero_of_isNilpotent_of_symmetric
/--
info: 'TopComb.eq_zero_of_isNilpotent_of_symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_isNilpotent_of_symmetric

#check @TopComb.isSemisimple_baseChange_complex
/--
info: 'TopComb.isSemisimple_baseChange_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSemisimple_baseChange_complex

#check @TopComb.complexVector
/--
info: 'TopComb.complexVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexVector

#check @TopComb.exists_complexVector
/--
info: 'TopComb.exists_complexVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexVector

#check @TopComb.complexVector_inj
/--
info: 'TopComb.complexVector_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexVector_inj

#check @TopComb.smul_complexVector
/--
info: 'TopComb.smul_complexVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_complexVector

#check @TopComb.baseChange_complexVector
/--
info: 'TopComb.baseChange_complexVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChange_complexVector

#check @TopComb.lie_eq_zero_of_fixed_central
/--
info: 'TopComb.lie_eq_zero_of_fixed_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lie_eq_zero_of_fixed_central
