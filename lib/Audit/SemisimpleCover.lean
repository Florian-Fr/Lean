module

import TopComb.CompactLie.SemisimpleCenter
import TopComb.TransformationGroups.ToralGroupActions

/-! # Axiom audit of the library: Weyl's theorem and groups acting effectively on tori

Prints the statements of Theorem 0.6.10 (the universal covering group of a compact connected Lie
group with finite centre is compact) and of the conclusion "`G` is a torus" of Theorem IV.9.3 of
Bredon's *Introduction to Compact Transformation Groups*, with the lemmas of their proofs, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SemisimpleCover.lean`. -/

#check TopComb.SemisimpleCover.ker_le_center
/-- info: 'TopComb.SemisimpleCover.ker_le_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.ker_le_center

#check TopComb.SemisimpleCover.isClosed_ker
/-- info: 'TopComb.SemisimpleCover.isClosed_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.isClosed_ker

#check TopComb.SemisimpleCover.surjective
/-- info: 'TopComb.SemisimpleCover.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.surjective

#check TopComb.SemisimpleCover.locallyCompactSpace
/-- info: 'TopComb.SemisimpleCover.locallyCompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.locallyCompactSpace

#check TopComb.SemisimpleCover.firstCountableTopology
/-- info: 'TopComb.SemisimpleCover.firstCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.firstCountableTopology

#check TopComb.SemisimpleCover.exists_isCompact_mul_ker
/-- info: 'TopComb.SemisimpleCover.exists_isCompact_mul_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.exists_isCompact_mul_ker

#check TopComb.SemisimpleCover.finite_ker_inter
/-- info: 'TopComb.SemisimpleCover.finite_ker_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.finite_ker_inter

#check TopComb.SemisimpleCover.fg_ker
/-- info: 'TopComb.SemisimpleCover.fg_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.fg_ker

#check TopComb.SemisimpleCover.exists_pi_int
/-- info: 'TopComb.SemisimpleCover.exists_pi_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.exists_pi_int

#check TopComb.SemisimpleCover.exists_equivariant
/-- info: 'TopComb.SemisimpleCover.exists_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.exists_equivariant

#check TopComb.SemisimpleCover.exists_continuous_additive_extension
/-- info: 'TopComb.SemisimpleCover.exists_continuous_additive_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.exists_continuous_additive_extension

#check TopComb.SemisimpleCover.additive_one_inv
/-- info: 'TopComb.SemisimpleCover.additive_one_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.additive_one_inv

#check TopComb.SemisimpleCover.compactSpace_of_finite_ker
/-- info: 'TopComb.SemisimpleCover.compactSpace_of_finite_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.compactSpace_of_finite_ker

#check TopComb.SemisimpleCover.ker_mul_comm
/-- info: 'TopComb.SemisimpleCover.ker_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.ker_mul_comm

#check TopComb.SemisimpleCover.finite_ker_of_forall_eq_one
/-- info: 'TopComb.SemisimpleCover.finite_ker_of_forall_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.finite_ker_of_forall_eq_one

#check TopComb.SemisimpleCover.exists_isCompact_subgroup
/-- info: 'TopComb.SemisimpleCover.exists_isCompact_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.exists_isCompact_subgroup

#check TopComb.SemisimpleCover.firstCountableTopology_of_chartedSpace
/-- info: 'TopComb.SemisimpleCover.firstCountableTopology_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.firstCountableTopology_of_chartedSpace

#check TopComb.SemisimpleCover.firstCountableTopology_of_lieGroup
/-- info: 'TopComb.SemisimpleCover.firstCountableTopology_of_lieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.firstCountableTopology_of_lieGroup

#check TopComb.SemisimpleCover.eq_zero_of_forall_lie_eq_zero
/-- info: 'TopComb.SemisimpleCover.eq_zero_of_forall_lie_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.eq_zero_of_forall_lie_eq_zero

#check TopComb.SemisimpleCover.lieHom_eq_zero
/-- info: 'TopComb.SemisimpleCover.lieHom_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.lieHom_eq_zero

#check TopComb.SemisimpleCover.lieGroupCircle
/-- info: 'TopComb.SemisimpleCover.lieGroupCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.lieGroupCircle

#check TopComb.SemisimpleCover.lie_circle_eq_zero
/-- info: 'TopComb.SemisimpleCover.lie_circle_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.lie_circle_eq_zero

#check TopComb.SemisimpleCover.eq_one_of_finite_center
/-- info: 'TopComb.SemisimpleCover.eq_one_of_finite_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.eq_one_of_finite_center

#check TopComb.SemisimpleCover.finite_ker_and_compactSpace_of_finite_center
/-- info: 'TopComb.SemisimpleCover.finite_ker_and_compactSpace_of_finite_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.finite_ker_and_compactSpace_of_finite_center

#check TopComb.SemisimpleCover.finite_fundamentalGroup_of_finite_center
/-- info: 'TopComb.SemisimpleCover.finite_fundamentalGroup_of_finite_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.finite_fundamentalGroup_of_finite_center

#check TopComb.SemisimpleCover.compactSpace_universalCover_of_finite_center
/-- info: 'TopComb.SemisimpleCover.compactSpace_universalCover_of_finite_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.compactSpace_universalCover_of_finite_center

#check TopComb.SemisimpleCover.isClosed_center
/-- info: 'TopComb.SemisimpleCover.isClosed_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.isClosed_center

#check TopComb.SemisimpleCover.finite_center_iff
/-- info: 'TopComb.SemisimpleCover.finite_center_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.finite_center_iff

#check TopComb.SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center
/-- info: 'TopComb.SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center

#check TopComb.Torus.lift_mul
/-- info: 'TopComb.Torus.lift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.lift_mul

#check TopComb.Torus.mul_comm_of_faithfulSMul
/-- info: 'TopComb.Torus.mul_comm_of_faithfulSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.mul_comm_of_faithfulSMul

#check TopComb.Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul
/-- info: 'TopComb.Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul
