import TopComb.PosetTowers.Tower

/-! # Projective implicit representations for poset towers -/

#check TopComb.PosetTowers.Grading.pointwise
/-- info: 'TopComb.PosetTowers.Grading.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Grading.pointwise

#check TopComb.PosetTowers.Grading.sum
/-- info: 'TopComb.PosetTowers.Grading.sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Grading.sum

#check TopComb.PosetTowers.Grading.extend_basis
/-- info: 'TopComb.PosetTowers.Grading.extend_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Grading.extend_basis

#check TopComb.PosetTowers.Grading.factor
/-- info: 'TopComb.PosetTowers.Grading.factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Grading.factor

#check TopComb.PosetTowers.Generators.ofFinite
/-- info: 'TopComb.PosetTowers.Generators.ofFinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Generators.ofFinite

#check TopComb.PosetTowers.Generators.resolve
/-- info: 'TopComb.PosetTowers.Generators.resolve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Generators.resolve

#check TopComb.PosetTowers.Resolution.ofFinite
/-- info: 'TopComb.PosetTowers.Resolution.ofFinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Resolution.ofFinite

#check TopComb.PosetTowers.Lifts.nonempty
/-- info: 'TopComb.PosetTowers.Lifts.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.nonempty

#check TopComb.PosetTowers.Lifts.correction
/-- info: 'TopComb.PosetTowers.Lifts.correction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.correction

#check TopComb.PosetTowers.Lifts.ofFinite
/-- info: 'TopComb.PosetTowers.Lifts.ofFinite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.ofFinite

#check TopComb.PosetTowers.Lifts.lower_eq_row
/-- info: 'TopComb.PosetTowers.Lifts.lower_eq_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.lower_eq_row

#check TopComb.PosetTowers.Lifts.relations_zero
/-- info: 'TopComb.PosetTowers.Lifts.relations_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.relations_zero

#check TopComb.PosetTowers.Lifts.cycleProjection_onto
/-- info: 'TopComb.PosetTowers.Lifts.cycleProjection_onto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.cycleProjection_onto

#check TopComb.PosetTowers.Lifts.cycleProjection_exact
/-- info: 'TopComb.PosetTowers.Lifts.cycleProjection_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Lifts.cycleProjection_exact

#check TopComb.PosetTowers.Correction.toCycle_comm
/-- info: 'TopComb.PosetTowers.Correction.toCycle_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.toCycle_comm

#check TopComb.PosetTowers.Correction.upper_val
/-- info: 'TopComb.PosetTowers.Correction.upper_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.upper_val

#check TopComb.PosetTowers.Correction.upper_zero
/-- info: 'TopComb.PosetTowers.Correction.upper_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.upper_zero

#check TopComb.PosetTowers.Correction.homology_exact
/-- info: 'TopComb.PosetTowers.Correction.homology_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.homology_exact

#check TopComb.PosetTowers.Correction.homologyIso
/-- info: 'TopComb.PosetTowers.Correction.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.homologyIso

#check TopComb.PosetTowers.Correction.comparison
/-- info: 'TopComb.PosetTowers.Correction.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.comparison

#check TopComb.PosetTowers.Correction.isPiRep
/-- info: 'TopComb.PosetTowers.Correction.isPiRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Correction.isPiRep

#check TopComb.PosetTowers.Segment.exists_piRep
/-- info: 'TopComb.PosetTowers.Segment.exists_piRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Segment.exists_piRep

#check TopComb.PosetTowers.Tower.chains_finite
/-- info: 'TopComb.PosetTowers.Tower.chains_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Tower.chains_finite

#check TopComb.PosetTowers.Tower.representation_spec
/-- info: 'TopComb.PosetTowers.Tower.representation_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Tower.representation_spec

#check TopComb.PosetTowers.Tower.homology_iso
/-- info: 'TopComb.PosetTowers.Tower.homology_iso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetTowers.Tower.homology_iso
