module

import TopComb.Index.CarrierExtension
import TopComb.Index.TopologicalHall

/-! # Axiom audit of the library: equivariant maps with connected carriers, topological Hall

Prints the principal statements of `TopComb/Index/CarrierExtension.lean` and
`TopComb/Index/TopologicalHall.lean` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/TopologicalHall.lean`. -/

#check TopComb.CarrierExtension.exists_ballHomeomorph
/-- info: 'TopComb.CarrierExtension.exists_ballHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CarrierExtension.exists_ballHomeomorph

#check TopComb.CarrierExtension.exists_extension_face
/-- info: 'TopComb.CarrierExtension.exists_extension_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CarrierExtension.exists_extension_face

#check TopComb.CarrierExtension.exists_equivariant
/-- info: 'TopComb.CarrierExtension.exists_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CarrierExtension.exists_equivariant

#check TopComb.TopologicalHall.crossCx
/-- info: 'TopComb.TopologicalHall.crossCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalHall.crossCx

#check TopComb.TopologicalHall.crossPoint_neg
/-- info: 'TopComb.TopologicalHall.crossPoint_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalHall.crossPoint_neg

#check TopComb.TopologicalHall.isConnBelow_carrier
/-- info: 'TopComb.TopologicalHall.isConnBelow_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalHall.isConnBelow_carrier

#check TopComb.TopologicalHall.exists_equivariant_map_of_hallCondition
/-- info: 'TopComb.TopologicalHall.exists_equivariant_map_of_hallCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalHall.exists_equivariant_map_of_hallCondition

#check TopComb.TopologicalHall.exists_image_eq_univ
/-- info: 'TopComb.TopologicalHall.exists_image_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalHall.exists_image_eq_univ
