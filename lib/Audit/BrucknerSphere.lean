import TopComb.Embedding.WeakSeparation
import TopComb.Embedding.BrucknerSphere

/-! # Axiom audit of the library: Brückner's 3-sphere with eight vertices

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BrucknerSphere.lean`. -/

#check TopComb.WeakSeparation.IsWeaklySeparated.weight_eq
/-- info: 'TopComb.WeakSeparation.IsWeaklySeparated.weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSeparation.IsWeaklySeparated.weight_eq

#check TopComb.WeakSeparation.IsWeaklySeparated.isEmbedding_realizationMap
/-- info: 'TopComb.WeakSeparation.IsWeaklySeparated.isEmbedding_realizationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSeparation.IsWeaklySeparated.isEmbedding_realizationMap

#check TopComb.WeakSeparation.isClosedWeakPseudomanifold_ofFacets
/-- info: 'TopComb.WeakSeparation.isClosedWeakPseudomanifold_ofFacets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeakSeparation.isClosedWeakPseudomanifold_ofFacets

#check TopComb.Bruckner.pair_mem_sphere
/-- info: 'TopComb.Bruckner.pair_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bruckner.pair_mem_sphere

#check TopComb.Bruckner.nonempty_homeomorph_sphere
/-- info: 'TopComb.Bruckner.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bruckner.nonempty_homeomorph_sphere

#check TopComb.Bruckner.isWeaklySeparated
/-- info: 'TopComb.Bruckner.isWeaklySeparated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bruckner.isWeaklySeparated

#check TopComb.Bruckner.isClosedEmbedding_realizationMap
/-- info: 'TopComb.Bruckner.isClosedEmbedding_realizationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bruckner.isClosedEmbedding_realizationMap

#check TopComb.Bruckner.not_strictly_supported
/-- info: 'TopComb.Bruckner.not_strictly_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Bruckner.not_strictly_supported
