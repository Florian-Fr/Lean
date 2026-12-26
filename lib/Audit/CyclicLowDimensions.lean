import TopComb.Cyclic.LowDimensions

/-! Axiom checks for `TopComb.Cyclic.LowDimensions`. -/

#check TopComb.Cyclic.exists_map_of_weights

/--
info: 'TopComb.Cyclic.exists_map_of_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cyclic.exists_map_of_weights

#check TopComb.Cyclic.exists_map_of_odd

/--
info: 'TopComb.Cyclic.exists_map_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cyclic.exists_map_of_odd

#check TopComb.exists_cyclic_equivariant_map

/--
info: 'TopComb.exists_cyclic_equivariant_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cyclic_equivariant_map
