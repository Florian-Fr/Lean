import TopComb.Simplicial.CategoricalCoproduct

/-! Axiom audit of the coproduct of abstract simplicial complexes -/

/--
info: 'TopComb.mem_simplicialSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_simplicialSum

/--
info: 'TopComb.SimplicialComplexCat.isColimitSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.isColimitSum
