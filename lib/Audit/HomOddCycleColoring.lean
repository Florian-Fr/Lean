import TopComb.Index.HomOddCycleColoring

/-! # Axiom audit of the library: Stiefel–Whitney classes of Hom complexes of odd cycles

Source: C. Schultz, *A short proof of `w₁ⁿ(Hom(C_{2r+1}, K_{n+2})) = 0` for all `n` and a graph
colouring theorem by Babson and Kozlov*, arXiv:math/0507346. Each result is checked to depend on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/HomOddCycleColoring.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.3.
#check TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph

/-- info: 'TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph

-- Theorem 1.4.
#check TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero

/-- info: 'TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero

-- Theorem 1.1.
#check TopComb.HomComplex.not_colorable_of_connGE_oddCycle

/-- info: 'TopComb.HomComplex.not_colorable_of_connGE_oddCycle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.not_colorable_of_connGE_oddCycle

-- The heights of the complexes for a cycle and for an edge.
#check TopComb.HomComplex.ht_oddCycle_add_one_le

/-- info: 'TopComb.HomComplex.ht_oddCycle_add_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.ht_oddCycle_add_one_le
