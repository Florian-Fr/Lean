import TopComb.Index.FadellHusseini.Linear
import TopComb.Index.FadellHusseini.Ideal
import TopComb.Index.FadellHusseini.Euler
import TopComb.Index.FadellHusseini.Covering
import TopComb.Index.FadellHusseini.Spheres
import TopComb.Index.FadellHusseini.VolovikovIndex

/-! # Axiom audit of the Fadell–Husseini ideal and Volovikov's index

Prints the main results of `Index/FadellHusseini/` (the Fadell–Husseini ideal of a
`(ℤ/2)^k`-space with `𝔽₂` coefficients, its value on products of spheres, and Volovikov's index)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/FadellHusseini.lean`. -/

-- Degree-one classes add along products of characters (Index/FadellHusseini/Linear.lean).
#check TopComb.FadellHusseini.pb_classifyingSpaceMap_mul

/-- info: 'TopComb.FadellHusseini.pb_classifyingSpaceMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.pb_classifyingSpaceMap_mul

-- The index ideal is the preimage of ker π^* (Index/FadellHusseini/Ideal.lean).
#check TopComb.FadellHusseini.mem_index_iff_pullTotal

/-- info: 'TopComb.FadellHusseini.mem_index_iff_pullTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.mem_index_iff_pullTotal

-- Monotonicity of the index ideal (Index/FadellHusseini/Ideal.lean).
#check TopComb.FadellHusseini.index_anti

/-- info: 'TopComb.FadellHusseini.index_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.index_anti

-- Euler classes of character sums lie in the index (Index/FadellHusseini/Euler.lean).
#check TopComb.FadellHusseini.euler_mem_index

/-- info: 'TopComb.FadellHusseini.euler_mem_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.euler_mem_index

-- Products of quotient coverings (Index/FadellHusseini/Covering.lean).
#check TopComb.IsQuotientCoveringMap.pi

/-- info: 'TopComb.IsQuotientCoveringMap.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsQuotientCoveringMap.pi

-- Change of group for quotient coverings (Index/FadellHusseini/Covering.lean).
#check TopComb.IsQuotientCoveringMap.of_monoidHom

/-- info: 'TopComb.IsQuotientCoveringMap.of_monoidHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsQuotientCoveringMap.of_monoidHom

-- Index of a product of spheres (Index/FadellHusseini/Spheres.lean).
#check TopComb.FadellHusseini.index_spheres

/-- info: 'TopComb.FadellHusseini.index_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.index_spheres

-- The index of a point is 0 (Index/FadellHusseini/Spheres.lean).
#check TopComb.FadellHusseini.index_punit

/-- info: 'TopComb.FadellHusseini.index_punit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.index_punit

-- Evaluation p ↦ p(u) is injective (Index/FadellHusseini/Spheres.lean).
#check TopComb.FadellHusseini.classOf_eq_zero_iff

/-- info: 'TopComb.FadellHusseini.classOf_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.classOf_eq_zero_iff

-- Volovikov's index is monotone (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.volovikovIndex_anti

/-- info: 'TopComb.Volovikov.volovikovIndex_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_anti

-- 1 ≤ i_G(X) for nonempty X (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.one_le_volovikovIndex

/-- info: 'TopComb.Volovikov.one_le_volovikovIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.one_le_volovikovIndex

-- d + 2 ≤ i_G(X) for d-connected X (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.le_volovikovIndex_of_isNConnected

/-- info: 'TopComb.Volovikov.le_volovikovIndex_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.le_volovikovIndex_of_isNConnected

-- Upper bound from characters (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.volovikovIndex_le_of_characters

/-- info: 'TopComb.Volovikov.volovikovIndex_le_of_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_le_of_characters

-- Exact value from characters (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.volovikovIndex_eq_of_characters

/-- info: 'TopComb.Volovikov.volovikovIndex_eq_of_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_eq_of_characters

-- i_{Z/2}(S^n) = n + 1 (Index/FadellHusseini/VolovikovIndex.lean).
#check TopComb.Volovikov.volovikovIndex_sphere

/-- info: 'TopComb.Volovikov.volovikovIndex_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.volovikovIndex_sphere
