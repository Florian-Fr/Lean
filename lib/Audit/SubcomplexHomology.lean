import TopComb.Simplicial.SubcomplexHomology
/-! # Axiom audit of the library: homology of the inclusion of a subcomplex

Prints the main results of `TopComb/Simplicial/SubcomplexHomology.lean` (for complexes `K ≤ L`, a
bijection of reduced simplicial homology of set-indexed chains induced by the inclusion gives a
bijection of the homology of TauCeti's ordered chain complexes and of the singular homology of the
realizations), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/SubcomplexHomology.lean`.
The file imports only the module of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.toSet_map_inclusion
/-- info: 'TopComb.SetChain.toSet_map_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.toSet_map_inclusion

#check @TopComb.SetChain.redHomInclusion_homClass
/-- info: 'TopComb.SetChain.redHomInclusion_homClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.redHomInclusion_homClass

#check @TopComb.SetChain.bijective_homologyMap_inclusion
/-- info: 'TopComb.SetChain.bijective_homologyMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bijective_homologyMap_inclusion

#check @TopComb.SetChain.bijective_singularHomologyMap_inclusion
/-- info: 'TopComb.SetChain.bijective_singularHomologyMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bijective_singularHomologyMap_inclusion
