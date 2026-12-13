import TopComb.Nerve.Circular.Shift

/-! # Axiom audit of the library: the cyclic symmetry of the clique complexes `N̄(n, k)`

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/NerveShift.lean`.
The file imports only the module of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2503.19729: the shifts of `N̄(n, k)`, the
action of `ℤ/p` on `N̄(p m, k)`, equivariance of affine extensions, and zeros of equivariant
vertex maps on faces of `N̄(p m, k)`. -/

#check TopComb.OddMaps.affineExtension_smul
/-- info: 'TopComb.OddMaps.affineExtension_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.affineExtension_smul

#check TopComb.Nerve.Circular.image_add_mem_cliqueComplex
/-- info: 'TopComb.Nerve.Circular.image_add_mem_cliqueComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.image_add_mem_cliqueComplex

#check TopComb.Nerve.Circular.map_addRight_mem_cliqueComplex_iff
/-- info: 'TopComb.Nerve.Circular.map_addRight_mem_cliqueComplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.map_addRight_mem_cliqueComplex_iff

#check TopComb.Nerve.Circular.shiftAut
/-- info: 'TopComb.Nerve.Circular.shiftAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.shiftAut

#check TopComb.Nerve.Circular.shiftAction

#check TopComb.Nerve.Circular.isSimplicialAction_shiftAction
/-- info: 'TopComb.Nerve.Circular.isSimplicialAction_shiftAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.isSimplicialAction_shiftAction

#check TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull
/-- info: 'TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull
