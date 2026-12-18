import TopComb.Manifold.RegularLevel

/-! # Axiom audit of the library: regular level sets

Prints the manifold structure of a regular level set of a `C^∞` map between finite-dimensional
real normed spaces, the smoothness of its inclusion and of maps into it, and its tangent spaces,
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RegularLevel.lean`. The file imports only the module of
the results it checks, not the root `TopComb`. -/

#check TopComb.Manifold.IsRegularLevel.hasStrictFDerivAt

/-- info: 'TopComb.Manifold.IsRegularLevel.hasStrictFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.hasStrictFDerivAt

#check TopComb.Manifold.IsRegularLevel.index_eq

/-- info: 'TopComb.Manifold.IsRegularLevel.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.index_eq

#check TopComb.Manifold.IsRegularLevel.isManifold

/-- info: 'TopComb.Manifold.IsRegularLevel.isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.isManifold

#check TopComb.Manifold.IsRegularLevel.contMDiff_coe

/-- info: 'TopComb.Manifold.IsRegularLevel.contMDiff_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.contMDiff_coe

#check TopComb.Manifold.IsRegularLevel.contMDiff_codRestrict

/-- info: 'TopComb.Manifold.IsRegularLevel.contMDiff_codRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.contMDiff_codRestrict

#check TopComb.Manifold.IsRegularLevel.injective_tangentMap_and_range

/-- info: 'TopComb.Manifold.IsRegularLevel.injective_tangentMap_and_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Manifold.IsRegularLevel.injective_tangentMap_and_range
