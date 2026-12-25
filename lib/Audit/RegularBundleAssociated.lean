import TopComb.InvariantTheory.RegularBundleAssociated

/-! # Axiom audit of the library: the bundle associated to the regular representation of `(ℤ/2)^m`

Prints the theorems on the total space of a bundle that is associated to a representation, and on
the comparison of the bundle `regularBundle` with the bundle associated to the regular
representation of `(ℤ/2)^m` (Section 7.2.2 of arXiv:2004.12350), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/RegularBundleAssociated.lean`. The file imports
only the module of the results it checks, not the root `TopComb`. -/

-- The total space of an associated bundle (StiefelWhitney/AssociatedTotalSpace.lean).
#check TopComb.ProjectionBundle.FiberFrame.homeomorph

/-- info: 'TopComb.ProjectionBundle.FiberFrame.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.FiberFrame.homeomorph

#check TopComb.ProjectionBundle.FiberFrame.homeomorph_mk

/-- info: 'TopComb.ProjectionBundle.FiberFrame.homeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.FiberFrame.homeomorph_mk

#check TopComb.ProjectionBundle.regularRepEquiv_regularRep

/-- info: 'TopComb.ProjectionBundle.regularRepEquiv_regularRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.regularRepEquiv_regularRep

#check TopComb.ProjectionBundle.OrthonormalFrame.fiberFrame

/-- info: 'TopComb.ProjectionBundle.OrthonormalFrame.fiberFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.OrthonormalFrame.fiberFrame


-- The bundle of the regular representation (InvariantTheory/RegularBundleAssociated.lean).
#check TopComb.InvariantTheory.ProductCover.isOpenQuotientMap_base

/-- info: 'TopComb.InvariantTheory.ProductCover.isOpenQuotientMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.ProductCover.isOpenQuotientMap_base

#check TopComb.InvariantTheory.ProductCover.base_eq_iff

/-- info: 'TopComb.InvariantTheory.ProductCover.base_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.ProductCover.base_eq_iff

#check TopComb.InvariantTheory.homeomorphRegularBundle

/-- info: 'TopComb.InvariantTheory.homeomorphRegularBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.homeomorphRegularBundle

#check TopComb.InvariantTheory.homeomorphRegularBundle_mk

/-- info: 'TopComb.InvariantTheory.homeomorphRegularBundle_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.homeomorphRegularBundle_mk
