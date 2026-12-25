import TopComb.WreathSquare.HomologyBasis

/-! # Axiom audit of the library: the homology of `(X × X × S^k)/±`

Prints the theorems on the pairing of the total cohomology and the total homology with coefficients
in `𝔽₂`, on the homology classes of `(X × X × S^k)/±`, on the additive basis of its homology and on
the surjectivity of the induced maps (Theorem 3.7 and Corollary 3.9 of arXiv:2004.12350), and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/WreathSquareHomology.lean`. The file imports only the
module of the results it checks, not the root `TopComb`. -/

-- The pairing of the total cohomology and the total homology (Cohomology/ModTwo/HomologyPairing.lean).
#check TopComb.basisOfPairing_apply

/-- info: 'TopComb.basisOfPairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basisOfPairing_apply

#check TopComb.Height.evalRing_injective

/-- info: 'TopComb.Height.evalRing_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_injective

#check TopComb.Height.evalRing_flip_injective

/-- info: 'TopComb.Height.evalRing_flip_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_flip_injective

#check TopComb.Height.evalRing_pushSum

/-- info: 'TopComb.Height.evalRing_pushSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_pushSum

#check TopComb.Height.evalRing_crossSum

/-- info: 'TopComb.Height.evalRing_crossSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_crossSum

#check TopComb.Height.evalRing_capSum

/-- info: 'TopComb.Height.evalRing_capSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_capSum

#check TopComb.Height.surjective_pushHomology_iff_injective_pull

/-- info: 'TopComb.Height.surjective_pushHomology_iff_injective_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.surjective_pushHomology_iff_injective_pull

#check TopComb.Height.evalRing_dualCohomologyBasis

/-- info: 'TopComb.Height.evalRing_dualCohomologyBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.evalRing_dualCohomologyBasis

#check TopComb.Height.homologyBasisOfDual_apply

/-- info: 'TopComb.Height.homologyBasisOfDual_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.homologyBasisOfDual_apply

#check TopComb.Height.exists_homologySum_of_dual

/-- info: 'TopComb.Height.exists_homologySum_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.exists_homologySum_of_dual


-- The homology classes of (X × X × S^k)/± (WreathSquare/HomologyClasses.lean).
#check TopComb.WreathSquare.evalRing_powerOp_fibreHomology

/-- info: 'TopComb.WreathSquare.evalRing_powerOp_fibreHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_powerOp_fibreHomology

#check TopComb.WreathSquare.evalRing_transferClass_fibreHomology

/-- info: 'TopComb.WreathSquare.evalRing_transferClass_fibreHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_transferClass_fibreHomology

#check TopComb.WreathSquare.evalRing_powerOp_sphereHomology

/-- info: 'TopComb.WreathSquare.evalRing_powerOp_sphereHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_powerOp_sphereHomology

#check TopComb.WreathSquare.evalRing_transferClass_sphereHomology

/-- info: 'TopComb.WreathSquare.evalRing_transferClass_sphereHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_transferClass_sphereHomology

#check TopComb.WreathSquare.exists_isSquareClass

/-- info: 'TopComb.WreathSquare.exists_isSquareClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_isSquareClass

#check TopComb.WreathSquare.IsSquareClass.unique

/-- info: 'TopComb.WreathSquare.IsSquareClass.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.IsSquareClass.unique

#check TopComb.WreathSquare.squareClass_zero

/-- info: 'TopComb.WreathSquare.squareClass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.squareClass_zero

#check TopComb.WreathSquare.capSum_squareClass_succ

/-- info: 'TopComb.WreathSquare.capSum_squareClass_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.capSum_squareClass_succ

#check TopComb.WreathSquare.evalRing_transferRing_squareClass

/-- info: 'TopComb.WreathSquare.evalRing_transferRing_squareClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_transferRing_squareClass

#check TopComb.WreathSquare.exists_squareClass_eq_hcls

/-- info: 'TopComb.WreathSquare.exists_squareClass_eq_hcls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_squareClass_eq_hcls


-- Theorem 3.7 and Corollary 3.9 of arXiv:2004.12350 (WreathSquare/HomologyBasis.lean).
#check TopComb.WreathSquare.homologyBasis_apply

/-- info: 'TopComb.WreathSquare.homologyBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homologyBasis_apply

#check TopComb.WreathSquare.homologyBasis_inl

/-- info: 'TopComb.WreathSquare.homologyBasis_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homologyBasis_inl

#check TopComb.WreathSquare.homologyBasis_inr_zero

/-- info: 'TopComb.WreathSquare.homologyBasis_inr_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homologyBasis_inr_zero

#check TopComb.WreathSquare.homologyBasis_inr_one

/-- info: 'TopComb.WreathSquare.homologyBasis_inr_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.homologyBasis_inr_one

#check TopComb.WreathSquare.evalRing_powerBasis_homologyBasis

/-- info: 'TopComb.WreathSquare.evalRing_powerBasis_homologyBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.evalRing_powerBasis_homologyBasis

#check TopComb.WreathSquare.exists_homologyBasis_eq_hcls

/-- info: 'TopComb.WreathSquare.exists_homologyBasis_eq_hcls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.exists_homologyBasis_eq_hcls

#check TopComb.WreathSquare.surjective_pushHomology_map

/-- info: 'TopComb.WreathSquare.surjective_pushHomology_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.surjective_pushHomology_map
