import TopComb.InvariantTheory.RegularBundleInfinite

/-! # Axiom audit of the library: the regular representation of `(ℤ/2)^m` over `(ℝP^∞)^m`

Prints the theorems on the cohomology ring of `(ℝP^∞)^m` with coefficients in `𝔽₂` and on the total
Stiefel–Whitney class of the regular representation of `(ℤ/2)^m` over this space (Theorem 7.15 of
arXiv:2004.12350), and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RegularRepresentationInfinite.lean`. The file imports
only the module of the results it checks, not the root `TopComb`. -/

-- The cohomology ring of (ℝP^∞)^m (InvariantTheory/ProjectivePolynomialRing.lean).
#check TopComb.Height.DoubleCover.exists_smul_mono_w₁

/-- info: 'TopComb.Height.DoubleCover.exists_smul_mono_w₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.exists_smul_mono_w₁

#check TopComb.Height.DoubleCover.mono_w₁_ne_zero

/-- info: 'TopComb.Height.DoubleCover.mono_w₁_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.mono_w₁_ne_zero

#check TopComb.Height.DoubleCover.basisOfContractible_apply

/-- info: 'TopComb.Height.DoubleCover.basisOfContractible_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.basisOfContractible_apply

#check TopComb.Height.linearIndependent_prod_pullRing

/-- info: 'TopComb.Height.linearIndependent_prod_pullRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.linearIndependent_prod_pullRing

#check TopComb.Height.infiniteProjectiveEquiv_apply

/-- info: 'TopComb.Height.infiniteProjectiveEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.infiniteProjectiveEquiv_apply

#check TopComb.Height.bijective_aeval_infiniteProjectiveClass

/-- info: 'TopComb.Height.bijective_aeval_infiniteProjectiveClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.bijective_aeval_infiniteProjectiveClass

#check TopComb.Height.eq_zero_of_pullRing_projective

/-- info: 'TopComb.Height.eq_zero_of_pullRing_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.eq_zero_of_pullRing_projective


-- Theorem 7.15 of arXiv:2004.12350 over (ℝP^∞)^m (InvariantTheory/RegularBundleInfinite.lean).
#check TopComb.InvariantTheory.LineCover.pullRing_classifyingMap

/-- info: 'TopComb.InvariantTheory.LineCover.pullRing_classifyingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.LineCover.pullRing_classifyingMap

#check TopComb.InvariantTheory.pullRing_classifyingMapPi

/-- info: 'TopComb.InvariantTheory.pullRing_classifyingMapPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.pullRing_classifyingMapPi

#check TopComb.InvariantTheory.pullRing_regularClass

/-- info: 'TopComb.InvariantTheory.pullRing_regularClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.pullRing_regularClass

#check TopComb.InvariantTheory.pullRing_aeval_dicksonInvariant

/-- info: 'TopComb.InvariantTheory.pullRing_aeval_dicksonInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.pullRing_aeval_dicksonInvariant

#check TopComb.InvariantTheory.eq_of_pullRing_canonicalLineCovers

/-- info: 'TopComb.InvariantTheory.eq_of_pullRing_canonicalLineCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.eq_of_pullRing_canonicalLineCovers

#check TopComb.InvariantTheory.eq_regularClass

/-- info: 'TopComb.InvariantTheory.eq_regularClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvariantTheory.eq_regularClass
