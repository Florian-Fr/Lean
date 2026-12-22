module

import TopComb.Homology.RelativeSuspension

/-! # Axiom audit of the suspension of pairs

Prints the main results of `Homology/RelativeSuspension.lean` (the product with the canonical class
of `H₁(I, ∂I)` in singular homology, used for T. tom Dieck, *Transformation Groups*, II(3.6)–(3.9))
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/RelativeSuspension.lean`.
-/

#check @TopComb.RelativeSuspension.chain_formula

/--
info: 'TopComb.RelativeSuspension.chain_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.chain_formula

#check @TopComb.RelativeSuspension.liftCycles_suspension_δ

/--
info: 'TopComb.RelativeSuspension.liftCycles_suspension_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.liftCycles_suspension_δ

#check @TopComb.RelativeSuspension.singularHomologyπ_suspension_δ

/--
info: 'TopComb.RelativeSuspension.singularHomologyπ_suspension_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.singularHomologyπ_suspension_δ

#check @TopComb.RelativeSuspension.suspension_comp_outerTriple_δ

/--
info: 'TopComb.RelativeSuspension.suspension_comp_outerTriple_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.suspension_comp_outerTriple_δ

#check @TopComb.RelativeSuspension.suspension_naturality

/--
info: 'TopComb.RelativeSuspension.suspension_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.suspension_naturality

#check @TopComb.RelativeSuspension.suspension_triple_δ

/--
info: 'TopComb.RelativeSuspension.suspension_triple_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.suspension_triple_δ

#check @TopComb.RelativeSuspension.isIso_suspension

/--
info: 'TopComb.RelativeSuspension.isIso_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSuspension.isIso_suspension

#check @TopComb.singularHomology_hom_ext

/--
info: 'TopComb.singularHomology_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomology_hom_ext
