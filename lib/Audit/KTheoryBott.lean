import TopComb.KTheory.Bott

/-!
# Axiom audit of product Bott periodicity

Checks the basis `1, [H] - 1` of `K(X × S²)`, the corresponding additive equivalence,
uniqueness and naturality, the relative difference homomorphism used to detect coefficients,
and its value on `[H] - 1`, the Thom class of the trivial line bundle.
Run with `lake env lean -DwarningAsError=true Audit/KTheoryBott.lean`.
-/

#check TopComb.KTheory.differenceHom
#check TopComb.KTheory.differenceHom_mul_pull

/--
info: 'TopComb.KTheory.differenceHom_mul_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.differenceHom_mul_pull

#check TopComb.KTheory.Bott.detector_bottK_sub_one

/--
info: 'TopComb.KTheory.Bott.detector_bottK_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Bott.detector_bottK_sub_one

#check TopComb.KTheory.bottSplitHom
#check TopComb.KTheory.bottSplitHom_bijective

/--
info: 'TopComb.KTheory.bottSplitHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottSplitHom_bijective

#check TopComb.KTheory.bottSplitEquiv

/--
info: 'TopComb.KTheory.bottSplitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottSplitEquiv

#check TopComb.KTheory.bottSplit_unique

/--
info: 'TopComb.KTheory.bottSplit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottSplit_unique

#check TopComb.KTheory.bottSplitHom_natural

/--
info: 'TopComb.KTheory.bottSplitHom_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottSplitHom_natural

#check TopComb.KTheory.bottK_sub_one_sq

/--
info: 'TopComb.KTheory.bottK_sub_one_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottK_sub_one_sq
