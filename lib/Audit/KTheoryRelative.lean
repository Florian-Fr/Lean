import TopComb.KTheory.Relative
import TopComb.KTheory.Excision
import TopComb.KTheory.DiscBundle

/-! # Axiom audit of the library: relative K-groups

Prints the main results on the relative K-groups `K(X, A)` defined by difference elements (the map
to `K X` and half-exactness, pullback, the `K X`-module structure, inverses, excision for closed
covers, and the pair of disc and sphere bundles of a vector bundle), and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/KTheoryRelative.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- Half-exactness of K(X, A) → K(X) → K(A) (KTheory/Relative.lean).
#check @TopComb.KTheory.KRel.range_toK

/--
info: 'TopComb.KTheory.KRel.range_toK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.range_toK

-- Pullback of relative classes is functorial (KTheory/Relative.lean).
#check @TopComb.KTheory.KRel.pull_comp

/--
info: 'TopComb.KTheory.KRel.pull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.pull_comp

-- The map K(X, A) → K(X) is K(X)-linear (KTheory/Relative.lean).
#check @TopComb.KTheory.KRel.toK_smul

/--
info: 'TopComb.KTheory.KRel.toK_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.toK_smul

-- Inverses of difference elements (KTheory/Excision.lean).
#check @TopComb.KTheory.Triple.isTrivial_sum_neg

/--
info: 'TopComb.KTheory.Triple.isTrivial_sum_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Triple.isTrivial_sum_neg

-- Negation of classes (KTheory/Excision.lean).
#check @TopComb.KTheory.Triple.cls_neg

/--
info: 'TopComb.KTheory.Triple.cls_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Triple.cls_neg

-- Every relative class is one difference element (KTheory/Excision.lean).
#check @TopComb.KTheory.KRel.exists_eq_cls

/--
info: 'TopComb.KTheory.KRel.exists_eq_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.exists_eq_cls

-- Vanishing of classes (KTheory/Excision.lean).
#check @TopComb.KTheory.Triple.cls_eq_zero_iff

/--
info: 'TopComb.KTheory.Triple.cls_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Triple.cls_eq_zero_iff

-- Extension of isometric embeddings (KTheory/Excision.lean).
#check @TopComb.KTheory.exists_partialIsometry_extension

/--
info: 'TopComb.KTheory.exists_partialIsometry_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_partialIsometry_extension

-- Excision for closed covers (KTheory/Excision.lean).
#check @TopComb.KTheory.KRel.excision

/--
info: 'TopComb.KTheory.KRel.excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.excision

-- The excision map on classes (KTheory/Excision.lean).
#check @TopComb.KTheory.KRel.excision_cls

/--
info: 'TopComb.KTheory.KRel.excision_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.excision_cls

-- K(X) ≃+* K(D(V)) (KTheory/DiscBundle.lean).
#check @TopComb.KTheory.Proj.discRingEquiv

/--
info: 'TopComb.KTheory.Proj.discRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.discRingEquiv

-- Exactness of K(D(V), S(V)) → K(X) → K(S(V)) (KTheory/DiscBundle.lean).
#check @TopComb.KTheory.Proj.range_toKZero

/--
info: 'TopComb.KTheory.Proj.range_toKZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.range_toKZero

-- The same, elementwise (KTheory/DiscBundle.lean).
#check @TopComb.KTheory.Proj.pull_sphereProj_eq_zero_iff

/--
info: 'TopComb.KTheory.Proj.pull_sphereProj_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.pull_sphereProj_eq_zero_iff

-- K(X)-linearity of K(D(V), S(V)) → K(X) (KTheory/DiscBundle.lean).
#check @TopComb.KTheory.Proj.toKZero_smul

/--
info: 'TopComb.KTheory.Proj.toKZero_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.toKZero_smul
