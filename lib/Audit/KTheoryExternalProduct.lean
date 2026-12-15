import TopComb.KTheory.BottTensor

/-!
# Axiom audit of external products and Bott periodicity

The external-product map, its naturality, and the two-sphere ring isomorphism.
Each guarded declaration depends only on the three standard axioms.
-/

#check @TopComb.KTheory.externalProduct

/--
info: 'TopComb.KTheory.externalProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.externalProduct

#check @TopComb.KTheory.externalProduct_toK

/--
info: 'TopComb.KTheory.externalProduct_toK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.externalProduct_toK

#check @TopComb.KTheory.externalProduct_natural

/--
info: 'TopComb.KTheory.externalProduct_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.externalProduct_natural

#check @TopComb.KTheory.sphereBott_sq

/--
info: 'TopComb.KTheory.sphereBott_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.sphereBott_sq

#check @TopComb.KTheory.exists_eq_intCast_add_intCast_mul_sphereBott

/--
info: 'TopComb.KTheory.exists_eq_intCast_add_intCast_mul_sphereBott' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_intCast_add_intCast_mul_sphereBott

#check @TopComb.KTheory.exists_eq_tmul_one_add_tmul_sphereBott

/--
info: 'TopComb.KTheory.exists_eq_tmul_one_add_tmul_sphereBott' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_tmul_one_add_tmul_sphereBott

#check @TopComb.KTheory.externalProduct_sphere_surjective

/--
info: 'TopComb.KTheory.externalProduct_sphere_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.externalProduct_sphere_surjective

#check @TopComb.KTheory.externalProduct_sphere_bijective

/--
info: 'TopComb.KTheory.externalProduct_sphere_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.externalProduct_sphere_bijective

#check @TopComb.KTheory.bottTensorEquiv

/--
info: 'TopComb.KTheory.bottTensorEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottTensorEquiv

#check @TopComb.KTheory.bottTensorEquiv_tmul

/--
info: 'TopComb.KTheory.bottTensorEquiv_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottTensorEquiv_tmul

#check @TopComb.KTheory.bottTensorEquiv_natural

/--
info: 'TopComb.KTheory.bottTensorEquiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottTensorEquiv_natural
