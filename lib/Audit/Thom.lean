import TopComb.KTheory.Thom
import TopComb.KTheory.Clutching.TwistedNu

/-! # Axiom audit of the library: the Thom class of a complex line bundle

Prints the generation theorem for `K(D(V), S(V))` of a complex line bundle `V` over a compact
Hausdorff space, the restriction of the Thom class to the zero section, the Gysin sequence and
the bijectivity of the Thom homomorphism, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Thom.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

-- The Thom class of a line bundle (KTheory/Clutching/TwistedLinear.lean).
#check TopComb.KTheory.thomClass

-- Linear clutching functions over S(V) lie in the image of the Thom homomorphism
-- (KTheory/Clutching/TwistedLinear.lean).
#check TopComb.KTheory.SMap.cls_mem_range_of_linear

/--
info: 'TopComb.KTheory.SMap.cls_mem_range_of_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.cls_mem_range_of_linear

-- Polynomial clutching functions over S(V) (KTheory/Clutching/TwistedPoly.lean).
#check TopComb.KTheory.SMap.cls_mem_range_of_matPoly

/--
info: 'TopComb.KTheory.SMap.cls_mem_range_of_matPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.cls_mem_range_of_matPoly

-- Every injective clutching function over S(V) (KTheory/Clutching/TwistedPoly.lean).
#check TopComb.KTheory.SMap.cls_mem_range

/--
info: 'TopComb.KTheory.SMap.cls_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.cls_mem_range

-- The Thom class restricts to 1 - [V] on the zero section (KTheory/Thom.lean).
#check TopComb.KTheory.toKZero_thomClass

/--
info: 'TopComb.KTheory.toKZero_thomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toKZero_thomClass

-- Generation: every element of K(D(V), S(V)) is π^* a · λ_V (KTheory/Thom.lean).
#check TopComb.KTheory.exists_eq_smul_thomClass

/--
info: 'TopComb.KTheory.exists_eq_smul_thomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_smul_thomClass

-- The Thom homomorphism is surjective (KTheory/Thom.lean).
#check TopComb.KTheory.thomHom_surjective

/--
info: 'TopComb.KTheory.thomHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.thomHom_surjective

-- The Gysin sequence of a line bundle (KTheory/Thom.lean).
#check TopComb.KTheory.pull_sphereProj_eq_zero_iff_of_isLine

/--
info: 'TopComb.KTheory.pull_sphereProj_eq_zero_iff_of_isLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_sphereProj_eq_zero_iff_of_isLine

-- Homotopy invariance of the Riesz invariant of linear clutching functions
-- (KTheory/Clutching/TwistedNu.lean).
#check TopComb.KTheory.SMap.nuLin_eq_of_homotopy

/--
info: 'TopComb.KTheory.SMap.nuLin_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.nuLin_eq_of_homotopy

-- The Riesz invariant of the clutching data of R · λ_V is [R] (KTheory/Clutching/TwistedNu.lean).
#check TopComb.KTheory.SMap.nuLin_thetaSIso

/--
info: 'TopComb.KTheory.SMap.nuLin_thetaSIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.nuLin_thetaSIso

-- The Riesz invariant of (v ⊗ W) ⊕ (1 - q) (KTheory/Clutching/TwistedNu.lean).
#check TopComb.KTheory.SMap.nuLin_thetaExt

/--
info: 'TopComb.KTheory.SMap.nuLin_thetaExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.nuLin_thetaExt

-- Linear clutching functions are those of fibre degree at most one
-- (KTheory/Clutching/TwistedDegree.lean).
#check TopComb.KTheory.SMap.isLin_iff

/--
info: 'TopComb.KTheory.SMap.isLin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.isLin_iff

-- The Riesz invariant along homotopies of tame order (KTheory/Clutching/TwistedReduce.lean).
#check TopComb.KTheory.SMap.nuLin_eq_of_chain_htame

/--
info: 'TopComb.KTheory.SMap.nuLin_eq_of_chain_htame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.nuLin_eq_of_chain_htame

-- The Riesz invariant along continuous homotopies of linear data
-- (KTheory/Clutching/TwistedReduce.lean).
#check TopComb.KTheory.SMap.nuLin_eq_of_joined_true

/--
info: 'TopComb.KTheory.SMap.nuLin_eq_of_joined_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.SMap.nuLin_eq_of_joined_true

-- The Thom homomorphism is injective (KTheory/Thom.lean).
#check TopComb.KTheory.thomHom_injective

/--
info: 'TopComb.KTheory.thomHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.thomHom_injective

-- The Thom homomorphism is bijective (KTheory/Thom.lean).
#check TopComb.KTheory.thomHom_bijective

/--
info: 'TopComb.KTheory.thomHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.thomHom_bijective
