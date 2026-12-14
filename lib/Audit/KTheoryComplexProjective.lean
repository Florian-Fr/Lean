import TopComb.KTheory.Contractible
import TopComb.KTheory.ComplexProjective
import TopComb.KTheory.ComplexProjectiveRing

/-! # Axiom audit of the library: K-theory of complex projective spaces

Prints the main results on contractible subspaces in K-theory (constant families are trivial,
`K(X, A) → K(X)` is injective and `K(X) ≅ ℤ ⊕ K(X, A)` for a contractible closed `A`) and on the
cell decomposition of `ℂP^{k+1}` (excision onto the disc bundle `D(H)` over `ℂPᵏ`, compatible with
the module structures, and `y^{k+1} = 0` in `K(ℂPᵏ)` for `y = [H] - 1`; the cap class is the
Thom class, and `K(ℂPᵏ) ≅ ℤ[y]/(y^{k+1})`), and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/KTheoryComplexProjective.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

-- A constant family of projections is trivial (KTheory/Contractible.lean).
#check @TopComb.KTheory.Proj.exists_toK_eq_natCast_of_const

/--
info: 'TopComb.KTheory.Proj.exists_toK_eq_natCast_of_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.exists_toK_eq_natCast_of_const

-- On a compact contractible space every class is its rank (KTheory/Contractible.lean).
#check @TopComb.KTheory.K.eq_rankAt_of_contractible

/--
info: 'TopComb.KTheory.K.eq_rankAt_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.K.eq_rankAt_of_contractible

-- Unitary families extend from a closed contractible subspace (KTheory/Contractible.lean).
#check @TopComb.KTheory.exists_unitary_extension_of_contractible

/--
info: 'TopComb.KTheory.exists_unitary_extension_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_unitary_extension_of_contractible

-- K(X, A) → K(X) is injective for contractible A (KTheory/Contractible.lean).
#check @TopComb.KTheory.KRel.toK_injective_of_contractible

/--
info: 'TopComb.KTheory.KRel.toK_injective_of_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.toK_injective_of_contractible

-- K(X) ≃+ ℤ × K(X, A) for contractible A (KTheory/Contractible.lean).
#check @TopComb.KTheory.KRel.contractibleSplit

/--
info: 'TopComb.KTheory.KRel.contractibleSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.contractibleSplit

-- The first component of the splitting is the rank (KTheory/Contractible.lean).
#check @TopComb.KTheory.KRel.contractibleSplit_fst

/--
info: 'TopComb.KTheory.KRel.contractibleSplit_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.contractibleSplit_fst

-- Pullback of relative classes is semilinear (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.KRel.pull_smul

/--
info: 'TopComb.KTheory.KRel.pull_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.KRel.pull_smul

-- Excision K(ℂP^{k+1}, cap) ≃+ K(D(H), S(H)) (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpExcision

/--
info: 'TopComb.KTheory.cpExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpExcision

-- Excision is compatible with the module structures (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpExcision_smul

/--
info: 'TopComb.KTheory.cpExcision_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpExcision_smul

-- Excision and restriction to the hyperplane (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.toKZero_cpExcision

/--
info: 'TopComb.KTheory.toKZero_cpExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toKZero_cpExcision

-- K(ℂP^{k+1}) ≃+ ℤ × K(D(H), S(H)) (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpCellSplit

/--
info: 'TopComb.KTheory.cpCellSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpCellSplit

-- The relative part injects into K(ℂP^{k+1}) (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpRelToK_injective

/--
info: 'TopComb.KTheory.cpRelToK_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpRelToK_injective

-- The relative part is semilinear (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpRelToK_smul

/--
info: 'TopComb.KTheory.cpRelToK_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpRelToK_smul

-- y on ℂP^{k+1} restricts to y on the hyperplane (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.pull_cpHyperplane_cpY

/--
info: 'TopComb.KTheory.pull_cpHyperplane_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_cpHyperplane_cpY

-- y vanishes on the cap (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.pull_incl_cpCap_cpY

/--
info: 'TopComb.KTheory.pull_incl_cpCap_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_incl_cpCap_cpY

-- y^{k+1} = 0 in K(ℂPᵏ) (KTheory/ComplexProjective.lean).
#check @TopComb.KTheory.cpY_pow_eq_zero

/--
info: 'TopComb.KTheory.cpY_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpY_pow_eq_zero

-- The cap class corresponds to the Thom class (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpExcision_cpCapClass

/--
info: 'TopComb.KTheory.cpExcision_cpCapClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpExcision_cpCapClass

-- The Thom class maps to -y in K(ℂP^{k+1}) (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpRelToK_thomClass

/--
info: 'TopComb.KTheory.cpRelToK_thomClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpRelToK_thomClass

-- K(ℂPᵏ) is generated by y (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.exists_cpEval_eq

/--
info: 'TopComb.KTheory.exists_cpEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_cpEval_eq

-- ℤ[y]/(y^{k+1}) → K(ℂPᵏ) is surjective (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpPolyHom_surjective

/--
info: 'TopComb.KTheory.cpPolyHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpPolyHom_surjective

-- The induction step for the relations (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.intCast_add_cpY_mul_eq_zero_iff

/--
info: 'TopComb.KTheory.intCast_add_cpY_mul_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.intCast_add_cpY_mul_eq_zero_iff

-- The relations of K(ℂPᵏ) (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpEval_eq_zero_iff

/--
info: 'TopComb.KTheory.cpEval_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpEval_eq_zero_iff

-- K(ℂPᵏ) ≅ ℤ[y]/(y^{k+1}) (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpRingEquiv

/--
info: 'TopComb.KTheory.cpRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpRingEquiv

-- The isomorphism sends y to y (KTheory/ComplexProjectiveRing.lean).
#check @TopComb.KTheory.cpRingEquiv_symm_cpY

/--
info: 'TopComb.KTheory.cpRingEquiv_symm_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cpRingEquiv_symm_cpY
