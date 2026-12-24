import TopComb.AcyclicCat.QuotientRestriction
import TopComb.AcyclicCat.QuotientSubdivision
import TopComb.AcyclicCat.QuotientLevels
import TopComb.AcyclicCat.QuotientSmallPosets
import TopComb.AcyclicCat.QuotientTrisp

/-! # Axiom audit of the quotients of acyclic categories by group actions

Prints the declarations of `AcyclicCat/QuotientDefs.lean`, `QuotientConditions.lean`,
`QuotientRestriction.lean`, `QuotientSubdivision.lean`, `QuotientTrisp.lean`, `QuotientLevels.lean`
and `QuotientSmallPosets.lean` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean -DwarningAsError=true
Audit/AcyclicCatQuotient.lean`. -/

#check TopComb.actionEquivAut
/--
info: 'TopComb.actionEquivAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionEquivAut

#check TopComb.AcyclicCat.act
/--
info: 'TopComb.AcyclicCat.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act

#check TopComb.AcyclicCat.act_one
/--
info: 'TopComb.AcyclicCat.act_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_one

#check TopComb.AcyclicCat.act_mul
/--
info: 'TopComb.AcyclicCat.act_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_mul

#check TopComb.AcyclicCat.act_comp_inv
/--
info: 'TopComb.AcyclicCat.act_comp_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_comp_inv

#check TopComb.AcyclicCat.act_inv_comp
/--
info: 'TopComb.AcyclicCat.act_inv_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_inv_comp

#check TopComb.AcyclicCat.functorMulAction
/--
info: 'TopComb.AcyclicCat.functorMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.functorMulAction

#check TopComb.AcyclicCat.objMulAction
/--
info: 'TopComb.AcyclicCat.objMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.objMulAction

#check TopComb.AcyclicCat.actArrow
/--
info: 'TopComb.AcyclicCat.actArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow

#check TopComb.AcyclicCat.actArrow_mk
/--
info: 'TopComb.AcyclicCat.actArrow_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_mk

#check TopComb.AcyclicCat.actArrow_left
/--
info: 'TopComb.AcyclicCat.actArrow_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_left

#check TopComb.AcyclicCat.actArrow_right
/--
info: 'TopComb.AcyclicCat.actArrow_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_right

#check TopComb.AcyclicCat.actArrow_one
/--
info: 'TopComb.AcyclicCat.actArrow_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_one

#check TopComb.AcyclicCat.actArrow_mul
/--
info: 'TopComb.AcyclicCat.actArrow_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_mul

#check TopComb.AcyclicCat.actArrow_inv_actArrow
/--
info: 'TopComb.AcyclicCat.actArrow_inv_actArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_inv_actArrow

#check TopComb.AcyclicCat.actArrow_actArrow_inv
/--
info: 'TopComb.AcyclicCat.actArrow_actArrow_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_actArrow_inv

#check TopComb.AcyclicCat.arrowMulAction
/--
info: 'TopComb.AcyclicCat.arrowMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrowMulAction

#check TopComb.AcyclicCat.actArrow_id
/--
info: 'TopComb.AcyclicCat.actArrow_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_id

#check TopComb.AcyclicCat.act_one_obj
/--
info: 'TopComb.AcyclicCat.act_one_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_one_obj

#check TopComb.AcyclicCat.act_mul_obj
/--
info: 'TopComb.AcyclicCat.act_mul_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_mul_obj

#check TopComb.AcyclicCat.act_inv_act_obj
/--
info: 'TopComb.AcyclicCat.act_inv_act_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_inv_act_obj

#check TopComb.AcyclicCat.act_act_inv_obj
/--
info: 'TopComb.AcyclicCat.act_act_inv_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_act_inv_obj

#check TopComb.AcyclicCat.act_obj_injective
/--
info: 'TopComb.AcyclicCat.act_obj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_obj_injective

#check TopComb.AcyclicCat.actArrow_injective
/--
info: 'TopComb.AcyclicCat.actArrow_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_injective

#check TopComb.AcyclicCat.SameObjOrbit
/--
info: 'TopComb.AcyclicCat.SameObjOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameObjOrbit

#check TopComb.AcyclicCat.SameArrowOrbit
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit

#check TopComb.AcyclicCat.SameObjOrbit.refl
/--
info: 'TopComb.AcyclicCat.SameObjOrbit.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameObjOrbit.refl

#check TopComb.AcyclicCat.SameObjOrbit.symm
/--
info: 'TopComb.AcyclicCat.SameObjOrbit.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameObjOrbit.symm

#check TopComb.AcyclicCat.SameObjOrbit.trans
/--
info: 'TopComb.AcyclicCat.SameObjOrbit.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameObjOrbit.trans

#check TopComb.AcyclicCat.SameArrowOrbit.refl
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.refl

#check TopComb.AcyclicCat.SameArrowOrbit.symm
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.symm

#check TopComb.AcyclicCat.SameArrowOrbit.trans
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.trans

#check TopComb.AcyclicCat.SameArrowOrbit.left
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.left

#check TopComb.AcyclicCat.SameArrowOrbit.right
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.right

#check TopComb.AcyclicCat.sameArrowOrbit_id_iff
/--
info: 'TopComb.AcyclicCat.sameArrowOrbit_id_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.sameArrowOrbit_id_iff

#check TopComb.AcyclicCat.OrbitHomRel
/--
info: 'TopComb.AcyclicCat.OrbitHomRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel

#check TopComb.AcyclicCat.OrbitHomRel.refl
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.refl

#check TopComb.AcyclicCat.OrbitHomRel.of_eq
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.of_eq

#check TopComb.AcyclicCat.SameArrowOrbit.homRel
/--
info: 'TopComb.AcyclicCat.SameArrowOrbit.homRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.SameArrowOrbit.homRel

#check TopComb.AcyclicCat.OrbitHomRel.left
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.left

#check TopComb.AcyclicCat.OrbitHomRel.right
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.right

#check TopComb.AcyclicCat.OrbitHomRel.comp_eqToHom
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.comp_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.comp_eqToHom

#check TopComb.AcyclicCat.OrbitHomRel.map_eq
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.map_eq

#check TopComb.AcyclicCat.objSetoid
/--
info: 'TopComb.AcyclicCat.objSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.objSetoid

#check TopComb.AcyclicCat.QuotientCat
/--
info: 'TopComb.AcyclicCat.QuotientCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat

#check TopComb.AcyclicCat.QuotientCat.mk
/--
info: 'TopComb.AcyclicCat.QuotientCat.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.mk

#check TopComb.AcyclicCat.QuotientCat.mk_eq_mk_iff
/--
info: 'TopComb.AcyclicCat.QuotientCat.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.mk_eq_mk_iff

#check TopComb.AcyclicCat.QuotientCat.mk_surjective
/--
info: 'TopComb.AcyclicCat.QuotientCat.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.mk_surjective

#check TopComb.AcyclicCat.QuotientCat.mk_act
/--
info: 'TopComb.AcyclicCat.QuotientCat.mk_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.mk_act

#check TopComb.AcyclicCat.QuotientCat.PreHom
/--
info: 'TopComb.AcyclicCat.QuotientCat.PreHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.PreHom

#check TopComb.AcyclicCat.QuotientCat.preHomSetoid
/--
info: 'TopComb.AcyclicCat.QuotientCat.preHomSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.preHomSetoid

#check TopComb.AcyclicCat.QuotientCat.Hom
/--
info: 'TopComb.AcyclicCat.QuotientCat.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.Hom

#check TopComb.AcyclicCat.QuotientCat.PreHom.exists_act
/--
info: 'TopComb.AcyclicCat.QuotientCat.PreHom.exists_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.PreHom.exists_act

#check TopComb.AcyclicCat.QuotientCat.PreHom.comp
/--
info: 'TopComb.AcyclicCat.QuotientCat.PreHom.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.PreHom.comp

#check TopComb.AcyclicCat.QuotientCat.PreHom.comp_rel
/--
info: 'TopComb.AcyclicCat.QuotientCat.PreHom.comp_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.PreHom.comp_rel

#check TopComb.AcyclicCat.QuotientCat.PreHom.exists_rel
/--
info: 'TopComb.AcyclicCat.QuotientCat.PreHom.exists_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.QuotientCat.PreHom.exists_rel

#check TopComb.AcyclicCat.quotientπ
/--
info: 'TopComb.AcyclicCat.quotientπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ

#check TopComb.AcyclicCat.quotientπ_obj
/--
info: 'TopComb.AcyclicCat.quotientπ_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_obj

#check TopComb.AcyclicCat.quotientπ_obj_eq_iff
/--
info: 'TopComb.AcyclicCat.quotientπ_obj_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_obj_eq_iff

#check TopComb.AcyclicCat.quotientπ_obj_surjective
/--
info: 'TopComb.AcyclicCat.quotientπ_obj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_obj_surjective

#check TopComb.AcyclicCat.quotient_hom_mk_eq
/--
info: 'TopComb.AcyclicCat.quotient_hom_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotient_hom_mk_eq

#check TopComb.AcyclicCat.quotientπ_map_eq_iff
/--
info: 'TopComb.AcyclicCat.quotientπ_map_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_map_eq_iff

#check TopComb.AcyclicCat.exists_quotientπ_map
/--
info: 'TopComb.AcyclicCat.exists_quotientπ_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_quotientπ_map

#check TopComb.AcyclicCat.exists_quotientπ_map_of_left
/--
info: 'TopComb.AcyclicCat.exists_quotientπ_map_of_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_quotientπ_map_of_left

#check TopComb.AcyclicCat.exists_quotientπ_map_of_right
/--
info: 'TopComb.AcyclicCat.exists_quotientπ_map_of_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_quotientπ_map_of_right

#check TopComb.AcyclicCat.act_comp_quotientπ
/--
info: 'TopComb.AcyclicCat.act_comp_quotientπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_comp_quotientπ

#check TopComb.AcyclicCat.quotient_functor_ext
/--
info: 'TopComb.AcyclicCat.quotient_functor_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotient_functor_ext

#check TopComb.AcyclicCat.quotientObjDesc
/--
info: 'TopComb.AcyclicCat.quotientObjDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientObjDesc

#check TopComb.AcyclicCat.quotientObjDesc_eq
/--
info: 'TopComb.AcyclicCat.quotientObjDesc_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientObjDesc_eq

#check TopComb.AcyclicCat.quotientDesc
/--
info: 'TopComb.AcyclicCat.quotientDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientDesc

#check TopComb.AcyclicCat.quotientπ_comp_desc
/--
info: 'TopComb.AcyclicCat.quotientπ_comp_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_comp_desc

#check TopComb.AcyclicCat.existsUnique_quotientDesc
/--
info: 'TopComb.AcyclicCat.existsUnique_quotientDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_quotientDesc

#check TopComb.AcyclicCat.HaveOrbitDecomp
/--
info: 'TopComb.AcyclicCat.HaveOrbitDecomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HaveOrbitDecomp

#check TopComb.AcyclicCat.HaveOrbitDecomp.of_eq
/--
info: 'TopComb.AcyclicCat.HaveOrbitDecomp.of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HaveOrbitDecomp.of_eq

#check TopComb.AcyclicCat.HaveOrbitDecomp.orbitHomRel
/--
info: 'TopComb.AcyclicCat.HaveOrbitDecomp.orbitHomRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HaveOrbitDecomp.orbitHomRel

#check TopComb.AcyclicCat.HaveOrbitDecomp.symm
/--
info: 'TopComb.AcyclicCat.HaveOrbitDecomp.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HaveOrbitDecomp.symm

#check TopComb.AcyclicCat.HaveOrbitDecomp.comp
/--
info: 'TopComb.AcyclicCat.HaveOrbitDecomp.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HaveOrbitDecomp.comp

#check TopComb.AcyclicCat.orbitDecompRel
/--
info: 'TopComb.AcyclicCat.orbitDecompRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.orbitDecompRel

#check TopComb.AcyclicCat.exists_transGen_comp_right
/--
info: 'TopComb.AcyclicCat.exists_transGen_comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_transGen_comp_right

#check TopComb.AcyclicCat.exists_transGen_comp_left
/--
info: 'TopComb.AcyclicCat.exists_transGen_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_transGen_comp_left

#check TopComb.AcyclicCat.orbitHomRel_iff_transGen
/--
info: 'TopComb.AcyclicCat.orbitHomRel_iff_transGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.orbitHomRel_iff_transGen

#check TopComb.AcyclicCat.OrbitHomRel.le
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.le

#check TopComb.AcyclicCat.quotientCocone
/--
info: 'TopComb.AcyclicCat.quotientCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientCocone

#check TopComb.AcyclicCat.isColimitQuotientCocone
/--
info: 'TopComb.AcyclicCat.isColimitQuotientCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isColimitQuotientCocone

#check TopComb.AcyclicCat.HasAntichainOrbits
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits

#check TopComb.AcyclicCat.HasAntichainOrbits.eq
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.eq

#check TopComb.AcyclicCat.nonempty_hom_act_pow
/--
info: 'TopComb.AcyclicCat.nonempty_hom_act_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonempty_hom_act_pow

#check TopComb.AcyclicCat.act_obj_eq_of_pow
/--
info: 'TopComb.AcyclicCat.act_obj_eq_of_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_obj_eq_of_pow

#check TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.of_finite_objects

#check TopComb.AcyclicCat.HasAntichainOrbits.of_finite_group
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits.of_finite_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.of_finite_group

#check TopComb.AcyclicCat.OrbitHomRel.isIdentity_iff
/--
info: 'TopComb.AcyclicCat.OrbitHomRel.isIdentity_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.OrbitHomRel.isIdentity_iff

#check TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff
/--
info: 'TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isAcyclicCat_quotientCat_iff

#check TopComb.AcyclicCat.catAction
/--
info: 'TopComb.AcyclicCat.catAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.catAction

#check TopComb.AcyclicCat.acAction
/--
info: 'TopComb.AcyclicCat.acAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.acAction

#check TopComb.AcyclicCat.quotientCoconeAC
/--
info: 'TopComb.AcyclicCat.quotientCoconeAC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientCoconeAC

#check TopComb.AcyclicCat.isColimitQuotientCoconeAC
/--
info: 'TopComb.AcyclicCat.isColimitQuotientCoconeAC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isColimitQuotientCoconeAC

#check TopComb.AcyclicCat.chainArrow
/--
info: 'TopComb.AcyclicCat.chainArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow

#check TopComb.AcyclicCat.chainArrow_left
/--
info: 'TopComb.AcyclicCat.chainArrow_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_left

#check TopComb.AcyclicCat.chainArrow_right
/--
info: 'TopComb.AcyclicCat.chainArrow_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_right

#check TopComb.AcyclicCat.chainArrow_comp
/--
info: 'TopComb.AcyclicCat.chainArrow_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_comp

#check TopComb.AcyclicCat.chainArrow_act
/--
info: 'TopComb.AcyclicCat.chainArrow_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_act

#check TopComb.AcyclicCat.chain_ext
/--
info: 'TopComb.AcyclicCat.chain_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chain_ext

#check TopComb.AcyclicCat.chainInit
/--
info: 'TopComb.AcyclicCat.chainInit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainInit

#check TopComb.AcyclicCat.chainArrow_chainInit
/--
info: 'TopComb.AcyclicCat.chainArrow_chainInit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_chainInit

#check TopComb.AcyclicCat.chainArrow_precomp_zero
/--
info: 'TopComb.AcyclicCat.chainArrow_precomp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_precomp_zero

#check TopComb.AcyclicCat.chainArrow_precomp_succ
/--
info: 'TopComb.AcyclicCat.chainArrow_precomp_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_precomp_succ

#check TopComb.AcyclicCat.chain_one_ext
/--
info: 'TopComb.AcyclicCat.chain_one_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chain_one_ext

#check TopComb.AcyclicCat.nerveAction
/--
info: 'TopComb.AcyclicCat.nerveAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveAction

#check TopComb.AcyclicCat.nerveAction_app
/--
info: 'TopComb.AcyclicCat.nerveAction_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveAction_app

#check TopComb.AcyclicCat.nerveQuotientπ
/--
info: 'TopComb.AcyclicCat.nerveQuotientπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveQuotientπ

#check TopComb.AcyclicCat.nerveQuotientπ_app
/--
info: 'TopComb.AcyclicCat.nerveQuotientπ_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveQuotientπ_app

#check TopComb.AcyclicCat.nerveAction_comp_quotientπ
/--
info: 'TopComb.AcyclicCat.nerveAction_comp_quotientπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveAction_comp_quotientπ

#check TopComb.AcyclicCat.quotientNerveMap
/--
info: 'TopComb.AcyclicCat.quotientNerveMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap

#check TopComb.AcyclicCat.chainOrbit
/--
info: 'TopComb.AcyclicCat.chainOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainOrbit

#check TopComb.AcyclicCat.chainOrbit_surjective
/--
info: 'TopComb.AcyclicCat.chainOrbit_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainOrbit_surjective

#check TopComb.AcyclicCat.chainOrbit_eq_iff
/--
info: 'TopComb.AcyclicCat.chainOrbit_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainOrbit_eq_iff

#check TopComb.AcyclicCat.quotientNerveMap_chainOrbit
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_chainOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_chainOrbit

#check TopComb.AcyclicCat.chainArrow_quotientNerveMap
/--
info: 'TopComb.AcyclicCat.chainArrow_quotientNerveMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainArrow_quotientNerveMap

#check TopComb.AcyclicCat.exists_comp_quotientπ_eq
/--
info: 'TopComb.AcyclicCat.exists_comp_quotientπ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_comp_quotientπ_eq

#check TopComb.AcyclicCat.quotientNerveMap_surjective
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_surjective

#check TopComb.AcyclicCat.quotientNerveMap_injective_iff
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_injective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_injective_iff

#check TopComb.AcyclicCat.quotientNerveMap_bijective_zero
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_bijective_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_bijective_zero

#check TopComb.AcyclicCat.quotientNerveMap_injective_one_iff
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_injective_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_injective_one_iff

#check TopComb.AcyclicCat.ConditionR
/--
info: 'TopComb.AcyclicCat.ConditionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionR

#check TopComb.AcyclicCat.ConditionR.sameArrowOrbit
/--
info: 'TopComb.AcyclicCat.ConditionR.sameArrowOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionR.sameArrowOrbit

#check TopComb.AcyclicCat.conditionR_iff_injective
/--
info: 'TopComb.AcyclicCat.conditionR_iff_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionR_iff_injective

#check TopComb.AcyclicCat.conditionR_iff_injective_of_le_one
/--
info: 'TopComb.AcyclicCat.conditionR_iff_injective_of_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionR_iff_injective_of_le_one

#check TopComb.AcyclicCat.ConditionC1At
/--
info: 'TopComb.AcyclicCat.ConditionC1At' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1At

#check TopComb.AcyclicCat.ConditionC1
/--
info: 'TopComb.AcyclicCat.ConditionC1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1

#check TopComb.AcyclicCat.ConditionC2
/--
info: 'TopComb.AcyclicCat.ConditionC2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC2

#check TopComb.AcyclicCat.conditionC1At_iff
/--
info: 'TopComb.AcyclicCat.conditionC1At_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_iff

#check TopComb.AcyclicCat.conditionC1At_zero
/--
info: 'TopComb.AcyclicCat.conditionC1At_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_zero

#check TopComb.AcyclicCat.ConditionC1At.conditionR
/--
info: 'TopComb.AcyclicCat.ConditionC1At.conditionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1At.conditionR

#check TopComb.AcyclicCat.quotientNerveMap_injective_of_conditionC1At
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_injective_of_conditionC1At' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_injective_of_conditionC1At

#check TopComb.AcyclicCat.conditionC1At_of_injective
/--
info: 'TopComb.AcyclicCat.conditionC1At_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_of_injective

#check TopComb.AcyclicCat.ConditionC1.conditionR
/--
info: 'TopComb.AcyclicCat.ConditionC1.conditionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1.conditionR

#check TopComb.AcyclicCat.conditionC1_iff_conditionC2
/--
info: 'TopComb.AcyclicCat.conditionC1_iff_conditionC2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1_iff_conditionC2

#check TopComb.AcyclicCat.quotientNerveIso
/--
info: 'TopComb.AcyclicCat.quotientNerveIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveIso

#check TopComb.AcyclicCat.quotientNerveIso_hom
/--
info: 'TopComb.AcyclicCat.quotientNerveIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveIso_hom

#check TopComb.AcyclicCat.isIso_quotientNerveMap_iff
/--
info: 'TopComb.AcyclicCat.isIso_quotientNerveMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isIso_quotientNerveMap_iff

#check TopComb.AcyclicCat.quotientNerveHomeomorph
/--
info: 'TopComb.AcyclicCat.quotientNerveHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveHomeomorph

#check TopComb.AcyclicCat.quotientNerveHomeomorph_mk
/--
info: 'TopComb.AcyclicCat.quotientNerveHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveHomeomorph_mk

#check TopComb.AcyclicCat.arrowStabilizer
/--
info: 'TopComb.AcyclicCat.arrowStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrowStabilizer

#check TopComb.AcyclicCat.mem_arrowStabilizer_iff
/--
info: 'TopComb.AcyclicCat.mem_arrowStabilizer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_arrowStabilizer_iff

#check TopComb.AcyclicCat.actArrow_id_eq_iff
/--
info: 'TopComb.AcyclicCat.actArrow_id_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_id_eq_iff

#check TopComb.AcyclicCat.mem_arrowStabilizer_id_iff
/--
info: 'TopComb.AcyclicCat.mem_arrowStabilizer_id_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_arrowStabilizer_id_iff

#check TopComb.AcyclicCat.arrowStabilizer_le_left
/--
info: 'TopComb.AcyclicCat.arrowStabilizer_le_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrowStabilizer_le_left

#check TopComb.AcyclicCat.arrowStabilizer_le_right
/--
info: 'TopComb.AcyclicCat.arrowStabilizer_le_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrowStabilizer_le_right

#check TopComb.AcyclicCat.IsStFamily
/--
info: 'TopComb.AcyclicCat.IsStFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStFamily

#check TopComb.AcyclicCat.ConditionSt
/--
info: 'TopComb.AcyclicCat.ConditionSt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt

#check TopComb.AcyclicCat.IsStFamily.exists_eq_of_mem
/--
info: 'TopComb.AcyclicCat.IsStFamily.exists_eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStFamily.exists_eq_of_mem

#check TopComb.AcyclicCat.IsStFamily.act_chain
/--
info: 'TopComb.AcyclicCat.IsStFamily.act_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStFamily.act_chain

#check TopComb.AcyclicCat.ConditionSt.conditionC1
/--
info: 'TopComb.AcyclicCat.ConditionSt.conditionC1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt.conditionC1

#check TopComb.AcyclicCat.ConditionSt.conditionC2
/--
info: 'TopComb.AcyclicCat.ConditionSt.conditionC2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt.conditionC2

#check TopComb.AcyclicCat.StrongConditionSt
/--
info: 'TopComb.AcyclicCat.StrongConditionSt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.StrongConditionSt

#check TopComb.AcyclicCat.strongConditionSt_iff
/--
info: 'TopComb.AcyclicCat.strongConditionSt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_iff

#check TopComb.AcyclicCat.StrongConditionSt.conditionSt
/--
info: 'TopComb.AcyclicCat.StrongConditionSt.conditionSt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.StrongConditionSt.conditionSt

#check TopComb.AcyclicCat.ConditionSR
/--
info: 'TopComb.AcyclicCat.ConditionSR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSR

#check TopComb.AcyclicCat.ConditionSROp
/--
info: 'TopComb.AcyclicCat.ConditionSROp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSROp

#check TopComb.AcyclicCat.conditionSR_iff_forall_arrow
/--
info: 'TopComb.AcyclicCat.conditionSR_iff_forall_arrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_iff_forall_arrow

#check TopComb.AcyclicCat.conditionSROp_iff_conditionSR
/--
info: 'TopComb.AcyclicCat.conditionSROp_iff_conditionSR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSROp_iff_conditionSR

#check TopComb.AcyclicCat.ConditionSR.conditionR
/--
info: 'TopComb.AcyclicCat.ConditionSR.conditionR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSR.conditionR

#check TopComb.AcyclicCat.conditionSR_iff
/--
info: 'TopComb.AcyclicCat.conditionSR_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_iff

#check TopComb.AcyclicCat.orderAction
/--
info: 'TopComb.AcyclicCat.orderAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.orderAction

#check TopComb.AcyclicCat.act_orderAction_obj
/--
info: 'TopComb.AcyclicCat.act_orderAction_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_orderAction_obj

#check TopComb.AcyclicCat.sameObjOrbit_orderAction_iff
/--
info: 'TopComb.AcyclicCat.sameObjOrbit_orderAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.sameObjOrbit_orderAction_iff

#check TopComb.AcyclicCat.exists_orderAction_eq
/--
info: 'TopComb.AcyclicCat.exists_orderAction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_orderAction_eq

#check TopComb.AcyclicCat.sameArrowOrbit_poset_iff
/--
info: 'TopComb.AcyclicCat.sameArrowOrbit_poset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.sameArrowOrbit_poset_iff

#check TopComb.AcyclicCat.ConditionSRP
/--
info: 'TopComb.AcyclicCat.ConditionSRP' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSRP

#check TopComb.AcyclicCat.conditionSRP_iff_transitive
/--
info: 'TopComb.AcyclicCat.conditionSRP_iff_transitive' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSRP_iff_transitive

#check TopComb.AcyclicCat.conditionSR_orderAction_iff
/--
info: 'TopComb.AcyclicCat.conditionSR_orderAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_orderAction_iff

#check TopComb.AcyclicCat.mapArrow_actArrow
/--
info: 'TopComb.AcyclicCat.mapArrow_actArrow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mapArrow_actArrow

#check TopComb.AcyclicCat.actArrow_eq_iff_of_injective
/--
info: 'TopComb.AcyclicCat.actArrow_eq_iff_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_eq_iff_of_injective

#check TopComb.AcyclicCat.ConditionC1At.of_injective
/--
info: 'TopComb.AcyclicCat.ConditionC1At.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1At.of_injective

#check TopComb.AcyclicCat.ConditionC1.of_injective
/--
info: 'TopComb.AcyclicCat.ConditionC1.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC1.of_injective

#check TopComb.AcyclicCat.ConditionC2.of_injective
/--
info: 'TopComb.AcyclicCat.ConditionC2.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionC2.of_injective

#check TopComb.AcyclicCat.IsStFamily.of_injective
/--
info: 'TopComb.AcyclicCat.IsStFamily.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStFamily.of_injective

#check TopComb.AcyclicCat.ConditionSt.of_injective
/--
info: 'TopComb.AcyclicCat.ConditionSt.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.ConditionSt.of_injective

#check TopComb.AcyclicCat.mapArrow_obj_injective
/--
info: 'TopComb.AcyclicCat.mapArrow_obj_injective' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mapArrow_obj_injective

#check TopComb.AcyclicCat.restrictAction
/--
info: 'TopComb.AcyclicCat.restrictAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.restrictAction

#check TopComb.AcyclicCat.act_restrictAction_comp_ι
/--
info: 'TopComb.AcyclicCat.act_restrictAction_comp_ι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_restrictAction_comp_ι

#check TopComb.AcyclicCat.conditionC1_restrictAction
/--
info: 'TopComb.AcyclicCat.conditionC1_restrictAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1_restrictAction

#check TopComb.AcyclicCat.conditionSt_restrictAction
/--
info: 'TopComb.AcyclicCat.conditionSt_restrictAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSt_restrictAction

#check TopComb.AcyclicCat.StrongConditionSt.subgroup
/--
info: 'TopComb.AcyclicCat.StrongConditionSt.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.StrongConditionSt.subgroup

#check TopComb.AcyclicCat.under_ext
/--
info: 'TopComb.AcyclicCat.under_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.under_ext

#check TopComb.AcyclicCat.under_arrow_ext
/--
info: 'TopComb.AcyclicCat.under_arrow_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.under_arrow_ext

#check TopComb.AcyclicCat.underFunctor
/--
info: 'TopComb.AcyclicCat.underFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underFunctor

#check TopComb.AcyclicCat.underFunctor_arrow_left
/--
info: 'TopComb.AcyclicCat.underFunctor_arrow_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underFunctor_arrow_left

#check TopComb.AcyclicCat.underFunctor_arrow_right
/--
info: 'TopComb.AcyclicCat.underFunctor_arrow_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underFunctor_arrow_right

#check TopComb.AcyclicCat.underAction
/--
info: 'TopComb.AcyclicCat.underAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underAction

#check TopComb.AcyclicCat.actArrow_underAction_left
/--
info: 'TopComb.AcyclicCat.actArrow_underAction_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_underAction_left

#check TopComb.AcyclicCat.actArrow_underAction_right
/--
info: 'TopComb.AcyclicCat.actArrow_underAction_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_underAction_right

#check TopComb.AcyclicCat.underFamily
/--
info: 'TopComb.AcyclicCat.underFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.underFamily

#check TopComb.AcyclicCat.IsStFamily.under
/--
info: 'TopComb.AcyclicCat.IsStFamily.under' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.IsStFamily.under

#check TopComb.AcyclicCat.conditionSt_underAction
/--
info: 'TopComb.AcyclicCat.conditionSt_underAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSt_underAction

#check TopComb.AcyclicCat.strongConditionSt_orderAction_iff
/--
info: 'TopComb.AcyclicCat.strongConditionSt_orderAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_orderAction_iff

#check TopComb.AcyclicCat.hasAntichainOrbits_orderAction_iff
/--
info: 'TopComb.AcyclicCat.hasAntichainOrbits_orderAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hasAntichainOrbits_orderAction_iff

#check TopComb.AcyclicCat.actionIso
/--
info: 'TopComb.AcyclicCat.actionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actionIso

#check TopComb.AcyclicCat.N_mk_congr
/--
info: 'TopComb.AcyclicCat.N_mk_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.N_mk_congr

#check TopComb.AcyclicCat.simplexPosetAction
/--
info: 'TopComb.AcyclicCat.simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexPosetAction

#check TopComb.AcyclicCat.simplexPosetAction_mk
/--
info: 'TopComb.AcyclicCat.simplexPosetAction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexPosetAction_mk

#check TopComb.AcyclicCat.dim_simplexPosetAction
/--
info: 'TopComb.AcyclicCat.dim_simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.dim_simplexPosetAction

#check TopComb.AcyclicCat.simplexPosetAction_eq_of_le
/--
info: 'TopComb.AcyclicCat.simplexPosetAction_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexPosetAction_eq_of_le

#check TopComb.AcyclicCat.strongConditionSt_simplexPosetAction
/--
info: 'TopComb.AcyclicCat.strongConditionSt_simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_simplexPosetAction

#check TopComb.AcyclicCat.conditionC2_simplexPosetAction
/--
info: 'TopComb.AcyclicCat.conditionC2_simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC2_simplexPosetAction

#check TopComb.AcyclicCat.hasAntichainOrbits_simplexPosetAction
/--
info: 'TopComb.AcyclicCat.hasAntichainOrbits_simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hasAntichainOrbits_simplexPosetAction

#check TopComb.AcyclicCat.eq_of_le_of_simplexPosetAction_eq
/--
info: 'TopComb.AcyclicCat.eq_of_le_of_simplexPosetAction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.eq_of_le_of_simplexPosetAction_eq

#check TopComb.AcyclicCat.conditionSRP_simplexPosetAction
/--
info: 'TopComb.AcyclicCat.conditionSRP_simplexPosetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSRP_simplexPosetAction

#check TopComb.AcyclicCat.bdAction
/--
info: 'TopComb.AcyclicCat.bdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdAction

#check TopComb.AcyclicCat.simplex_bdAction
/--
info: 'TopComb.AcyclicCat.simplex_bdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplex_bdAction

#check TopComb.AcyclicCat.HasAntichainOrbits.vertexAt_nerve
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits.vertexAt_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.vertexAt_nerve

#check TopComb.AcyclicCat.conditionSRP_bdAction
/--
info: 'TopComb.AcyclicCat.conditionSRP_bdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSRP_bdAction

#check TopComb.AcyclicCat.isThin_quotientCat_bdAction
/--
info: 'TopComb.AcyclicCat.isThin_quotientCat_bdAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isThin_quotientCat_bdAction

#check TopComb.AcyclicCat.bdQuotientNerveIso
/--
info: 'TopComb.AcyclicCat.bdQuotientNerveIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.bdQuotientNerveIso

#check TopComb.injective_app_of_nonDegenerate
/--
info: 'TopComb.injective_app_of_nonDegenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_app_of_nonDegenerate

#check TopComb.AcyclicCat.act_reflects
/--
info: 'TopComb.AcyclicCat.act_reflects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_reflects

#check TopComb.AcyclicCat.quotientπ_reflects
/--
info: 'TopComb.AcyclicCat.quotientπ_reflects' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientπ_reflects

#check TopComb.AcyclicCat.nerveGluingAction
/--
info: 'TopComb.AcyclicCat.nerveGluingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveGluingAction

#check TopComb.AcyclicCat.simplexFunctorOf_nerveGluingAction
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_nerveGluingAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_nerveGluingAction

#check TopComb.AcyclicCat.quotientGluingMap
/--
info: 'TopComb.AcyclicCat.quotientGluingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientGluingMap

#check TopComb.AcyclicCat.simplexFunctorOf_quotientGluingMap
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_quotientGluingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_quotientGluingMap

#check TopComb.AcyclicCat.quotientGluingMap_surjective
/--
info: 'TopComb.AcyclicCat.quotientGluingMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientGluingMap_surjective

#check TopComb.AcyclicCat.quotientNerveMap_mem_nonDegenerate_iff
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_mem_nonDegenerate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_mem_nonDegenerate_iff

#check TopComb.AcyclicCat.quotientGluingMap_injective_iff
/--
info: 'TopComb.AcyclicCat.quotientGluingMap_injective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientGluingMap_injective_iff

#check TopComb.AcyclicCat.LevelPoset
/--
info: 'TopComb.AcyclicCat.LevelPoset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset

#check TopComb.AcyclicCat.LevelPoset.level
/--
info: 'TopComb.AcyclicCat.LevelPoset.level' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.level

#check TopComb.AcyclicCat.LevelPoset.level_of
/--
info: 'TopComb.AcyclicCat.LevelPoset.level_of' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.level_of

#check TopComb.AcyclicCat.LevelPoset.le_iff
/--
info: 'TopComb.AcyclicCat.LevelPoset.le_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.le_iff

#check TopComb.AcyclicCat.LevelPoset.lt_iff
/--
info: 'TopComb.AcyclicCat.LevelPoset.lt_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.lt_iff

#check TopComb.AcyclicCat.LevelPoset.level_strictMono
/--
info: 'TopComb.AcyclicCat.LevelPoset.level_strictMono' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.level_strictMono

#check TopComb.AcyclicCat.LevelPoset.eq_of_le_of_level_eq
/--
info: 'TopComb.AcyclicCat.LevelPoset.eq_of_le_of_level_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LevelPoset.eq_of_le_of_level_eq

#check TopComb.AcyclicCat.levelAction
/--
info: 'TopComb.AcyclicCat.levelAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelAction

#check TopComb.AcyclicCat.levelAction_apply
/--
info: 'TopComb.AcyclicCat.levelAction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelAction_apply

#check TopComb.AcyclicCat.level_levelAction
/--
info: 'TopComb.AcyclicCat.level_levelAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.level_levelAction

#check TopComb.AcyclicCat.TwoPointLevels
/--
info: 'TopComb.AcyclicCat.TwoPointLevels' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.TwoPointLevels

#check TopComb.AcyclicCat.levelPerm
/--
info: 'TopComb.AcyclicCat.levelPerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelPerm

#check TopComb.AcyclicCat.levelSwap
/--
info: 'TopComb.AcyclicCat.levelSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelSwap

#check TopComb.AcyclicCat.levelSwap_apply
/--
info: 'TopComb.AcyclicCat.levelSwap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelSwap_apply

#check TopComb.AcyclicCat.levelSwap_eq_self_iff
/--
info: 'TopComb.AcyclicCat.levelSwap_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelSwap_eq_self_iff

#check TopComb.AcyclicCat.level_orderIso_apply
/--
info: 'TopComb.AcyclicCat.level_orderIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.level_orderIso_apply

#check TopComb.AcyclicCat.levelSwap_bijective
/--
info: 'TopComb.AcyclicCat.levelSwap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelSwap_bijective

#check TopComb.AcyclicCat.levelSwapEquiv
/--
info: 'TopComb.AcyclicCat.levelSwapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelSwapEquiv

#check TopComb.AcyclicCat.parity
/--
info: 'TopComb.AcyclicCat.parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.parity

#check TopComb.AcyclicCat.evenSwaps
/--
info: 'TopComb.AcyclicCat.evenSwaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.evenSwaps

#check TopComb.AcyclicCat.parity_eq_neg_one_pow
/--
info: 'TopComb.AcyclicCat.parity_eq_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.parity_eq_neg_one_pow

#check TopComb.AcyclicCat.mem_evenSwaps_iff
/--
info: 'TopComb.AcyclicCat.mem_evenSwaps_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_evenSwaps_iff

#check TopComb.AcyclicCat.index_evenSwaps
/--
info: 'TopComb.AcyclicCat.index_evenSwaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.index_evenSwaps

#check TopComb.AcyclicCat.evenAction
/--
info: 'TopComb.AcyclicCat.evenAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.evenAction

#check TopComb.AcyclicCat.exists_evenSwaps
/--
info: 'TopComb.AcyclicCat.exists_evenSwaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_evenSwaps

#check TopComb.AcyclicCat.poset_arrow_ext
/--
info: 'TopComb.AcyclicCat.poset_arrow_ext' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.poset_arrow_ext

#check TopComb.AcyclicCat.act_evenAction_obj
/--
info: 'TopComb.AcyclicCat.act_evenAction_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_evenAction_obj

#check TopComb.AcyclicCat.act_evenAction_obj_eq
/--
info: 'TopComb.AcyclicCat.act_evenAction_obj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_evenAction_obj_eq

#check TopComb.AcyclicCat.level_eq_of_sameObjOrbit
/--
info: 'TopComb.AcyclicCat.level_eq_of_sameObjOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.level_eq_of_sameObjOrbit

#check TopComb.AcyclicCat.conditionSR_evenAction
/--
info: 'TopComb.AcyclicCat.conditionSR_evenAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionSR_evenAction

#check TopComb.AcyclicCat.conditionC1At_evenAction
/--
info: 'TopComb.AcyclicCat.conditionC1At_evenAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_evenAction

#check TopComb.AcyclicCat.fullChain
/--
info: 'TopComb.AcyclicCat.fullChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fullChain

#check TopComb.AcyclicCat.not_conditionC1At_evenAction
/--
info: 'TopComb.AcyclicCat.not_conditionC1At_evenAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.not_conditionC1At_evenAction

#check TopComb.AcyclicCat.conditionC1At_evenAction_iff
/--
info: 'TopComb.AcyclicCat.conditionC1At_evenAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC1At_evenAction_iff

#check TopComb.AcyclicCat.quotientNerveMap_evenAction_injective_iff
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_evenAction_injective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_evenAction_injective_iff

#check TopComb.AcyclicCat.existsUnique_perm_bool
/--
info: 'TopComb.AcyclicCat.existsUnique_perm_bool' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_perm_bool

#check TopComb.AcyclicCat.perm_bool_eq_one
/--
info: 'TopComb.AcyclicCat.perm_bool_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.perm_bool_eq_one

#check TopComb.AcyclicCat.functor_poset_ext
/--
info: 'TopComb.AcyclicCat.functor_poset_ext' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.functor_poset_ext

#check TopComb.AcyclicCat.diagonalAction
/--
info: 'TopComb.AcyclicCat.diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.diagonalAction

#check TopComb.AcyclicCat.act_diagonalAction_obj
/--
info: 'TopComb.AcyclicCat.act_diagonalAction_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_diagonalAction_obj

#check TopComb.AcyclicCat.sameObjOrbit_diagonalAction_iff
/--
info: 'TopComb.AcyclicCat.sameObjOrbit_diagonalAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.sameObjOrbit_diagonalAction_iff

#check TopComb.AcyclicCat.strongConditionSt_diagonalAction
/--
info: 'TopComb.AcyclicCat.strongConditionSt_diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_diagonalAction

#check TopComb.AcyclicCat.conditionC2_diagonalAction
/--
info: 'TopComb.AcyclicCat.conditionC2_diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionC2_diagonalAction

#check TopComb.AcyclicCat.conditionR_diagonalAction
/--
info: 'TopComb.AcyclicCat.conditionR_diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.conditionR_diagonalAction

#check TopComb.AcyclicCat.quotientDiagonalEquiv
/--
info: 'TopComb.AcyclicCat.quotientDiagonalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientDiagonalEquiv

#check TopComb.AcyclicCat.quotientDiagonalEquiv_mk
/--
info: 'TopComb.AcyclicCat.quotientDiagonalEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientDiagonalEquiv_mk

#check TopComb.AcyclicCat.natCard_hom_diagonalAction
/--
info: 'TopComb.AcyclicCat.natCard_hom_diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.natCard_hom_diagonalAction

#check TopComb.AcyclicCat.existsUnique_levelHom_diagonalAction
/--
info: 'TopComb.AcyclicCat.existsUnique_levelHom_diagonalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_levelHom_diagonalAction

#check TopComb.AcyclicCat.levelFunctor
/--
info: 'TopComb.AcyclicCat.levelFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelFunctor

#check TopComb.AcyclicCat.levelNerveMap
/--
info: 'TopComb.AcyclicCat.levelNerveMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelNerveMap

#check TopComb.AcyclicCat.levelNerveMap_not_injective
/--
info: 'TopComb.AcyclicCat.levelNerveMap_not_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelNerveMap_not_injective

#check TopComb.AcyclicCat.HourglassPoint
/--
info: 'TopComb.AcyclicCat.HourglassPoint' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HourglassPoint

#check TopComb.AcyclicCat.HourglassPoint.level
/--
info: 'TopComb.AcyclicCat.HourglassPoint.level' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HourglassPoint.level

#check TopComb.AcyclicCat.HourglassPoint.map
/--
info: 'TopComb.AcyclicCat.HourglassPoint.map' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HourglassPoint.map

#check TopComb.AcyclicCat.hourglassPerm
/--
info: 'TopComb.AcyclicCat.hourglassPerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hourglassPerm

#check TopComb.AcyclicCat.Hourglass
/--
info: 'TopComb.AcyclicCat.Hourglass' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass

#check TopComb.AcyclicCat.Hourglass.low
/--
info: 'TopComb.AcyclicCat.Hourglass.low' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.low

#check TopComb.AcyclicCat.Hourglass.mid
/--
info: 'TopComb.AcyclicCat.Hourglass.mid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.mid

#check TopComb.AcyclicCat.Hourglass.up
/--
info: 'TopComb.AcyclicCat.Hourglass.up' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.up

#check TopComb.AcyclicCat.Hourglass.lowMid
/--
info: 'TopComb.AcyclicCat.Hourglass.lowMid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.lowMid

#check TopComb.AcyclicCat.Hourglass.midUp
/--
info: 'TopComb.AcyclicCat.Hourglass.midUp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.midUp

#check TopComb.AcyclicCat.Hourglass.chain
/--
info: 'TopComb.AcyclicCat.Hourglass.chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.Hourglass.chain

#check TopComb.AcyclicCat.hourglassAction
/--
info: 'TopComb.AcyclicCat.hourglassAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hourglassAction

#check TopComb.AcyclicCat.act_hourglassAction_low
/--
info: 'TopComb.AcyclicCat.act_hourglassAction_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_hourglassAction_low

#check TopComb.AcyclicCat.act_hourglassAction_mid
/--
info: 'TopComb.AcyclicCat.act_hourglassAction_mid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_hourglassAction_mid

#check TopComb.AcyclicCat.act_hourglassAction_up
/--
info: 'TopComb.AcyclicCat.act_hourglassAction_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.act_hourglassAction_up

#check TopComb.AcyclicCat.sameObjOrbit_hourglassAction_iff
/--
info: 'TopComb.AcyclicCat.sameObjOrbit_hourglassAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.sameObjOrbit_hourglassAction_iff

#check TopComb.AcyclicCat.not_conditionR_hourglassAction
/--
info: 'TopComb.AcyclicCat.not_conditionR_hourglassAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.not_conditionR_hourglassAction

#check TopComb.AcyclicCat.orbitHomRel_hourglassAction
/--
info: 'TopComb.AcyclicCat.orbitHomRel_hourglassAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.orbitHomRel_hourglassAction

#check TopComb.AcyclicCat.hourglassLevel
/--
info: 'TopComb.AcyclicCat.hourglassLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hourglassLevel

#check TopComb.AcyclicCat.hourglassDesc
/--
info: 'TopComb.AcyclicCat.hourglassDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hourglassDesc

#check TopComb.AcyclicCat.hourglassDesc_obj
/--
info: 'TopComb.AcyclicCat.hourglassDesc_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.hourglassDesc_obj

#check TopComb.AcyclicCat.chainOrbit_hourglassChain_eq_iff
/--
info: 'TopComb.AcyclicCat.chainOrbit_hourglassChain_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.chainOrbit_hourglassChain_eq_iff

#check TopComb.AcyclicCat.mem_nonDegenerate_hourglass_iff
/--
info: 'TopComb.AcyclicCat.mem_nonDegenerate_hourglass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_nonDegenerate_hourglass_iff

#check TopComb.AcyclicCat.nonDegenerate_two_hourglass
/--
info: 'TopComb.AcyclicCat.nonDegenerate_two_hourglass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonDegenerate_two_hourglass

#check TopComb.AcyclicCat.quotientNerveMap_hourglass
/--
info: 'TopComb.AcyclicCat.quotientNerveMap_hourglass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.quotientNerveMap_hourglass

#check TopComb.AcyclicCat.not_isIso_quotientNerveMap_hourglass
/--
info: 'TopComb.AcyclicCat.not_isIso_quotientNerveMap_hourglass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.not_isIso_quotientNerveMap_hourglass

#check TopComb.AcyclicCat.translationAction
/--
info: 'TopComb.AcyclicCat.translationAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.translationAction

#check TopComb.AcyclicCat.not_isAcyclicCat_quotientCat_translationAction
/--
info: 'TopComb.AcyclicCat.not_isAcyclicCat_quotientCat_translationAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.not_isAcyclicCat_quotientCat_translationAction
