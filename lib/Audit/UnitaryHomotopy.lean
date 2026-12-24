module

import TopComb.KTheory.UnitaryHomotopyClutching
import TopComb.KTheory.UnitaryHomotopyClasses
import TopComb.KTheory.UnitaryHomotopySuspension
import TopComb.KTheory.UnitaryHomotopySpheres
import TopComb.KTheory.UnitaryHomotopyReal
import TopComb.KTheory.UnitaryHomotopyExtension
import TopComb.KTheory.UnitaryHomotopyConjugation
import TopComb.KTheory.UnitaryHomotopyStability
import TopComb.KTheory.UnitaryHomotopyGroups

/-! # Axiom audit of the library: homotopy groups of the unitary and orthogonal groups

Vector bundles over suspensions and clutching functions, the complex K-theory of spheres with
complex conjugation, and the homotopy groups `π_{2n}(U(N)) = 0` and `2 π_i(O(N)) = 0` for
`i ≡ 0, 1, 2 mod 4`.
Each `#print axioms` is guarded to list only Lean's three standard axioms.
Run with `lake env lean -DwarningAsError=true Audit/UnitaryHomotopy.lean`. -/

#check TopComb.Suspension.eq_of_mk_eq
/-- info: 'TopComb.Suspension.eq_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.eq_of_mk_eq

#check TopComb.Suspension.surjective_mk
/-- info: 'TopComb.Suspension.surjective_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.surjective_mk

#check TopComb.continuous_clutchHeight
/-- info: 'TopComb.continuous_clutchHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchHeight

#check TopComb.clutchHeight_mul_self
/-- info: 'TopComb.clutchHeight_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchHeight_mul_self

#check TopComb.clutchHeight_zero
/-- info: 'TopComb.clutchHeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchHeight_zero

#check TopComb.clutchHeight_one
/-- info: 'TopComb.clutchHeight_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchHeight_one

#check TopComb.clutchIncl_apply
/-- info: 'TopComb.clutchIncl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchIncl_apply

#check TopComb.clutchProj_apply
/-- info: 'TopComb.clutchProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchProj_apply

#check TopComb.clutchProj_clutchIncl
/-- info: 'TopComb.clutchProj_clutchIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchProj_clutchIncl

#check TopComb.clutchIdem_mk
/-- info: 'TopComb.clutchIdem_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchIdem_mk

#check TopComb.clutchIdem_idem
/-- info: 'TopComb.clutchIdem_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.clutchIdem_idem

#check TopComb.continuous_clutchIncl
/-- info: 'TopComb.continuous_clutchIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchIncl

#check TopComb.continuous_clutchProj
/-- info: 'TopComb.continuous_clutchProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchProj

#check TopComb.continuous_clutchIdem
/-- info: 'TopComb.continuous_clutchIdem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_clutchIdem

#check TopComb.exists_isClutching
/-- info: 'TopComb.exists_isClutching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClutching

#check TopComb.IsClutching.whitneySum
/-- info: 'TopComb.IsClutching.whitneySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.whitneySum

#check TopComb.isClutching_product
/-- info: 'TopComb.isClutching_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClutching_product

#check TopComb.IsClutching.exists_homotopy
/-- info: 'TopComb.IsClutching.exists_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.exists_homotopy

#check TopComb.IsClutching.nonempty_iso_product
/-- info: 'TopComb.IsClutching.nonempty_iso_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.nonempty_iso_product

#check TopComb.exists_transitionFamily
/-- info: 'TopComb.exists_transitionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transitionFamily

#check TopComb.exists_isClutching_of_bundle
/-- info: 'TopComb.exists_isClutching_of_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isClutching_of_bundle

#check TopComb.IsClutching.nonempty_iso_of_homotopy
/-- info: 'TopComb.IsClutching.nonempty_iso_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.nonempty_iso_of_homotopy

#check TopComb.quarter_cos_sin
/-- info: 'TopComb.quarter_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quarter_cos_sin

#check TopComb.isContinuousFamily_prodQuarterTurn
/-- info: 'TopComb.isContinuousFamily_prodQuarterTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_prodQuarterTurn

#check TopComb.prodQuarterTurn_zero
/-- info: 'TopComb.prodQuarterTurn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodQuarterTurn_zero

#check TopComb.prodQuarterTurn_one
/-- info: 'TopComb.prodQuarterTurn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodQuarterTurn_one

#check TopComb.prodQuarterTurn_one_symm
/-- info: 'TopComb.prodQuarterTurn_one_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodQuarterTurn_one_symm

#check TopComb.IsContinuousFamily.prodCongr
/-- info: 'TopComb.IsContinuousFamily.prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.prodCongr

#check TopComb.isContinuousFamily_const
/-- info: 'TopComb.isContinuousFamily_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_const

#check TopComb.IsClutching.cls_add
/-- info: 'TopComb.IsClutching.cls_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.cls_add

#check TopComb.IsClutching.exists_homotopy_of_eq_zsmul
/-- info: 'TopComb.IsClutching.exists_homotopy_of_eq_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.exists_homotopy_of_eq_zsmul

#check TopComb.IsClutching.exists_eq_zsmul_of_sq
/-- info: 'TopComb.IsClutching.exists_eq_zsmul_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.exists_eq_zsmul_of_sq

#check TopComb.exists_homotopy_sq
/-- info: 'TopComb.exists_homotopy_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_sq

#check TopComb.Suspension.mapFun_mapFun
/-- info: 'TopComb.Suspension.mapFun_mapFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.mapFun_mapFun

#check TopComb.Suspension.continuous_mapFun
/-- info: 'TopComb.Suspension.continuous_mapFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Suspension.continuous_mapFun

#check TopComb.finrank_withLp_prod_real
/-- info: 'TopComb.finrank_withLp_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_withLp_prod_real

#check TopComb.nonempty_sphere_homeomorph
/-- info: 'TopComb.nonempty_sphere_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_sphere_homeomorph

#check TopComb.nonempty_onePoint_homeomorph_sphere
/-- info: 'TopComb.nonempty_onePoint_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_onePoint_homeomorph_sphere

#check TopComb.finite_sphere_real
/-- info: 'TopComb.finite_sphere_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_sphere_real

#check TopComb.exists_linearEquiv_path
/-- info: 'TopComb.exists_linearEquiv_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearEquiv_path

#check TopComb.isStablyTrivial_product
/-- info: 'TopComb.isStablyTrivial_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_product

#check TopComb.nonempty_iso_product_of_finite
/-- info: 'TopComb.nonempty_iso_product_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_iso_product_of_finite

#check TopComb.KTheory.kBundleEquiv_natCast
/-- info: 'TopComb.KTheory.kBundleEquiv_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundleEquiv_natCast

#check TopComb.KTheory.kBundleEquiv_intCast
/-- info: 'TopComb.KTheory.kBundleEquiv_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.kBundleEquiv_intCast

#check TopComb.KTheory.forall_exists_eq_intCast_iff
/-- info: 'TopComb.KTheory.forall_exists_eq_intCast_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.forall_exists_eq_intCast_iff

#check TopComb.KTheory.exists_eq_intCast_of_homeomorph
/-- info: 'TopComb.KTheory.exists_eq_intCast_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_intCast_of_homeomorph

#check TopComb.KTheory.unitComplexK_apply
/-- info: 'TopComb.KTheory.unitComplexK_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.unitComplexK_apply

#check TopComb.KTheory.unitKEquiv_pull
/-- info: 'TopComb.KTheory.unitKEquiv_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.unitKEquiv_pull

#check TopComb.KTheory.forall_reducedContinuousK_eq_zero_iff
/-- info: 'TopComb.KTheory.forall_reducedContinuousK_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.forall_reducedContinuousK_eq_zero_iff

#check TopComb.KTheory.isCompactT2_unitSphere
/-- info: 'TopComb.KTheory.isCompactT2_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isCompactT2_unitSphere

#check TopComb.KTheory.exists_eq_intCast_onePoint
/-- info: 'TopComb.KTheory.exists_eq_intCast_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_intCast_onePoint

#check TopComb.KTheory.exists_eq_intCast_sphere
/-- info: 'TopComb.KTheory.exists_eq_intCast_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_intCast_sphere

#check TopComb.isStablyTrivial_of_homeomorph_sphere
/-- info: 'TopComb.isStablyTrivial_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_of_homeomorph_sphere

#check TopComb.isStablyTrivial_suspension_sphere
/-- info: 'TopComb.isStablyTrivial_suspension_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_suspension_sphere

#check TopComb.isStablyTrivial_suspension_suspension_complexSphere
/-- info: 'TopComb.isStablyTrivial_suspension_suspension_complexSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStablyTrivial_suspension_suspension_complexSphere

#check TopComb.IsContinuousFamily.complexified
/-- info: 'TopComb.IsContinuousFamily.complexified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.complexified

#check TopComb.complexifiedProdEquiv_prodCongr
/-- info: 'TopComb.complexifiedProdEquiv_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedProdEquiv_prodCongr

#check TopComb.IsClutching.exists_two_nsmul_eq
/-- info: 'TopComb.IsClutching.exists_two_nsmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.exists_two_nsmul_eq

#check TopComb.exists_two_nsmul_eq_suspension
/-- info: 'TopComb.exists_two_nsmul_eq_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_two_nsmul_eq_suspension

#check TopComb.continuous_family_matrix
/-- info: 'TopComb.continuous_family_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_family_matrix

#check TopComb.exists_family_extension_matrix
/-- info: 'TopComb.exists_family_extension_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_family_extension_matrix

#check TopComb.exists_family_extension
/-- info: 'TopComb.exists_family_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_family_extension

#check TopComb.exists_homotopy_add
/-- info: 'TopComb.exists_homotopy_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_add

#check TopComb.nonempty_product_iso_of_quotient
/-- info: 'TopComb.nonempty_product_iso_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_product_iso_of_quotient

#check TopComb.isContinuousFamily_transition
/-- info: 'TopComb.isContinuousFamily_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_transition

#check TopComb.KTheory.MvNEquiv.map_star
/-- info: 'TopComb.KTheory.MvNEquiv.map_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.MvNEquiv.map_star

#check TopComb.KTheory.Proj.conj_apply
/-- info: 'TopComb.KTheory.Proj.conj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.conj_apply

#check TopComb.KTheory.Proj.conj_blockSum
/-- info: 'TopComb.KTheory.Proj.conj_blockSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.conj_blockSum

#check TopComb.KTheory.Proj.conj_kron
/-- info: 'TopComb.KTheory.Proj.conj_kron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.conj_kron

#check TopComb.KTheory.Proj.conj_one
/-- info: 'TopComb.KTheory.Proj.conj_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.conj_one

#check TopComb.KTheory.conjK_toK
/-- info: 'TopComb.KTheory.conjK_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_toK

#check TopComb.KTheory.conjK_pull
/-- info: 'TopComb.KTheory.conjK_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_pull

#check TopComb.KTheory.trace_bottClutch_idem
/-- info: 'TopComb.KTheory.trace_bottClutch_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.trace_bottClutch_idem

#check TopComb.KTheory.planeTurn_conj
/-- info: 'TopComb.KTheory.planeTurn_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.planeTurn_conj

#check TopComb.KTheory.planeTurn_mul
/-- info: 'TopComb.KTheory.planeTurn_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.planeTurn_mul

#check TopComb.KTheory.conjK_bottK
/-- info: 'TopComb.KTheory.conjK_bottK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_bottK

#check TopComb.KTheory.ConjSign.of_homeomorph
/-- info: 'TopComb.KTheory.ConjSign.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ConjSign.of_homeomorph

#check TopComb.KTheory.eq_zero_of_two_mul_eq_zero
/-- info: 'TopComb.KTheory.eq_zero_of_two_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_zero_of_two_mul_eq_zero

#check TopComb.KTheory.conjK_eq_self_of_contractible
/-- info: 'TopComb.KTheory.conjK_eq_self_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_eq_self_of_contractible

#check TopComb.KTheory.conjSign_sphere2
/-- info: 'TopComb.KTheory.conjSign_sphere2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjSign_sphere2

#check TopComb.KTheory.conjK_eq_neg_of_sphere2
/-- info: 'TopComb.KTheory.conjK_eq_neg_of_sphere2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_eq_neg_of_sphere2

#check TopComb.KTheory.unitKEquiv_bottClass
/-- info: 'TopComb.KTheory.unitKEquiv_bottClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.unitKEquiv_bottClass

#check TopComb.KTheory.pull_const_planeBott
/-- info: 'TopComb.KTheory.pull_const_planeBott' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_const_planeBott

#check TopComb.KTheory.conjK_planeBott
/-- info: 'TopComb.KTheory.conjK_planeBott' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjK_planeBott

#check TopComb.KTheory.ConjSign.suspension
/-- info: 'TopComb.KTheory.ConjSign.suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ConjSign.suspension

#check TopComb.KTheory.conjSign_onePoint
/-- info: 'TopComb.KTheory.conjSign_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjSign_onePoint

#check TopComb.KTheory.conjSign_sphere
/-- info: 'TopComb.KTheory.conjSign_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.conjSign_sphere

#check TopComb.KTheory.exists_eq_intCast_of_conjK_eq
/-- info: 'TopComb.KTheory.exists_eq_intCast_of_conjK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_eq_intCast_of_conjK_eq

#check TopComb.IsClutching.exists_conjK_eq
/-- info: 'TopComb.IsClutching.exists_conjK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClutching.exists_conjK_eq

#check TopComb.complexifiedConj_conj
/-- info: 'TopComb.complexifiedConj_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedConj_conj

#check TopComb.complexifiedEquiv_conj
/-- info: 'TopComb.complexifiedEquiv_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexifiedEquiv_conj

#check TopComb.exists_two_nsmul_eq_suspension_sphere
/-- info: 'TopComb.exists_two_nsmul_eq_suspension_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_two_nsmul_eq_suspension_sphere

#check TopComb.mem_unitaryGroup_iff_orthonormal
/-- info: 'TopComb.mem_unitaryGroup_iff_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_unitaryGroup_iff_orthonormal

#check TopComb.orthonormalization_mem
/-- info: 'TopComb.orthonormalization_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthonormalization_mem

#check TopComb.orthonormalization_eq_self
/-- info: 'TopComb.orthonormalization_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthonormalization_eq_self

#check TopComb.continuous_orthonormalization
/-- info: 'TopComb.continuous_orthonormalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthonormalization

#check TopComb.blockCoordinates_apply
/-- info: 'TopComb.blockCoordinates_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockCoordinates_apply

#check TopComb.linearIndependent_blockMatrix
/-- info: 'TopComb.linearIndependent_blockMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_blockMatrix

#check TopComb.IsContinuousFamily.continuous_blockMatrix
/-- info: 'TopComb.IsContinuousFamily.continuous_blockMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsContinuousFamily.continuous_blockMatrix

#check TopComb.blockMatrix_prodCongr
/-- info: 'TopComb.blockMatrix_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.blockMatrix_prodCongr

#check TopComb.exists_unitary_homotopy_of_family
/-- info: 'TopComb.exists_unitary_homotopy_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unitary_homotopy_of_family

#check TopComb.nullhomotopic_of_comp_isNConnected
/-- info: 'TopComb.nullhomotopic_of_comp_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_of_comp_isNConnected

#check TopComb.isNConnected_unitary_fromBlocksOne
/-- info: 'TopComb.isNConnected_unitary_fromBlocksOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_unitary_fromBlocksOne

#check TopComb.nullhomotopic_unitaryGroup_of_family
/-- info: 'TopComb.nullhomotopic_unitaryGroup_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_unitaryGroup_of_family

#check TopComb.nullhomotopic_orthogonalGroup_of_family
/-- info: 'TopComb.nullhomotopic_orthogonalGroup_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_orthogonalGroup_of_family

#check TopComb.isContinuousFamily_unitary
/-- info: 'TopComb.isContinuousFamily_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuousFamily_unitary

#check TopComb.nonempty_unitSphere
/-- info: 'TopComb.nonempty_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_unitSphere

#check TopComb.nullhomotopic_unitaryGroup
/-- info: 'TopComb.nullhomotopic_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_unitaryGroup

#check TopComb.subsingleton_homotopyGroup_unitaryGroup
/-- info: 'TopComb.subsingleton_homotopyGroup_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_unitaryGroup

#check TopComb.nullhomotopic_orthogonalSq
/-- info: 'TopComb.nullhomotopic_orthogonalSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_orthogonalSq

#check TopComb.nullhomotopic_sq_orthogonalGroup
/-- info: 'TopComb.nullhomotopic_sq_orthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_sq_orthogonalGroup

#check TopComb.nullhomotopic_sq_orthogonalGroup_even
/-- info: 'TopComb.nullhomotopic_sq_orthogonalGroup_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_sq_orthogonalGroup_even

#check TopComb.homotopyGroup_mul_self_eq_one
/-- info: 'TopComb.homotopyGroup_mul_self_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mul_self_eq_one

#check TopComb.homotopyGroup_mul_self_eq_one_even
/-- info: 'TopComb.homotopyGroup_mul_self_eq_one_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mul_self_eq_one_even

#check TopComb.nullhomotopic_sq_orthogonalGroup_odd
/-- info: 'TopComb.nullhomotopic_sq_orthogonalGroup_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_sq_orthogonalGroup_odd

#check TopComb.homotopyGroup_mul_self_eq_one_odd
/-- info: 'TopComb.homotopyGroup_mul_self_eq_one_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mul_self_eq_one_odd

#check TopComb.homotopyGroup_mul_self_eq_one_of_mod_four
/-- info: 'TopComb.homotopyGroup_mul_self_eq_one_of_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyGroup_mul_self_eq_one_of_mod_four
