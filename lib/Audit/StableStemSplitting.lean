module

import TopComb.EquivariantHomotopy.StableStemSplitting.FreePowers
import TopComb.EquivariantHomotopy.StableStemSplitting.GSetBasis
import TopComb.EquivariantHomotopy.StableStemSplitting.StemModule
import TopComb.EquivariantHomotopy.StableStemSplitting.Transfer

/-! # Axiom audit of the splitting of `ω₀ᴳ`

Prints the definitions and results of `EquivariantHomotopy/StableStemSplitting/` (the splitting of
the ring `ω₀ᴳ`, the elements `x_H = ζ_H(1_H)`, the transfer map of a finite `G`-set, bases of the
groups of stable maps into a finite `G`-set, and the groups `ω₀ᴳ(X; Y)` as modules over `ω₀ᴳ`, after
T. tom Dieck, *Transformation Groups*, Section II.8) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableStemSplitting.lean`.
-/

#check @TopComb.AddBasepoint.cut
/--
info: 'TopComb.AddBasepoint.cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.cut

#check @TopComb.AddBasepoint.cut_of_mem
/--
info: 'TopComb.AddBasepoint.cut_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.cut_of_mem

#check @TopComb.AddBasepoint.cut_of_notMem
/--
info: 'TopComb.AddBasepoint.cut_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.cut_of_notMem

#check @TopComb.AddBasepoint.smul_mem_inter_iff
/--
info: 'TopComb.AddBasepoint.smul_mem_inter_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.smul_mem_inter_iff

#check @TopComb.AddBasepoint.cut_comp_cut
/--
info: 'TopComb.AddBasepoint.cut_comp_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.cut_comp_cut

#check @TopComb.AddBasepoint.cut_empty
/--
info: 'TopComb.AddBasepoint.cut_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.cut_empty

#check @TopComb.AddBasepoint.incl_comp_cut_compl_homotopic
/--
info: 'TopComb.AddBasepoint.incl_comp_cut_compl_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.incl_comp_cut_compl_homotopic

#check @TopComb.StableClasses.cutHom
/--
info: 'TopComb.StableClasses.cutHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom

#check @TopComb.StableClasses.cutHom_apply
/--
info: 'TopComb.StableClasses.cutHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_apply

#check @TopComb.StableClasses.cutHom_cutHom
/--
info: 'TopComb.StableClasses.cutHom_cutHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_cutHom

#check @TopComb.StableClasses.cutHom_empty
/--
info: 'TopComb.StableClasses.cutHom_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_empty

#check @TopComb.StableClasses.cutHom_congr
/--
info: 'TopComb.StableClasses.cutHom_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_congr

#check @TopComb.StableClasses.eq_zero_of_cutHom_eq_zero
/--
info: 'TopComb.StableClasses.eq_zero_of_cutHom_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.eq_zero_of_cutHom_eq_zero

#check @TopComb.StableClasses.cutHom_add_cutHom_compl
/--
info: 'TopComb.StableClasses.cutHom_add_cutHom_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_add_cutHom_compl

#check @TopComb.StableClasses.cutHom_union
/--
info: 'TopComb.StableClasses.cutHom_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_union

#check @TopComb.StableClasses.cutHom_univ
/--
info: 'TopComb.StableClasses.cutHom_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.cutHom_univ

#check @TopComb.StableClasses.sum_cutHom_fibre
/--
info: 'TopComb.StableClasses.sum_cutHom_fibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.sum_cutHom_fibre

#check @TopComb.continuousConstSMul_addBasepoint
/--
info: 'TopComb.continuousConstSMul_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_addBasepoint

#check @TopComb.freeProductInclusion
/--
info: 'TopComb.freeProductInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeProductInclusion

#check @TopComb.continuousSMul_addBasepoint_prod
/--
info: 'TopComb.continuousSMul_addBasepoint_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_addBasepoint_prod

#check @TopComb.inducedToProduct
/--
info: 'TopComb.inducedToProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToProduct

#check @TopComb.inducedToProduct_mk
/--
info: 'TopComb.inducedToProduct_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToProduct_mk

#check @TopComb.continuous_mk_inv_smul
/--
info: 'TopComb.continuous_mk_inv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_mk_inv_smul

#check @TopComb.productToInduced
/--
info: 'TopComb.productToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToInduced

#check @TopComb.inducedToProduct_comp
/--
info: 'TopComb.inducedToProduct_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedToProduct_comp

#check @TopComb.productToInduced_comp
/--
info: 'TopComb.productToInduced_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productToInduced_comp

#check @TopComb.freeProductEquiv
/--
info: 'TopComb.freeProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeProductEquiv

#check @TopComb.freeProductEquiv_apply
/--
info: 'TopComb.freeProductEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeProductEquiv_apply

#check @TopComb.consPower
/--
info: 'TopComb.consPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consPower

#check @TopComb.unconsPower
/--
info: 'TopComb.unconsPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unconsPower

#check @TopComb.consPower_comp
/--
info: 'TopComb.consPower_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consPower_comp

#check @TopComb.unconsPower_comp
/--
info: 'TopComb.unconsPower_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unconsPower_comp

#check @TopComb.freePowerEquiv
/--
info: 'TopComb.freePowerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freePowerEquiv

#check @TopComb.smul_mk_one_quotient
/--
info: 'TopComb.smul_mk_one_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mk_one_quotient

#check @TopComb.quotientToInduced
/--
info: 'TopComb.quotientToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientToInduced

#check @TopComb.quotientToInduced_one
/--
info: 'TopComb.quotientToInduced_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientToInduced_one

#check @TopComb.quotientProjection
/--
info: 'TopComb.quotientProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientProjection

#check @TopComb.IsOrbitRepresentatives.orbitInclusion_ofInduced_quotient
/--
info: 'TopComb.IsOrbitRepresentatives.orbitInclusion_ofInduced_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitInclusion_ofInduced_quotient

#check @TopComb.StableClasses.orbitInsertion_map_orbitUnit
/--
info: 'TopComb.StableClasses.orbitInsertion_map_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitInsertion_map_orbitUnit

#check @TopComb.IsOrbitRepresentatives.stemProductEquiv
/--
info: 'TopComb.IsOrbitRepresentatives.stemProductEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.stemProductEquiv

#check @TopComb.IsOrbitRepresentatives.stemProductEquiv_pointClass
/--
info: 'TopComb.IsOrbitRepresentatives.stemProductEquiv_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.stemProductEquiv_pointClass

#check @TopComb.IsOrbitRepresentatives.classBasis
/--
info: 'TopComb.IsOrbitRepresentatives.classBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.classBasis

#check @TopComb.IsOrbitRepresentatives.classBasis_mk
/--
info: 'TopComb.IsOrbitRepresentatives.classBasis_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.classBasis_mk

#check @TopComb.IsObjectRepresentatives
/--
info: 'TopComb.IsObjectRepresentatives' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives

#check @TopComb.exists_isObjectRepresentatives
/--
info: 'TopComb.exists_isObjectRepresentatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isObjectRepresentatives

#check @TopComb.IsObjectRepresentatives.ofOrbit
/--
info: 'TopComb.IsObjectRepresentatives.ofOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.ofOrbit

#check @TopComb.IsObjectRepresentatives.ofOrbit_spec
/--
info: 'TopComb.IsObjectRepresentatives.ofOrbit_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.ofOrbit_spec

#check @TopComb.IsObjectRepresentatives.surjective_ofOrbit
/--
info: 'TopComb.IsObjectRepresentatives.surjective_ofOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.surjective_ofOrbit

#check @TopComb.IsObjectRepresentatives.classBasis_eq
/--
info: 'TopComb.IsObjectRepresentatives.classBasis_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.classBasis_eq

#check @TopComb.IsObjectRepresentatives.orbitIndexEquiv
/--
info: 'TopComb.IsObjectRepresentatives.orbitIndexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.orbitIndexEquiv

#check @TopComb.IsObjectRepresentatives.pointBasis
/--
info: 'TopComb.IsObjectRepresentatives.pointBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.pointBasis

#check @TopComb.IsObjectRepresentatives.pointBasis_apply
/--
info: 'TopComb.IsObjectRepresentatives.pointBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.pointBasis_apply

#check @TopComb.StableClasses.orbitSourceEquiv
/--
info: 'TopComb.StableClasses.orbitSourceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitSourceEquiv

#check @TopComb.StableClasses.orbitSourceEquiv_apply
/--
info: 'TopComb.StableClasses.orbitSourceEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitSourceEquiv_apply

#check @TopComb.IsObjectRepresentatives.orbitMapBasis
/--
info: 'TopComb.IsObjectRepresentatives.orbitMapBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.orbitMapBasis

#check @TopComb.IsObjectRepresentatives.map_res_orbitMapBasis
/--
info: 'TopComb.IsObjectRepresentatives.map_res_orbitMapBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsObjectRepresentatives.map_res_orbitMapBasis

#check @TopComb.StableClasses.orbitUnit_eq
/--
info: 'TopComb.StableClasses.orbitUnit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitUnit_eq

#check @TopComb.StableClasses.map_orbitUnit
/--
info: 'TopComb.StableClasses.map_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_orbitUnit

#check @TopComb.pointClass
/--
info: 'TopComb.pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass

#check @TopComb.pointClass_eq_map
/--
info: 'TopComb.pointClass_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass_eq_map

#check @TopComb.map_pointClass
/--
info: 'TopComb.map_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_pointClass

#check @TopComb.pointClass_conj
/--
info: 'TopComb.pointClass_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass_conj

#check @TopComb.IsOrbitRepresentatives
/--
info: 'TopComb.IsOrbitRepresentatives' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives

#check @TopComb.IsOrbitRepresentatives.exists_representatives
/--
info: 'TopComb.IsOrbitRepresentatives.exists_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.exists_representatives

#check @TopComb.IsOrbitRepresentatives.smul_eq
/--
info: 'TopComb.IsOrbitRepresentatives.smul_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.smul_eq

#check @TopComb.IsOrbitRepresentatives.index
/--
info: 'TopComb.IsOrbitRepresentatives.index' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.index

#check @TopComb.IsOrbitRepresentatives.index_smul
/--
info: 'TopComb.IsOrbitRepresentatives.index_smul' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.index_smul

#check @TopComb.IsOrbitRepresentatives.index_eq_iff
/--
info: 'TopComb.IsOrbitRepresentatives.index_eq_iff' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.index_eq_iff

#check @TopComb.IsOrbitRepresentatives.index_smul_eq
/--
info: 'TopComb.IsOrbitRepresentatives.index_smul_eq' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.index_smul_eq

#check @TopComb.smul_one_quotient
/--
info: 'TopComb.smul_one_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_one_quotient

#check @TopComb.IsOrbitRepresentatives.orbitInclusion
/--
info: 'TopComb.IsOrbitRepresentatives.orbitInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitInclusion

#check @TopComb.IsOrbitRepresentatives.orbitInclusion_coe
/--
info: 'TopComb.IsOrbitRepresentatives.orbitInclusion_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitInclusion_coe

#check @TopComb.IsOrbitRepresentatives.orbitCollapse
/--
info: 'TopComb.IsOrbitRepresentatives.orbitCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitCollapse

#check @TopComb.IsOrbitRepresentatives.orbitCollapse_smul
/--
info: 'TopComb.IsOrbitRepresentatives.orbitCollapse_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitCollapse_smul

#check @TopComb.IsOrbitRepresentatives.orbitCollapse_of_ne
/--
info: 'TopComb.IsOrbitRepresentatives.orbitCollapse_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitCollapse_of_ne

#check @TopComb.IsOrbitRepresentatives.orbitInclusion_comp_orbitCollapse
/--
info: 'TopComb.IsOrbitRepresentatives.orbitInclusion_comp_orbitCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.orbitInclusion_comp_orbitCollapse

#check @TopComb.IsOrbitRepresentatives.projection_comp_orbitCollapse
/--
info: 'TopComb.IsOrbitRepresentatives.projection_comp_orbitCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.projection_comp_orbitCollapse

#check @TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion
/--
info: 'TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion

#check @TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion_of_ne
/--
info: 'TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitRepresentatives.projection_comp_orbitInclusion_of_ne

#check @TopComb.StableClasses.orbitInsertion
/--
info: 'TopComb.StableClasses.orbitInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitInsertion

#check @TopComb.StableClasses.orbitProjectionHom_orbitInsertion
/--
info: 'TopComb.StableClasses.orbitProjectionHom_orbitInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_orbitInsertion

#check @TopComb.StableClasses.orbitProjectionHom_orbitInsertion_of_ne
/--
info: 'TopComb.StableClasses.orbitProjectionHom_orbitInsertion_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_orbitInsertion_of_ne

#check @TopComb.StableClasses.eq_zero_of_orbitProjectionHom
/--
info: 'TopComb.StableClasses.eq_zero_of_orbitProjectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.eq_zero_of_orbitProjectionHom

#check @TopComb.StableClasses.orbitProjectionsEquiv
/--
info: 'TopComb.StableClasses.orbitProjectionsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionsEquiv

#check @TopComb.StableClasses.orbitProjectionsEquiv_apply
/--
info: 'TopComb.StableClasses.orbitProjectionsEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionsEquiv_apply

#check @TopComb.StableClasses.orbitProjectionsEquiv_orbitInsertion
/--
info: 'TopComb.StableClasses.orbitProjectionsEquiv_orbitInsertion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionsEquiv_orbitInsertion

#check @TopComb.StableClasses.classOfMap
/--
info: 'TopComb.StableClasses.classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.classOfMap

#check @TopComb.StableClasses.stab_mk_repSmashMap
/--
info: 'TopComb.StableClasses.stab_mk_repSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stab_mk_repSmashMap

#check @TopComb.StableClasses.stableClass_mk_repSmashMap
/--
info: 'TopComb.StableClasses.stableClass_mk_repSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stableClass_mk_repSmashMap

#check @TopComb.StableClasses.map_classOfMap
/--
info: 'TopComb.StableClasses.map_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_classOfMap

#check @TopComb.StableClasses.res_classOfMap
/--
info: 'TopComb.StableClasses.res_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.res_classOfMap

#check @TopComb.StableClasses.infl_classOfMap
/--
info: 'TopComb.StableClasses.infl_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.infl_classOfMap

#check @TopComb.StableClasses.restrictHom
/--
info: 'TopComb.StableClasses.restrictHom' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.restrictHom

#check @TopComb.StableClasses.map_res_infl
/--
info: 'TopComb.StableClasses.map_res_infl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_res_infl

#check @TopComb.StableClasses.inclusionHom
/--
info: 'TopComb.StableClasses.inclusionHom' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.inclusionHom

#check @TopComb.StableClasses.map_res_res
/--
info: 'TopComb.StableClasses.map_res_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_res_res

#check @TopComb.ZeroSphere.toInfl
/--
info: 'TopComb.ZeroSphere.toInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere.toInfl

#check @TopComb.ZeroSphere.ofInfl
/--
info: 'TopComb.ZeroSphere.ofInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroSphere.ofInfl

#check @TopComb.AddBasepoint.ofInfl
/--
info: 'TopComb.AddBasepoint.ofInfl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.ofInfl

#check @TopComb.StableClasses.map_infl_id
/--
info: 'TopComb.StableClasses.map_infl_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_infl_id

#check @TopComb.IsOrbitPoint.infl
/--
info: 'TopComb.IsOrbitPoint.infl' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.infl

#check @TopComb.StableClasses.map_infl_orbitUnit
/--
info: 'TopComb.StableClasses.map_infl_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_infl_orbitUnit

#check @TopComb.StableClasses.wirthmuller_orbitUnit
/--
info: 'TopComb.StableClasses.wirthmuller_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.wirthmuller_orbitUnit

#check @TopComb.IsOrbitPoint
/--
info: 'TopComb.IsOrbitPoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint

#check @TopComb.isOrbitPoint_quotient
/--
info: 'TopComb.isOrbitPoint_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitPoint_quotient

#check @TopComb.isOrbitPoint_one
/--
info: 'TopComb.isOrbitPoint_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitPoint_one

#check @TopComb.IsOrbitPoint.smul_eq
/--
info: 'TopComb.IsOrbitPoint.smul_eq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.smul_eq

#check @TopComb.IsOrbitPoint.smul_eq_smul
/--
info: 'TopComb.IsOrbitPoint.smul_eq_smul' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.smul_eq_smul

#check @TopComb.IsOrbitPoint.mk_eq_mk_of_smul_eq
/--
info: 'TopComb.IsOrbitPoint.mk_eq_mk_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.mk_eq_mk_of_smul_eq

#check @TopComb.continuousConstSMul_of_discreteSpace
/--
info: 'TopComb.continuousConstSMul_of_discreteSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_of_discreteSpace

#check @TopComb.orbitPointMap
/--
info: 'TopComb.orbitPointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPointMap

#check @TopComb.orbitPointProjection
/--
info: 'TopComb.orbitPointProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPointProjection

#check @TopComb.orbitPointProjection_self
/--
info: 'TopComb.orbitPointProjection_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPointProjection_self

#check @TopComb.orbitPointProjection_of_ne
/--
info: 'TopComb.orbitPointProjection_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPointProjection_of_ne

#check @TopComb.IsOrbitPoint.ofInduced
/--
info: 'TopComb.IsOrbitPoint.ofInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.ofInduced

#check @TopComb.IsOrbitPoint.ofInduced_mk
/--
info: 'TopComb.IsOrbitPoint.ofInduced_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.ofInduced_mk

#check @TopComb.IsOrbitPoint.toInduced
/--
info: 'TopComb.IsOrbitPoint.toInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.toInduced

#check @TopComb.IsOrbitPoint.toInduced_smul
/--
info: 'TopComb.IsOrbitPoint.toInduced_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.toInduced_smul

#check @TopComb.IsOrbitPoint.ofInduced_comp_toInduced
/--
info: 'TopComb.IsOrbitPoint.ofInduced_comp_toInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.ofInduced_comp_toInduced

#check @TopComb.IsOrbitPoint.toInduced_comp_ofInduced
/--
info: 'TopComb.IsOrbitPoint.toInduced_comp_ofInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.toInduced_comp_ofInduced

#check @TopComb.IsOrbitPoint.projection_comp_ofInduced
/--
info: 'TopComb.IsOrbitPoint.projection_comp_ofInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.projection_comp_ofInduced

#check @TopComb.IsOrbitPoint.lift
/--
info: 'TopComb.IsOrbitPoint.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.lift

#check @TopComb.IsOrbitPoint.lift_smul
/--
info: 'TopComb.IsOrbitPoint.lift_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.lift_smul

#check @TopComb.IsOrbitPoint.lift_self
/--
info: 'TopComb.IsOrbitPoint.lift_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.lift_self

#check @TopComb.IsOrbitPoint.ext_map
/--
info: 'TopComb.IsOrbitPoint.ext_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitPoint.ext_map

#check @TopComb.StableClasses.orbitProjectionHom
/--
info: 'TopComb.StableClasses.orbitProjectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom

#check @TopComb.StableClasses.orbitProjectionHom_apply
/--
info: 'TopComb.StableClasses.orbitProjectionHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_apply

#check @TopComb.StableClasses.orbitProjectionHom_map_ofInduced
/--
info: 'TopComb.StableClasses.orbitProjectionHom_map_ofInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_map_ofInduced

#check @TopComb.StableClasses.bijective_map_ofInduced
/--
info: 'TopComb.StableClasses.bijective_map_ofInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.bijective_map_ofInduced

#check @TopComb.StableClasses.orbitProjectionEquiv
/--
info: 'TopComb.StableClasses.orbitProjectionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionEquiv

#check @TopComb.StableClasses.orbitProjectionEquiv_apply
/--
info: 'TopComb.StableClasses.orbitProjectionEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionEquiv_apply

#check @TopComb.StableClasses.orbitExtension
/--
info: 'TopComb.StableClasses.orbitExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitExtension

#check @TopComb.StableClasses.orbitExtension_apply
/--
info: 'TopComb.StableClasses.orbitExtension_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitExtension_apply

#check @TopComb.StableClasses.orbitProjectionHom_orbitExtension
/--
info: 'TopComb.StableClasses.orbitProjectionHom_orbitExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_orbitExtension

#check @TopComb.StableClasses.bijective_orbitExtension
/--
info: 'TopComb.StableClasses.bijective_orbitExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.bijective_orbitExtension

#check @TopComb.StableClasses.orbitUnit
/--
info: 'TopComb.StableClasses.orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitUnit

#check @TopComb.StableClasses.orbitProjectionHom_orbitUnit
/--
info: 'TopComb.StableClasses.orbitProjectionHom_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitProjectionHom_orbitUnit

#check @TopComb.StableClasses.orbitUnit_congr
/--
info: 'TopComb.StableClasses.orbitUnit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.orbitUnit_congr

#check @TopComb.StableClasses.eq_orbitUnit
/--
info: 'TopComb.StableClasses.eq_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.eq_orbitUnit

#check @TopComb.isConjugacyRepresentatives_iff_bijective
/--
info: 'TopComb.isConjugacyRepresentatives_iff_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugacyRepresentatives_iff_bijective

#check @TopComb.exists_isConjugacyRepresentatives_mem
/--
info: 'TopComb.exists_isConjugacyRepresentatives_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isConjugacyRepresentatives_mem

#check @TopComb.IsConjugacyRepresentatives.orbitTypeEquiv
/--
info: 'TopComb.IsConjugacyRepresentatives.orbitTypeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.orbitTypeEquiv

#check @TopComb.AddBasepoint.map_homotopic
/--
info: 'TopComb.AddBasepoint.map_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.map_homotopic

#check @TopComb.AddBasepoint.map_comp
/--
info: 'TopComb.AddBasepoint.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.map_comp

#check @TopComb.AddBasepoint.map_id
/--
info: 'TopComb.AddBasepoint.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.map_id

#check @TopComb.IsFamilyClassifying.bijective_map_addBasepoint
/--
info: 'TopComb.IsFamilyClassifying.bijective_map_addBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.bijective_map_addBasepoint

#check @TopComb.IsFamilyClassifying.nonempty_carrier
/--
info: 'TopComb.IsFamilyClassifying.nonempty_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.nonempty_carrier

#check @TopComb.IsFamilyClassifying.freeUnit_eq
/--
info: 'TopComb.IsFamilyClassifying.freeUnit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.freeUnit_eq

#check @TopComb.IsConjugacyRepresentatives.stemIndexBasis
/--
info: 'TopComb.IsConjugacyRepresentatives.stemIndexBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.stemIndexBasis

#check @TopComb.IsConjugacyRepresentatives.stemIndexBasis_apply
/--
info: 'TopComb.IsConjugacyRepresentatives.stemIndexBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.stemIndexBasis_apply

#check @TopComb.stemIndex_quotient_top
/--
info: 'TopComb.stemIndex_quotient_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex_quotient_top

#check @TopComb.bijective_zsmul_one_stableStem
/--
info: 'TopComb.bijective_zsmul_one_stableStem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_zsmul_one_stableStem

#check @TopComb.IsConjugacyRepresentatives.stemIndexBasis_eq_stemSplitting
/--
info: 'TopComb.IsConjugacyRepresentatives.stemIndexBasis_eq_stemSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugacyRepresentatives.stemIndexBasis_eq_stemSplitting

#check @TopComb.burnsideStemEquiv_quotient
/--
info: 'TopComb.burnsideStemEquiv_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquiv_quotient

#check @TopComb.bijective_zsmul_freeUnit_of_representatives
/--
info: 'TopComb.bijective_zsmul_freeUnit_of_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_zsmul_freeUnit_of_representatives

#check @TopComb.bijective_zsmul_freeUnit
/--
info: 'TopComb.bijective_zsmul_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_zsmul_freeUnit

#check @TopComb.freeUnitEquiv
/--
info: 'TopComb.freeUnitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeUnitEquiv

#check @TopComb.freeUnitEquiv_apply
/--
info: 'TopComb.freeUnitEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeUnitEquiv_apply

#check @TopComb.sphereSmashSpace
/--
info: 'TopComb.sphereSmashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace

#check @TopComb.sphereSmashSpace_mk
/--
info: 'TopComb.sphereSmashSpace_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_mk

#check @TopComb.sphereSmashSpace_translate
/--
info: 'TopComb.sphereSmashSpace_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_translate

#check @TopComb.sphereSmashSpace_translate_of_eq_coe
/--
info: 'TopComb.sphereSmashSpace_translate_of_eq_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_translate_of_eq_coe

#check @TopComb.sphereSmashSpace_translate_of_eq_infty
/--
info: 'TopComb.sphereSmashSpace_translate_of_eq_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_translate_of_eq_infty

#check @TopComb.sphereSmashSpace_comp_stabMap
/--
info: 'TopComb.sphereSmashSpace_comp_stabMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_comp_stabMap

#check @TopComb.sphereSmashSpace_homotopic
/--
info: 'TopComb.sphereSmashSpace_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmashSpace_homotopic

#check @TopComb.sphereActLeft
/--
info: 'TopComb.sphereActLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereActLeft

#check @TopComb.sphereActRight
/--
info: 'TopComb.sphereActRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereActRight

#check @TopComb.stab_sphereActLeft
/--
info: 'TopComb.stab_sphereActLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stab_sphereActLeft

#check @TopComb.stab_sphereActRight
/--
info: 'TopComb.stab_sphereActRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stab_sphereActRight

#check @TopComb.sphereActLeft_stab
/--
info: 'TopComb.sphereActLeft_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereActLeft_stab

#check @TopComb.stableClass_sphereActLeft_congr_same
/--
info: 'TopComb.stableClass_sphereActLeft_congr_same' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass_sphereActLeft_congr_same

#check @TopComb.stableClass_sphereActLeft_congr
/--
info: 'TopComb.stableClass_sphereActLeft_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClass_sphereActLeft_congr

#check @TopComb.exists_common_stemClass_stableClass
/--
info: 'TopComb.exists_common_stemClass_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_stemClass_stableClass

#check @TopComb.StableClasses.stemSMul
/--
info: 'TopComb.StableClasses.stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stemSMul

#check @TopComb.stemSMul_stableClass
/--
info: 'TopComb.stemSMul_stableClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSMul_stableClass

#check @TopComb.stemSMul_stableClass'
/--
info: 'TopComb.stemSMul_stableClass'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSMul_stableClass'

#check @TopComb.stemSMul_smash
/--
info: 'TopComb.stemSMul_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSMul_smash

#check @TopComb.StableClasses.one_stemSMul
/--
info: 'TopComb.StableClasses.one_stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.one_stemSMul

#check @TopComb.StableClasses.mul_stemSMul
/--
info: 'TopComb.StableClasses.mul_stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.mul_stemSMul

#check @TopComb.StableClasses.stemSMul_add
/--
info: 'TopComb.StableClasses.stemSMul_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stemSMul_add

#check @TopComb.StableClasses.add_stemSMul
/--
info: 'TopComb.StableClasses.add_stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.add_stemSMul

#check @TopComb.StableClasses.stemSMulHom
/--
info: 'TopComb.StableClasses.stemSMulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stemSMulHom

#check @TopComb.StableClasses.stemModule
/--
info: 'TopComb.StableClasses.stemModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.stemModule

#check @TopComb.StableClasses.map_stemSMul
/--
info: 'TopComb.StableClasses.map_stemSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_stemSMul

#check @TopComb.stemSMul_eq_mul
/--
info: 'TopComb.stemSMul_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSMul_eq_mul

#check @TopComb.zeroSphereToSphere
/--
info: 'TopComb.zeroSphereToSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereToSphere

#check @TopComb.sphereToZeroSphere
/--
info: 'TopComb.sphereToZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToZeroSphere

#check @TopComb.zeroSphereToSphere_comp
/--
info: 'TopComb.zeroSphereToSphere_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereToSphere_comp

#check @TopComb.sphereToZeroSphere_comp
/--
info: 'TopComb.sphereToZeroSphere_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToZeroSphere_comp

#check @TopComb.zeroStemEquiv
/--
info: 'TopComb.zeroStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquiv

#check @TopComb.zeroStemEquiv_apply
/--
info: 'TopComb.zeroStemEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquiv_apply

#check @TopComb.classOfMap_id_sphereZero
/--
info: 'TopComb.classOfMap_id_sphereZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOfMap_id_sphereZero

#check @TopComb.zeroStemEquiv_id
/--
info: 'TopComb.zeroStemEquiv_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquiv_id

#check @TopComb.map_classOfMap_id_res
/--
info: 'TopComb.map_classOfMap_id_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_classOfMap_id_res

#check @TopComb.inducedSphereZeroMap_comp
/--
info: 'TopComb.inducedSphereZeroMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereZeroMap_comp

#check @TopComb.map_inducedSphereZeroMap_wirthmuller
/--
info: 'TopComb.map_inducedSphereZeroMap_wirthmuller' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_inducedSphereZeroMap_wirthmuller

#check @TopComb.zeroStemEquiv_map_orbitUnit
/--
info: 'TopComb.zeroStemEquiv_map_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroStemEquiv_map_orbitUnit

#check @TopComb.stemSplitting
/--
info: 'TopComb.stemSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplitting

#check @TopComb.stemSplitting_apply
/--
info: 'TopComb.stemSplitting_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplitting_apply

#check @TopComb.bijective_sum_stemSplitting
/--
info: 'TopComb.bijective_sum_stemSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sum_stemSplitting

#check @TopComb.directSum_toAddMonoid_eq_sum
/--
info: 'TopComb.directSum_toAddMonoid_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.directSum_toAddMonoid_eq_sum

#check @TopComb.bijective_toAddMonoid_stemSplitting
/--
info: 'TopComb.bijective_toAddMonoid_stemSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toAddMonoid_stemSplitting

#check @TopComb.stemSplitting_freeUnit
/--
info: 'TopComb.stemSplitting_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplitting_freeUnit

#check @TopComb.freeOrbitMap
/--
info: 'TopComb.freeOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeOrbitMap

#check @TopComb.freeOrbitMap_inl
/--
info: 'TopComb.freeOrbitMap_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeOrbitMap_inl

#check @TopComb.freeUnit
/--
info: 'TopComb.freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeUnit

#check @TopComb.AddBasepoint.map
/--
info: 'TopComb.AddBasepoint.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.map

#check @TopComb.map_freeUnit
/--
info: 'TopComb.map_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_freeUnit

#check @TopComb.zeroSphereFixedPoint
/--
info: 'TopComb.zeroSphereFixedPoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereFixedPoint

#check @TopComb.halfSmashZeroSphere
/--
info: 'TopComb.halfSmashZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashZeroSphere

#check @TopComb.zeroSphereHalfSmash
/--
info: 'TopComb.zeroSphereHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereHalfSmash

#check @TopComb.zeroSphereHalfSmash_comp
/--
info: 'TopComb.zeroSphereHalfSmash_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereHalfSmash_comp

#check @TopComb.halfSmashZeroSphere_comp
/--
info: 'TopComb.halfSmashZeroSphere_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashZeroSphere_comp

#check @TopComb.halfSmashZeroSphereEquiv
/--
info: 'TopComb.halfSmashZeroSphereEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashZeroSphereEquiv

#check @TopComb.zeroSphereSplitting
/--
info: 'TopComb.zeroSphereSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereSplitting

#check @TopComb.zeroSphereSplitting_apply
/--
info: 'TopComb.zeroSphereSplitting_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereSplitting_apply

#check @TopComb.isOrbitPoint_weyl
/--
info: 'TopComb.isOrbitPoint_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitPoint_weyl

#check @TopComb.orbitUnit_isOrbitPoint_weyl
/--
info: 'TopComb.orbitUnit_isOrbitPoint_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitUnit_isOrbitPoint_weyl

#check @TopComb.weylOrbitMap
/--
info: 'TopComb.weylOrbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylOrbitMap

#check @TopComb.orbitToInduced
/--
info: 'TopComb.orbitToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitToInduced

#check @TopComb.orbitToInduced_one
/--
info: 'TopComb.orbitToInduced_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitToInduced_one

#check @TopComb.extend_comp_orbitToInduced
/--
info: 'TopComb.extend_comp_orbitToInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extend_comp_orbitToInduced

#check @TopComb.splitting_orbitUnit
/--
info: 'TopComb.splitting_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitting_orbitUnit

#check @TopComb.freeWeylProjection
/--
info: 'TopComb.freeWeylProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylProjection

#check @TopComb.zeroSphereSplitting_eq
/--
info: 'TopComb.zeroSphereSplitting_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereSplitting_eq

#check @TopComb.freeWeylProjection_comp
/--
info: 'TopComb.freeWeylProjection_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeWeylProjection_comp

#check @TopComb.zeroSphereSplitting_freeUnit
/--
info: 'TopComb.zeroSphereSplitting_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereSplitting_freeUnit

#check @TopComb.bijective_sum_zeroSphereSplitting
/--
info: 'TopComb.bijective_sum_zeroSphereSplitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sum_zeroSphereSplitting

#check @TopComb.SeparatedPoints.transferFun
/--
info: 'TopComb.SeparatedPoints.transferFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferFun

#check @TopComb.SeparatedPoints.transferFun_of_mem
/--
info: 'TopComb.SeparatedPoints.transferFun_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferFun_of_mem

#check @TopComb.SeparatedPoints.transferFun_of_notMem
/--
info: 'TopComb.SeparatedPoints.transferFun_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferFun_of_notMem

#check @TopComb.SeparatedPoints.continuous_transferFun
/--
info: 'TopComb.SeparatedPoints.continuous_transferFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.continuous_transferFun

#check @TopComb.SeparatedPoints.transferFun_smul
/--
info: 'TopComb.SeparatedPoints.transferFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferFun_smul

#check @TopComb.SeparatedPoints.transferMap
/--
info: 'TopComb.SeparatedPoints.transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferMap

#check @TopComb.AddBasepoint.toZeroSphere
/--
info: 'TopComb.AddBasepoint.toZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AddBasepoint.toZeroSphere

#check @TopComb.SeparatedPoints.projection_transferMap
/--
info: 'TopComb.SeparatedPoints.projection_transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.projection_transferMap

#check @TopComb.SeparatedPoints.transferRep
/--
info: 'TopComb.SeparatedPoints.transferRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferRep

#check @TopComb.SeparatedPoints.transferClass
/--
info: 'TopComb.SeparatedPoints.transferClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferClass

#check @TopComb.SeparatedPoints.exists_collapse_homotopic
/--
info: 'TopComb.SeparatedPoints.exists_collapse_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.exists_collapse_homotopic

#check @TopComb.SeparatedPoints.orbitPointProjection_transferFun
/--
info: 'TopComb.SeparatedPoints.orbitPointProjection_transferFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.orbitPointProjection_transferFun

#check @TopComb.SeparatedPoints.transferClass_eq_orbitUnit
/--
info: 'TopComb.SeparatedPoints.transferClass_eq_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.transferClass_eq_orbitUnit

#check @TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass_eq_stemClass
/--
info: 'TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass_eq_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass_eq_stemClass

#check @TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass
/--
info: 'TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass

#check @TopComb.SeparatedPoints.map_transferClass_eq_freeUnit
/--
info: 'TopComb.SeparatedPoints.map_transferClass_eq_freeUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.map_transferClass_eq_freeUnit

#check @TopComb.stemSplitting_freeUnit_eq_transferClass
/--
info: 'TopComb.stemSplitting_freeUnit_eq_transferClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemSplitting_freeUnit_eq_transferClass
