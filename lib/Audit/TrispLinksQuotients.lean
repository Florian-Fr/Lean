import TopComb.Trisp.NerveLink
import TopComb.Trisp.Quotient

/-! Links, stars and cones of trisps, and quotients of trisps by group actions: public statements
and their transitive axioms. -/

#check TopComb.valueMulAction
/--
info: 'TopComb.valueMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueMulAction

#check TopComb.orbitSetoid
/--
info: 'TopComb.orbitSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSetoid

#check TopComb.orbitSetoid_iff
/--
info: 'TopComb.orbitSetoid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSetoid_iff

#check TopComb.orbits
/--
info: 'TopComb.orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbits

#check TopComb.orbitsπ
/--
info: 'TopComb.orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ

#check TopComb.orbitsπ_surjective
/--
info: 'TopComb.orbitsπ_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_surjective

#check TopComb.orbitsπ_eq_iff
/--
info: 'TopComb.orbitsπ_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_eq_iff

#check TopComb.asHom_app_injective
/--
info: 'TopComb.asHom_app_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.asHom_app_injective

#check TopComb.asHom_orbitsπ
/--
info: 'TopComb.asHom_orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.asHom_orbitsπ

#check TopComb.orbitsDesc
/--
info: 'TopComb.orbitsDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsDesc

#check TopComb.orbitsπ_desc
/--
info: 'TopComb.orbitsπ_desc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_desc

#check TopComb.orbits_hom_ext
/--
info: 'TopComb.orbits_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbits_hom_ext

#check TopComb.orbitsCocone
/--
info: 'TopComb.orbitsCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsCocone

#check TopComb.isColimitOrbits
/--
info: 'TopComb.isColimitOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isColimitOrbits

#check TopComb.orbitSSet
/--
info: 'TopComb.orbitSSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSSet

#check TopComb.orbitsπ_mem_nonDegenerate_iff
/--
info: 'TopComb.orbitsπ_mem_nonDegenerate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsπ_mem_nonDegenerate_iff

#check TopComb.nonsingular_orbits
/--
info: 'TopComb.nonsingular_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonsingular_orbits

#check TopComb.topOrbitSetoid
/--
info: 'TopComb.topOrbitSetoid' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topOrbitSetoid

#check TopComb.realizationAction
/--
info: 'TopComb.realizationAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationAction

#check TopComb.RealizationOrbits
/--
info: 'TopComb.RealizationOrbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealizationOrbits

#check TopComb.realizationOrbitsπ
/--
info: 'TopComb.realizationOrbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationOrbitsπ

#check TopComb.realizationAction_orbitsπ
/--
info: 'TopComb.realizationAction_orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationAction_orbitsπ

#check TopComb.orbitsRealizationMap
/--
info: 'TopComb.orbitsRealizationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsRealizationMap

#check TopComb.orbitsRealizationInv
/--
info: 'TopComb.orbitsRealizationInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsRealizationInv

#check TopComb.map_orbitsπ_inv
/--
info: 'TopComb.map_orbitsπ_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_orbitsπ_inv

#check TopComb.orbitsRealizationHomeomorph
/--
info: 'TopComb.orbitsRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsRealizationHomeomorph

#check TopComb.orbitsRealizationHomeomorph_mk
/--
info: 'TopComb.orbitsRealizationHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitsRealizationHomeomorph_mk

#check TopComb.GluingData.orbitGluing
/--
info: 'TopComb.GluingData.orbitGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitGluing

#check TopComb.GluingData.face_orbitsπ
/--
info: 'TopComb.GluingData.face_orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.face_orbitsπ

#check TopComb.GluingData.vertex_orbitsπ
/--
info: 'TopComb.GluingData.vertex_orbitsπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertex_orbitsπ

#check TopComb.GluingData.app_vertex
/--
info: 'TopComb.GluingData.app_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.app_vertex

#check TopComb.GluingData.vertex_fixed
/--
info: 'TopComb.GluingData.vertex_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertex_fixed

#check TopComb.GluingData.FixesCommonVertices
/--
info: 'TopComb.GluingData.FixesCommonVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.FixesCommonVertices

#check TopComb.GluingData.isRegular_orbits
/--
info: 'TopComb.GluingData.isRegular_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isRegular_orbits

#check TopComb.GluingData.toSSetAction
/--
info: 'TopComb.GluingData.toSSetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.toSSetAction

#check TopComb.GluingData.orbitsToSSetHom
/--
info: 'TopComb.GluingData.orbitsToSSetHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitsToSSetHom

#check TopComb.GluingData.orbitsToSSetHom_ofSimplex
/--
info: 'TopComb.GluingData.orbitsToSSetHom_ofSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitsToSSetHom_ofSimplex

#check TopComb.GluingData.orbitsToSSetInv
/--
info: 'TopComb.GluingData.orbitsToSSetInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitsToSSetInv

#check TopComb.GluingData.orbitsToSSetIso
/--
info: 'TopComb.GluingData.orbitsToSSetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitsToSSetIso

#check TopComb.GluingData.orbitGluingSpaceHomeomorph
/--
info: 'TopComb.GluingData.orbitGluingSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.orbitGluingSpaceHomeomorph

#check TopComb.GluingData.faceEmb_trans
/--
info: 'TopComb.GluingData.faceEmb_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.faceEmb_trans

#check TopComb.GluingData.faceEmb_refl
/--
info: 'TopComb.GluingData.faceEmb_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.faceEmb_refl

#check TopComb.GluingData.SimplexOn
/--
info: 'TopComb.GluingData.SimplexOn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn

#check TopComb.GluingData.SimplexOn.restrict
/--
info: 'TopComb.GluingData.SimplexOn.restrict' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.restrict

#check TopComb.GluingData.SimplexOn.vertex
/--
info: 'TopComb.GluingData.SimplexOn.vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.vertex

#check TopComb.GluingData.SimplexOn.vertex_restrict
/--
info: 'TopComb.GluingData.SimplexOn.vertex_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.vertex_restrict

#check TopComb.GluingData.SimplexOn.ofSimplex
/--
info: 'TopComb.GluingData.SimplexOn.ofSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.ofSimplex

#check TopComb.GluingData.SimplexOn.ofSimplex_val
/--
info: 'TopComb.GluingData.SimplexOn.ofSimplex_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.ofSimplex_val

#check TopComb.GluingData.SimplexOn.vertex_ofSimplex
/--
info: 'TopComb.GluingData.SimplexOn.vertex_ofSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.vertex_ofSimplex

#check TopComb.GluingData.SimplexOn.restrict_ofSimplex
/--
info: 'TopComb.GluingData.SimplexOn.restrict_ofSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.restrict_ofSimplex

#check TopComb.GluingData.SimplexOn.equivSimplex
/--
info: 'TopComb.GluingData.SimplexOn.equivSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.equivSimplex

#check TopComb.GluingData.SimplexOn.congr
/--
info: 'TopComb.GluingData.SimplexOn.congr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.congr

#check TopComb.GluingData.SimplexOn.vertex_congr
/--
info: 'TopComb.GluingData.SimplexOn.vertex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.vertex_congr

#check TopComb.GluingData.SimplexOn.toSimplex
/--
info: 'TopComb.GluingData.SimplexOn.toSimplex' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.toSimplex

#check TopComb.GluingData.SimplexOn.restrict_toSimplex
/--
info: 'TopComb.GluingData.SimplexOn.restrict_toSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.restrict_toSimplex

#check TopComb.GluingData.SimplexOn.toSimplex_injective
/--
info: 'TopComb.GluingData.SimplexOn.toSimplex_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.toSimplex_injective

#check TopComb.GluingData.SimplexOn.toSimplex_restrict_symm
/--
info: 'TopComb.GluingData.SimplexOn.toSimplex_restrict_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.toSimplex_restrict_symm

#check TopComb.GluingData.IsCut
/--
info: 'TopComb.GluingData.IsCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsCut

#check TopComb.GluingData.isCut_empty
/--
info: 'TopComb.GluingData.isCut_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isCut_empty

#check TopComb.GluingData.isCut_univ
/--
info: 'TopComb.GluingData.isCut_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isCut_univ

#check TopComb.GluingData.ConeSimplex
/--
info: 'TopComb.GluingData.ConeSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex

#check TopComb.GluingData.ConeSimplex.restrict
/--
info: 'TopComb.GluingData.ConeSimplex.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.restrict

#check TopComb.GluingData.cone
/--
info: 'TopComb.GluingData.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cone

#check TopComb.GluingData.faceEmb_cone
/--
info: 'TopComb.GluingData.faceEmb_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.faceEmb_cone

#check TopComb.GluingData.coneBaseSimplex
/--
info: 'TopComb.GluingData.coneBaseSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneBaseSimplex

#check TopComb.GluingData.coneBase
/--
info: 'TopComb.GluingData.coneBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneBase

#check TopComb.GluingData.coneApex
/--
info: 'TopComb.GluingData.coneApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneApex

#check TopComb.GluingData.exists_cutPosition
/--
info: 'TopComb.GluingData.exists_cutPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.exists_cutPosition

#check TopComb.GluingData.cutPosition
/--
info: 'TopComb.GluingData.cutPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cutPosition

#check TopComb.GluingData.cutPosition_lt_iff
/--
info: 'TopComb.GluingData.cutPosition_lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.cutPosition_lt_iff

#check TopComb.GluingData.vertex_insertRest
/--
info: 'TopComb.GluingData.vertex_insertRest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertex_insertRest

#check TopComb.GluingData.eq_of_lt_succAbove_iff
/--
info: 'TopComb.GluingData.eq_of_lt_succAbove_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.eq_of_lt_succAbove_iff

#check TopComb.GluingData.coneInsert
/--
info: 'TopComb.GluingData.coneInsert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneInsert

#check TopComb.GluingData.ConeSimplex.rest_vertex_congr
/--
info: 'TopComb.GluingData.ConeSimplex.rest_vertex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.rest_vertex_congr

#check TopComb.GluingData.ConeSimplex.exists_eq_base
/--
info: 'TopComb.GluingData.ConeSimplex.exists_eq_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.exists_eq_base

#check TopComb.GluingData.ConeSimplex.exists_eq_insert
/--
info: 'TopComb.GluingData.ConeSimplex.exists_eq_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.exists_eq_insert

#check TopComb.GluingData.ConeSimplex.toBase
/--
info: 'TopComb.GluingData.ConeSimplex.toBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.toBase

#check TopComb.GluingData.ConeSimplex.toBase_coneBaseSimplex
/--
info: 'TopComb.GluingData.ConeSimplex.toBase_coneBaseSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.toBase_coneBaseSimplex

#check TopComb.GluingData.ConeSimplex.toBase_congr
/--
info: 'TopComb.GluingData.ConeSimplex.toBase_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.toBase_congr

#check TopComb.GluingData.ConeSimplex.baseFace
/--
info: 'TopComb.GluingData.ConeSimplex.baseFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.baseFace

#check TopComb.GluingData.ConeSimplex.baseFace_congr
/--
info: 'TopComb.GluingData.ConeSimplex.baseFace_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.baseFace_congr

#check TopComb.GluingData.ConeSimplex.ext_baseFace
/--
info: 'TopComb.GluingData.ConeSimplex.ext_baseFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.ext_baseFace

#check TopComb.GluingData.ConeSimplex.restrict_succAbove_coneInsert
/--
info: 'TopComb.GluingData.ConeSimplex.restrict_succAbove_coneInsert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.restrict_succAbove_coneInsert

#check TopComb.GluingData.ConeSimplex.eq_coneApex
/--
info: 'TopComb.GluingData.ConeSimplex.eq_coneApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.eq_coneApex

#check TopComb.GluingData.ConeSimplex.exists_restrict_eq_coneInsert
/--
info: 'TopComb.GluingData.ConeSimplex.exists_restrict_eq_coneInsert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.ConeSimplex.exists_restrict_eq_coneInsert

#check TopComb.GluingData.towardsVertex
/--
info: 'TopComb.GluingData.towardsVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.towardsVertex

#check TopComb.GluingData.continuous_towardsVertex
/--
info: 'TopComb.GluingData.continuous_towardsVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.continuous_towardsVertex

#check TopComb.GluingData.towardsVertex_zero
/--
info: 'TopComb.GluingData.towardsVertex_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.towardsVertex_zero

#check TopComb.GluingData.towardsVertex_one
/--
info: 'TopComb.GluingData.towardsVertex_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.towardsVertex_one

#check TopComb.GluingData.map_towardsVertex
/--
info: 'TopComb.GluingData.map_towardsVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.map_towardsVertex

#check TopComb.GluingData.point_faceEmb
/--
info: 'TopComb.GluingData.point_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.point_faceEmb

#check TopComb.GluingData.continuous_point_towardsVertex
/--
info: 'TopComb.GluingData.continuous_point_towardsVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.continuous_point_towardsVertex

#check TopComb.GluingData.IsConeMove
/--
info: 'TopComb.GluingData.IsConeMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsConeMove

#check TopComb.GluingData.IsConeMove.exists
/--
info: 'TopComb.GluingData.IsConeMove.exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsConeMove.exists

#check TopComb.GluingData.IsConeMove.unique
/--
info: 'TopComb.GluingData.IsConeMove.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsConeMove.unique

#check TopComb.GluingData.IsConeMove.of_faceEmb
/--
info: 'TopComb.GluingData.IsConeMove.of_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsConeMove.of_faceEmb

#check TopComb.GluingData.conePath
/--
info: 'TopComb.GluingData.conePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.conePath

#check TopComb.GluingData.isConeMove_conePath
/--
info: 'TopComb.GluingData.isConeMove_conePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isConeMove_conePath

#check TopComb.GluingData.apexPoint
/--
info: 'TopComb.GluingData.apexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.apexPoint

#check TopComb.GluingData.contractibleSpace_cone
/--
info: 'TopComb.GluingData.contractibleSpace_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.contractibleSpace_cone

#check TopComb.GluingData.card_compl_map
/--
info: 'TopComb.GluingData.card_compl_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.card_compl_map

#check TopComb.GluingData.complFace
/--
info: 'TopComb.GluingData.complFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.complFace

#check TopComb.GluingData.range_complFace
/--
info: 'TopComb.GluingData.range_complFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.range_complFace

#check TopComb.GluingData.complFace_ne
/--
info: 'TopComb.GluingData.complFace_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.complFace_ne

#check TopComb.GluingData.eq_complFace
/--
info: 'TopComb.GluingData.eq_complFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.eq_complFace

#check TopComb.GluingData.Shuffled
/--
info: 'TopComb.GluingData.Shuffled' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled

#check TopComb.GluingData.Shuffled.card_eq
/--
info: 'TopComb.GluingData.Shuffled.card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.card_eq

#check TopComb.GluingData.Shuffled.key
/--
info: 'TopComb.GluingData.Shuffled.key' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.key

#check TopComb.GluingData.Shuffled.key_injective
/--
info: 'TopComb.GluingData.Shuffled.key_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.key_injective

#check TopComb.GluingData.Shuffled.lt_iff
/--
info: 'TopComb.GluingData.Shuffled.lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.lt_iff

#check TopComb.GluingData.Shuffled.inl
/--
info: 'TopComb.GluingData.Shuffled.inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.inl

#check TopComb.GluingData.Shuffled.inr
/--
info: 'TopComb.GluingData.Shuffled.inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.inr

#check TopComb.GluingData.Shuffled.inl_lt_inr_iff
/--
info: 'TopComb.GluingData.Shuffled.inl_lt_inr_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.inl_lt_inr_iff

#check TopComb.GluingData.Shuffled.eq_inl_or_eq_inr
/--
info: 'TopComb.GluingData.Shuffled.eq_inl_or_eq_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.eq_inl_or_eq_inr

#check TopComb.GluingData.Shuffled.inl_ne_inr
/--
info: 'TopComb.GluingData.Shuffled.inl_ne_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.inl_ne_inr

#check TopComb.GluingData.Shuffled.mapRight
/--
info: 'TopComb.GluingData.Shuffled.mapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.mapRight

#check TopComb.GluingData.Shuffled.enum
/--
info: 'TopComb.GluingData.Shuffled.enum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.enum

#check TopComb.GluingData.Shuffled.hull
/--
info: 'TopComb.GluingData.Shuffled.hull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.hull

#check TopComb.GluingData.Shuffled.hull_symm_apply
/--
info: 'TopComb.GluingData.Shuffled.hull_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.Shuffled.hull_symm_apply

#check TopComb.GluingData.LinkSimplex
/--
info: 'TopComb.GluingData.LinkSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex

#check TopComb.GluingData.LinkSimplex.restrict
/--
info: 'TopComb.GluingData.LinkSimplex.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.restrict

#check TopComb.GluingData.LinkSimplex.restrict_trans
/--
info: 'TopComb.GluingData.LinkSimplex.restrict_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.restrict_trans

#check TopComb.GluingData.LinkSimplex.restrict_refl
/--
info: 'TopComb.GluingData.LinkSimplex.restrict_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.restrict_refl

#check TopComb.GluingData.LinkSimplex.pos
/--
info: 'TopComb.GluingData.LinkSimplex.pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.pos

#check TopComb.GluingData.LinkSimplex.total
/--
info: 'TopComb.GluingData.LinkSimplex.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.total

#check TopComb.GluingData.LinkSimplex.complFace_pos
/--
info: 'TopComb.GluingData.LinkSimplex.complFace_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.complFace_pos

#check TopComb.GluingData.LinkSimplex.pos_lt_complFace_pos_iff
/--
info: 'TopComb.GluingData.LinkSimplex.pos_lt_complFace_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.pos_lt_complFace_pos_iff

#check TopComb.GluingData.LinkSimplex.restrict_total
/--
info: 'TopComb.GluingData.LinkSimplex.restrict_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.restrict_total

#check TopComb.GluingData.LinkSimplex.faceEmb_pos_total
/--
info: 'TopComb.GluingData.LinkSimplex.faceEmb_pos_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.faceEmb_pos_total

#check TopComb.GluingData.LinkSimplex.ext_total
/--
info: 'TopComb.GluingData.LinkSimplex.ext_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.ext_total

#check TopComb.GluingData.LinkSimplex.exists_total_eq
/--
info: 'TopComb.GluingData.LinkSimplex.exists_total_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.exists_total_eq

#check TopComb.GluingData.LinkSimplex.equivPairs
/--
info: 'TopComb.GluingData.LinkSimplex.equivPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.equivPairs

#check TopComb.GluingData.LinkSimplex.exists_restrict
/--
info: 'TopComb.GluingData.LinkSimplex.exists_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.exists_restrict

#check TopComb.GluingData.LinkSimplex.rest
/--
info: 'TopComb.GluingData.LinkSimplex.rest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.rest

#check TopComb.GluingData.LinkSimplex.rest_eq
/--
info: 'TopComb.GluingData.LinkSimplex.rest_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.rest_eq

#check TopComb.GluingData.LinkSimplex.rest_restrict
/--
info: 'TopComb.GluingData.LinkSimplex.rest_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.rest_restrict

#check TopComb.GluingData.link
/--
info: 'TopComb.GluingData.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.link

#check TopComb.GluingData.linkMap
/--
info: 'TopComb.GluingData.linkMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.linkMap

#check TopComb.GluingData.afterVertices
/--
info: 'TopComb.GluingData.afterVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.afterVertices

#check TopComb.GluingData.vertex_mem_afterVertices_iff
/--
info: 'TopComb.GluingData.vertex_mem_afterVertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertex_mem_afterVertices_iff

#check TopComb.GluingData.isCut_afterVertices
/--
info: 'TopComb.GluingData.isCut_afterVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isCut_afterVertices

#check TopComb.GluingData.star
/--
info: 'TopComb.GluingData.star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.star

#check TopComb.GluingData.starBase
/--
info: 'TopComb.GluingData.starBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.starBase

#check TopComb.GluingData.starApex
/--
info: 'TopComb.GluingData.starApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.starApex

#check TopComb.GluingData.contractibleSpace_star
/--
info: 'TopComb.GluingData.contractibleSpace_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.contractibleSpace_star

#check TopComb.GluingData.deletion
/--
info: 'TopComb.GluingData.deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.deletion

#check TopComb.GluingData.deletionι
/--
info: 'TopComb.GluingData.deletionι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.deletionι

#check TopComb.GluingData.deletionι_app_injective
/--
info: 'TopComb.GluingData.deletionι_app_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.deletionι_app_injective

#check TopComb.GluingData.range_deletionι_app
/--
info: 'TopComb.GluingData.range_deletionι_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.range_deletionι_app

#check TopComb.GluingData.vertex_faceEmb
/--
info: 'TopComb.GluingData.vertex_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.vertex_faceEmb

#check TopComb.GluingData.app_faceEmb
/--
info: 'TopComb.GluingData.app_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.app_faceEmb

#check TopComb.GluingData.isoOfBijective
/--
info: 'TopComb.GluingData.isoOfBijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isoOfBijective

#check TopComb.GluingData.isoOfBijective_hom
/--
info: 'TopComb.GluingData.isoOfBijective_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isoOfBijective_hom

#check TopComb.GluingData.liftHom
/--
info: 'TopComb.GluingData.liftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.liftHom

#check TopComb.GluingData.app_liftHom
/--
info: 'TopComb.GluingData.app_liftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.app_liftHom

#check TopComb.GluingData.exists_of_range_eq
/--
info: 'TopComb.GluingData.exists_of_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.exists_of_range_eq

#check TopComb.GluingData.isoOfRangeEq
/--
info: 'TopComb.GluingData.isoOfRangeEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isoOfRangeEq

#check TopComb.GluingData.app_isoOfRangeEq_hom
/--
info: 'TopComb.GluingData.app_isoOfRangeEq_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.app_isoOfRangeEq_hom

#check TopComb.GluingData.SimplexOn.map
/--
info: 'TopComb.GluingData.SimplexOn.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.map

#check TopComb.GluingData.SimplexOn.map_ofSimplex
/--
info: 'TopComb.GluingData.SimplexOn.map_ofSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.map_ofSimplex

#check TopComb.GluingData.SimplexOn.map_vertex
/--
info: 'TopComb.GluingData.SimplexOn.map_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.SimplexOn.map_vertex

#check TopComb.GluingData.coneHom
/--
info: 'TopComb.GluingData.coneHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneHom

#check TopComb.GluingData.coneBase_coneHom
/--
info: 'TopComb.GluingData.coneBase_coneHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneBase_coneHom

#check TopComb.GluingData.coneHom_coneApex
/--
info: 'TopComb.GluingData.coneHom_coneApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneHom_coneApex

#check TopComb.GluingData.coneIso
/--
info: 'TopComb.GluingData.coneIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneIso

#check TopComb.GluingData.coneBase_app_injective
/--
info: 'TopComb.GluingData.coneBase_app_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneBase_app_injective

#check TopComb.GluingData.coneInsert_injective
/--
info: 'TopComb.GluingData.coneInsert_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneInsert_injective

#check TopComb.GluingData.coneInsert_faces
/--
info: 'TopComb.GluingData.coneInsert_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneInsert_faces

#check TopComb.GluingData.mem_range_coneBase_or_coneInsert
/--
info: 'TopComb.GluingData.mem_range_coneBase_or_coneInsert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.mem_range_coneBase_or_coneInsert

#check TopComb.GluingData.eq_coneApex_or_mem_range_coneBase
/--
info: 'TopComb.GluingData.eq_coneApex_or_mem_range_coneBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.eq_coneApex_or_mem_range_coneBase

#check TopComb.GluingData.coneApex_notMem_range_coneBase
/--
info: 'TopComb.GluingData.coneApex_notMem_range_coneBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.coneApex_notMem_range_coneBase

#check TopComb.GluingData.LinkSimplex.map
/--
info: 'TopComb.GluingData.LinkSimplex.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.map

#check TopComb.GluingData.LinkSimplex.pos_map
/--
info: 'TopComb.GluingData.LinkSimplex.pos_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.pos_map

#check TopComb.GluingData.LinkSimplex.total_map
/--
info: 'TopComb.GluingData.LinkSimplex.total_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.total_map

#check TopComb.GluingData.linkHom
/--
info: 'TopComb.GluingData.linkHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.linkHom

#check TopComb.GluingData.linkIso
/--
info: 'TopComb.GluingData.linkIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.linkIso

#check TopComb.GluingData.linkHom_mem_afterVertices
/--
info: 'TopComb.GluingData.linkHom_mem_afterVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.linkHom_mem_afterVertices

#check TopComb.GluingData.IsStarOf
/--
info: 'TopComb.GluingData.IsStarOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf

#check TopComb.GluingData.constEmb
/--
info: 'TopComb.GluingData.constEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.constEmb

#check TopComb.GluingData.faceEmb_constEmb
/--
info: 'TopComb.GluingData.faceEmb_constEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.faceEmb_constEmb

#check TopComb.GluingData.faceEmb_eq_vertex
/--
info: 'TopComb.GluingData.faceEmb_eq_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.faceEmb_eq_vertex

#check TopComb.GluingData.LinkSimplex.vertex_total_pos
/--
info: 'TopComb.GluingData.LinkSimplex.vertex_total_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.vertex_total_pos

#check TopComb.GluingData.LinkSimplex.exists_of_vertex
/--
info: 'TopComb.GluingData.LinkSimplex.exists_of_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.exists_of_vertex

#check TopComb.GluingData.LinkSimplex.rest_vertex_ne
/--
info: 'TopComb.GluingData.LinkSimplex.rest_vertex_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.LinkSimplex.rest_vertex_ne

#check TopComb.GluingData.eq_of_ne_of_ne
/--
info: 'TopComb.GluingData.eq_of_ne_of_ne' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.eq_of_ne_of_ne

#check TopComb.GluingData.exists_edge
/--
info: 'TopComb.GluingData.exists_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.exists_edge

#check TopComb.GluingData.IsStarOf.linkFace
/--
info: 'TopComb.GluingData.IsStarOf.linkFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.linkFace

#check TopComb.GluingData.IsStarOf.linkMap_linkFace
/--
info: 'TopComb.GluingData.IsStarOf.linkMap_linkFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.linkMap_linkFace

#check TopComb.GluingData.IsStarOf.linkFace_mem_afterVertices_iff
/--
info: 'TopComb.GluingData.IsStarOf.linkFace_mem_afterVertices_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.linkFace_mem_afterVertices_iff

#check TopComb.GluingData.IsStarOf.toStarSimplex
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex

#check TopComb.GluingData.IsStarOf.linkMap_baseFace_toStarSimplex
/--
info: 'TopComb.GluingData.IsStarOf.linkMap_baseFace_toStarSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.linkMap_baseFace_toStarSimplex

#check TopComb.GluingData.IsStarOf.toStarSimplex_faceEmb
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex_faceEmb

#check TopComb.GluingData.IsStarOf.toStar
/--
info: 'TopComb.GluingData.IsStarOf.toStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStar

#check TopComb.GluingData.IsStarOf.toStarSimplex_apex
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex_apex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex_apex

#check TopComb.GluingData.IsStarOf.toStarSimplex_linkMap
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex_linkMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex_linkMap

#check TopComb.GluingData.IsStarOf.toStarSimplex_total
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex_total

#check TopComb.GluingData.IsStarOf.toStarSimplex_apexSimplex
/--
info: 'TopComb.GluingData.IsStarOf.toStarSimplex_apexSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.toStarSimplex_apexSimplex

#check TopComb.GluingData.IsStarOf.bijective_toStarSimplex
/--
info: 'TopComb.GluingData.IsStarOf.bijective_toStarSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.bijective_toStarSimplex

#check TopComb.GluingData.IsStarOf.isoStar
/--
info: 'TopComb.GluingData.IsStarOf.isoStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.isoStar

#check TopComb.GluingData.IsStarOf.isoStar_hom_vertex
/--
info: 'TopComb.GluingData.IsStarOf.isoStar_hom_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.isoStar_hom_vertex

#check TopComb.GluingData.IsStarOf.isoStar_hom_app
/--
info: 'TopComb.GluingData.IsStarOf.isoStar_hom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.isoStar_hom_app

#check TopComb.GluingData.IsStarOf.linkMap_isoStar_hom
/--
info: 'TopComb.GluingData.IsStarOf.linkMap_isoStar_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.IsStarOf.linkMap_isoStar_hom

#check TopComb.AcyclicCat.nerveGluing
/--
info: 'TopComb.AcyclicCat.nerveGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveGluing

#check TopComb.AcyclicCat.simplexFunctorOf
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf

#check TopComb.AcyclicCat.simplexFunctorOf_obj_injective
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_obj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_obj_injective

#check TopComb.AcyclicCat.simplexOfFunctor
/--
info: 'TopComb.AcyclicCat.simplexOfFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexOfFunctor

#check TopComb.AcyclicCat.simplexFunctorOf_simplexOfFunctor
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_simplexOfFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_simplexOfFunctor

#check TopComb.AcyclicCat.simplexFunctorOf_injective
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_injective

#check TopComb.AcyclicCat.simplexFunctorOf_faceEmb
/--
info: 'TopComb.AcyclicCat.simplexFunctorOf_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.simplexFunctorOf_faceEmb

#check TopComb.AcyclicCat.nerveVertex
/--
info: 'TopComb.AcyclicCat.nerveVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveVertex

#check TopComb.AcyclicCat.vertex_eq_nerveVertex
/--
info: 'TopComb.AcyclicCat.vertex_eq_nerveVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.vertex_eq_nerveVertex

#check TopComb.AcyclicCat.nerveVertex_injective
/--
info: 'TopComb.AcyclicCat.nerveVertex_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveVertex_injective

#check TopComb.AcyclicCat.vertex_eq_nerveVertex_iff
/--
info: 'TopComb.AcyclicCat.vertex_eq_nerveVertex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.vertex_eq_nerveVertex_iff

#check TopComb.AcyclicCat.toBd
/--
info: 'TopComb.AcyclicCat.toBd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.toBd

#check TopComb.AcyclicCat.N_mk_injective
/--
info: 'TopComb.AcyclicCat.N_mk_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.N_mk_injective

#check TopComb.AcyclicCat.toBd_injective
/--
info: 'TopComb.AcyclicCat.toBd_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.toBd_injective

#check TopComb.AcyclicCat.exists_toBd_eq
/--
info: 'TopComb.AcyclicCat.exists_toBd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_toBd_eq

#check TopComb.AcyclicCat.arrows_toBd_faceEmb
/--
info: 'TopComb.AcyclicCat.arrows_toBd_faceEmb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows_toBd_faceEmb

#check TopComb.AcyclicCat.mem_vertices_toBd_iff
/--
info: 'TopComb.AcyclicCat.mem_vertices_toBd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mem_vertices_toBd_iff

#check TopComb.AcyclicCat.nerveGluingMap
/--
info: 'TopComb.AcyclicCat.nerveGluingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveGluingMap

#check TopComb.AcyclicCat.toBd_nerveGluingMap
/--
info: 'TopComb.AcyclicCat.toBd_nerveGluingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.toBd_nerveGluingMap

#check TopComb.AcyclicCat.starGluingHom
/--
info: 'TopComb.AcyclicCat.starGluingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starGluingHom

#check TopComb.AcyclicCat.linkInclusionGluingHom
/--
info: 'TopComb.AcyclicCat.linkInclusionGluingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusionGluingHom

#check TopComb.AcyclicCat.starGluingHom_nerveVertex
/--
info: 'TopComb.AcyclicCat.starGluingHom_nerveVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starGluingHom_nerveVertex

#check TopComb.AcyclicCat.pt_mem_vertices_toBd
/--
info: 'TopComb.AcyclicCat.pt_mem_vertices_toBd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.pt_mem_vertices_toBd

#check TopComb.AcyclicCat.existsUnique_starGluingHom
/--
info: 'TopComb.AcyclicCat.existsUnique_starGluingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.existsUnique_starGluingHom

#check TopComb.AcyclicCat.vertex_unique
/--
info: 'TopComb.AcyclicCat.vertex_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.vertex_unique

#check TopComb.AcyclicCat.exists_linkInclusionGluingHom_eq
/--
info: 'TopComb.AcyclicCat.exists_linkInclusionGluingHom_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_linkInclusionGluingHom_eq

#check TopComb.AcyclicCat.arrows_toBd_rest
/--
info: 'TopComb.AcyclicCat.arrows_toBd_rest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.arrows_toBd_rest

#check TopComb.AcyclicCat.isStarOf_pt
/--
info: 'TopComb.AcyclicCat.isStarOf_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isStarOf_pt

#check TopComb.AcyclicCat.linkInclusionGluingHom_injective
/--
info: 'TopComb.AcyclicCat.linkInclusionGluingHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkInclusionGluingHom_injective

#check TopComb.AcyclicCat.range_linkMap_pt
/--
info: 'TopComb.AcyclicCat.range_linkMap_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.range_linkMap_pt

#check TopComb.AcyclicCat.linkPtIso
/--
info: 'TopComb.AcyclicCat.linkPtIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkPtIso

#check TopComb.AcyclicCat.linkPtIsoNerve
/--
info: 'TopComb.AcyclicCat.linkPtIsoNerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkPtIsoNerve

#check TopComb.AcyclicCat.nerveLinkIso
/--
info: 'TopComb.AcyclicCat.nerveLinkIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveLinkIso

#check TopComb.AcyclicCat.nerveLinkIso_hom_comp
/--
info: 'TopComb.AcyclicCat.nerveLinkIso_hom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveLinkIso_hom_comp

#check TopComb.AcyclicCat.starPtIso
/--
info: 'TopComb.AcyclicCat.starPtIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starPtIso

#check TopComb.AcyclicCat.starBase_starPtIso_hom
/--
info: 'TopComb.AcyclicCat.starBase_starPtIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starBase_starPtIso_hom

#check TopComb.AcyclicCat.starPtIso_hom_starApex
/--
info: 'TopComb.AcyclicCat.starPtIso_hom_starApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starPtIso_hom_starApex

#check TopComb.AcyclicCat.nerveStarIso
/--
info: 'TopComb.AcyclicCat.nerveStarIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveStarIso

#check TopComb.AcyclicCat.nerveStarIso_hom_starApex
/--
info: 'TopComb.AcyclicCat.nerveStarIso_hom_starApex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveStarIso_hom_starApex

#check TopComb.AcyclicCat.starBase_nerveStarIso_hom
/--
info: 'TopComb.AcyclicCat.starBase_nerveStarIso_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starBase_nerveStarIso_hom

#check TopComb.AcyclicCat.linkSSetIso
/--
info: 'TopComb.AcyclicCat.linkSSetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkSSetIso

#check TopComb.AcyclicCat.starSSetIso
/--
info: 'TopComb.AcyclicCat.starSSetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starSSetIso

#check TopComb.AcyclicCat.linkJoinIso
/--
info: 'TopComb.AcyclicCat.linkJoinIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.linkJoinIso

#check TopComb.AcyclicCat.starJoinIso
/--
info: 'TopComb.AcyclicCat.starJoinIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.starJoinIso
