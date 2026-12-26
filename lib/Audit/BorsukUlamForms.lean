import TopComb.BorsukUlamForms.Overview

/-! # Axiom audit of the library: combinatorial forms of the theorems of Brouwer and Borsuk

Prints the statements on balls with a common boundary, Sperner's lemma in a matroid, the game of
Hex, the functor of J. W. Walker, and families of sets with bounded multiplicities, and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. -/

#check @TopComb.BorsukUlamForms.GluedBalls.mk_eq_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.mk_eq_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.mk_eq_mk

#check @TopComb.BorsukUlamForms.GluedBalls.exists_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.exists_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.exists_mk

#check @TopComb.BorsukUlamForms.GluedBalls.continuous_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.continuous_mk

#check @TopComb.BorsukUlamForms.GluedBalls.isQuotientMap_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.isQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.isQuotientMap_mk

#check @TopComb.BorsukUlamForms.GluedBalls.coe_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.coe_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.coe_scale

#check @TopComb.BorsukUlamForms.GluedBalls.norm_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.norm_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.norm_scale

#check @TopComb.BorsukUlamForms.GluedBalls.exists_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.exists_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.exists_scale

#check @TopComb.BorsukUlamForms.GluedBalls.mk_scale_eq_mk_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.mk_scale_eq_mk_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.mk_scale_eq_mk_scale

#check @TopComb.BorsukUlamForms.GluedBalls.ofJoin_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.ofJoin_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.ofJoin_mk

#check @TopComb.BorsukUlamForms.GluedBalls.continuous_ofJoin
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.continuous_ofJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.continuous_ofJoin

#check @TopComb.BorsukUlamForms.GluedBalls.bijective_ofJoin
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.bijective_ofJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.bijective_ofJoin

#check @TopComb.BorsukUlamForms.GluedBalls.joinHomeomorph_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.joinHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.joinHomeomorph_mk

#check @TopComb.BorsukUlamForms.GluedBalls.isConnBelow
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.isConnBelow

#check @TopComb.BorsukUlamForms.GluedBalls.coneMap_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.coneMap_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.coneMap_scale

#check @TopComb.BorsukUlamForms.GluedBalls.norm_coneMap
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.norm_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.norm_coneMap

#check @TopComb.BorsukUlamForms.GluedBalls.coneMap_iterate
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.coneMap_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.coneMap_iterate

#check @TopComb.BorsukUlamForms.GluedBalls.coneMap_id
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.coneMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.coneMap_id

#check @TopComb.BorsukUlamForms.GluedBalls.continuous_coneMap
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.continuous_coneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.continuous_coneMap

#check @TopComb.BorsukUlamForms.GluedBalls.shift_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.shift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.shift_mk

#check @TopComb.BorsukUlamForms.GluedBalls.shift_mk_scale
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.shift_mk_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.shift_mk_scale

#check @TopComb.BorsukUlamForms.GluedBalls.shift_iterate_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.shift_iterate_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.shift_iterate_mk

#check @TopComb.BorsukUlamForms.GluedBalls.continuous_shift
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.continuous_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.continuous_shift

#check @TopComb.BorsukUlamForms.GluedBalls.shift_iterate_eq_id
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.shift_iterate_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.shift_iterate_eq_id

#check @TopComb.BorsukUlamForms.GluedBalls.shift_ne_self
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.shift_ne_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.shift_ne_self

#check @TopComb.BorsukUlamForms.GluedBalls.exists_forall_iterate_shift_eq
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.exists_forall_iterate_shift_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.exists_forall_iterate_shift_eq

#check @TopComb.BorsukUlamForms.exists_sphere_map_of_prime
/--
info: 'TopComb.BorsukUlamForms.exists_sphere_map_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_sphere_map_of_prime

#check @TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_zero
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_zero

#check @TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_one
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_one

#check @TopComb.BorsukUlamForms.GluedBalls.eq_zero_or_eq_one
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.eq_zero_or_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.eq_zero_or_eq_one

#check @TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_add_one
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_add_one

#check @TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_sq
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_sq

#check @TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_injective
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemisphereSign_injective

#check @TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_castSucc
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_castSucc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_castSucc

#check @TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_last
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_last

#check @TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_eq_iff
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.hemispherePoint_eq_iff

#check @TopComb.BorsukUlamForms.GluedBalls.exists_hemispherePoint
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.exists_hemispherePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.exists_hemispherePoint

#check @TopComb.BorsukUlamForms.GluedBalls.continuous_hemispherePoint
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.continuous_hemispherePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.continuous_hemispherePoint

#check @TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_mk
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_mk

#check @TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_shift
/--
info: 'TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.GluedBalls.sphereHomeomorph_shift

#check @TopComb.BorsukUlamForms.firstElements_zero
/--
info: 'TopComb.BorsukUlamForms.firstElements_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.firstElements_zero

#check @TopComb.BorsukUlamForms.firstElements_mono
/--
info: 'TopComb.BorsukUlamForms.firstElements_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.firstElements_mono

#check @TopComb.BorsukUlamForms.firstElements_succ
/--
info: 'TopComb.BorsukUlamForms.firstElements_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.firstElements_succ

#check @TopComb.BorsukUlamForms.firstElements_last
/--
info: 'TopComb.BorsukUlamForms.firstElements_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.firstElements_last

#check @TopComb.BorsukUlamForms.exists_flag_coloring
/--
info: 'TopComb.BorsukUlamForms.exists_flag_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_flag_coloring

#check @TopComb.BorsukUlamForms.exists_ne_isBase_of_even
/--
info: 'TopComb.BorsukUlamForms.exists_ne_isBase_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_ne_isBase_of_even

#check @TopComb.BorsukUlamForms.even_ncard_rainbow_of_isWeakPseudomanifold
/--
info: 'TopComb.BorsukUlamForms.even_ncard_rainbow_of_isWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.even_ncard_rainbow_of_isWeakPseudomanifold

#check @TopComb.BorsukUlamForms.exists_ne_isBase_of_isWeakPseudomanifold
/--
info: 'TopComb.BorsukUlamForms.exists_ne_isBase_of_isWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_ne_isBase_of_isWeakPseudomanifold

#check @TopComb.BorsukUlamForms.isWeakPseudomanifold_of_chartedSpace
/--
info: 'TopComb.BorsukUlamForms.isWeakPseudomanifold_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.isWeakPseudomanifold_of_chartedSpace

#check @TopComb.BorsukUlamForms.exists_ne_isBase_of_chartedSpace
/--
info: 'TopComb.BorsukUlamForms.exists_ne_isBase_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_ne_isBase_of_chartedSpace

#check @TopComb.BorsukUlamForms.exists_ne_isBase_of_homeomorph_sphere
/--
info: 'TopComb.BorsukUlamForms.exists_ne_isBase_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_ne_isBase_of_homeomorph_sphere

#check @TopComb.BorsukUlamForms.exists_dist_lt_of_hex
/--
info: 'TopComb.BorsukUlamForms.exists_dist_lt_of_hex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_dist_lt_of_hex

#check @TopComb.BorsukUlamForms.exists_fixedPoint_of_hex
/--
info: 'TopComb.BorsukUlamForms.exists_fixedPoint_of_hex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_fixedPoint_of_hex

#check @TopComb.BorsukUlamForms.continuous_hexWeight
/--
info: 'TopComb.BorsukUlamForms.continuous_hexWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.continuous_hexWeight

#check @TopComb.BorsukUlamForms.hexWeight_nonneg
/--
info: 'TopComb.BorsukUlamForms.hexWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.hexWeight_nonneg

#check @TopComb.BorsukUlamForms.hexWeight_ne_zero_iff
/--
info: 'TopComb.BorsukUlamForms.hexWeight_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.hexWeight_ne_zero_iff

#check @TopComb.BorsukUlamForms.hexAdj_of_hexWeight_ne_zero
/--
info: 'TopComb.BorsukUlamForms.hexAdj_of_hexWeight_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.hexAdj_of_hexWeight_ne_zero

#check @TopComb.BorsukUlamForms.exists_hexWeight_ne_zero
/--
info: 'TopComb.BorsukUlamForms.exists_hexWeight_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_hexWeight_ne_zero

#check @TopComb.BorsukUlamForms.exists_hexWins_of_fixedPoint
/--
info: 'TopComb.BorsukUlamForms.exists_hexWins_of_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_hexWins_of_fixedPoint

#check @TopComb.BorsukUlamForms.nonempty_cube_homeomorph_closedBall
/--
info: 'TopComb.BorsukUlamForms.nonempty_cube_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.nonempty_cube_homeomorph_closedBall

#check @TopComb.BorsukUlamForms.hex_iff_brouwer
/--
info: 'TopComb.BorsukUlamForms.hex_iff_brouwer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.hex_iff_brouwer

#check @TopComb.BorsukUlamForms.boxEquivariantMap_val
/--
info: 'TopComb.BorsukUlamForms.boxEquivariantMap_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.boxEquivariantMap_val

#check @TopComb.BorsukUlamForms.boxEquivariantMap_id
/--
info: 'TopComb.BorsukUlamForms.boxEquivariantMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.boxEquivariantMap_id

#check @TopComb.BorsukUlamForms.boxEquivariantMap_comp
/--
info: 'TopComb.BorsukUlamForms.boxEquivariantMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.boxEquivariantMap_comp

#check @TopComb.BorsukUlamForms.equivariantHomotopic_id_straighten
/--
info: 'TopComb.BorsukUlamForms.equivariantHomotopic_id_straighten' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.equivariantHomotopic_id_straighten

#check @TopComb.BorsukUlamForms.equivariantHomotopic_straighten
/--
info: 'TopComb.BorsukUlamForms.equivariantHomotopic_straighten' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.equivariantHomotopic_straighten

#check @TopComb.BorsukUlamForms.equivariantHomotopic_embedding_retraction
/--
info: 'TopComb.BorsukUlamForms.equivariantHomotopic_embedding_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.equivariantHomotopic_embedding_retraction

#check @TopComb.BorsukUlamForms.retraction_comp_embedding
/--
info: 'TopComb.BorsukUlamForms.retraction_comp_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.retraction_comp_embedding

#check @TopComb.BorsukUlamForms.inducedMap_id
/--
info: 'TopComb.BorsukUlamForms.inducedMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.inducedMap_id

#check @TopComb.BorsukUlamForms.equivariantHomotopic_inducedMap_comp
/--
info: 'TopComb.BorsukUlamForms.equivariantHomotopic_inducedMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.equivariantHomotopic_inducedMap_comp

#check @TopComb.BorsukUlamForms.exists_chain_of_nonneg
/--
info: 'TopComb.BorsukUlamForms.exists_chain_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_chain_of_nonneg

#check @TopComb.BorsukUlamForms.mem_closedSet
/--
info: 'TopComb.BorsukUlamForms.mem_closedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.mem_closedSet

#check @TopComb.BorsukUlamForms.closedSet_subset_iff
/--
info: 'TopComb.BorsukUlamForms.closedSet_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedSet_subset_iff

#check @TopComb.BorsukUlamForms.closedSet_injective
/--
info: 'TopComb.BorsukUlamForms.closedSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedSet_injective

#check @TopComb.BorsukUlamForms.closedSet_cnClosed
/--
info: 'TopComb.BorsukUlamForms.closedSet_cnClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedSet_cnClosed

#check @TopComb.BorsukUlamForms.closedSet_nonempty
/--
info: 'TopComb.BorsukUlamForms.closedSet_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedSet_nonempty

#check @TopComb.BorsukUlamForms.closedSet_ne_univ
/--
info: 'TopComb.BorsukUlamForms.closedSet_ne_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedSet_ne_univ

#check @TopComb.BorsukUlamForms.exists_closedSet_eq
/--
info: 'TopComb.BorsukUlamForms.exists_closedSet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_closedSet_eq

#check @TopComb.BorsukUlamForms.closedOrderIso_apply
/--
info: 'TopComb.BorsukUlamForms.closedOrderIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.closedOrderIso_apply

#check @TopComb.BorsukUlamForms.continuous_level
/--
info: 'TopComb.BorsukUlamForms.continuous_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.continuous_level

#check @TopComb.BorsukUlamForms.level_neg_one_smul
/--
info: 'TopComb.BorsukUlamForms.level_neg_one_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.level_neg_one_smul

#check @TopComb.BorsukUlamForms.level_le_one
/--
info: 'TopComb.BorsukUlamForms.level_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.level_le_one

#check @TopComb.BorsukUlamForms.level_nonneg
/--
info: 'TopComb.BorsukUlamForms.level_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.level_nonneg

#check @TopComb.BorsukUlamForms.exists_level_eq_one
/--
info: 'TopComb.BorsukUlamForms.exists_level_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_level_eq_one

#check @TopComb.BorsukUlamForms.exists_level_eq_zero
/--
info: 'TopComb.BorsukUlamForms.exists_level_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_level_eq_zero

#check @TopComb.BorsukUlamForms.ext_of_level
/--
info: 'TopComb.BorsukUlamForms.ext_of_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.ext_of_level

#check @TopComb.BorsukUlamForms.exists_level_eq
/--
info: 'TopComb.BorsukUlamForms.exists_level_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_level_eq

#check @TopComb.BorsukUlamForms.levelVector_apply
/--
info: 'TopComb.BorsukUlamForms.levelVector_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.levelVector_apply

#check @TopComb.BorsukUlamForms.levelVector_ne_zero
/--
info: 'TopComb.BorsukUlamForms.levelVector_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.levelVector_ne_zero

#check @TopComb.BorsukUlamForms.levelVector_neg_one_smul
/--
info: 'TopComb.BorsukUlamForms.levelVector_neg_one_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.levelVector_neg_one_smul

#check @TopComb.BorsukUlamForms.continuous_levelVector
/--
info: 'TopComb.BorsukUlamForms.continuous_levelVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.continuous_levelVector

#check @TopComb.BorsukUlamForms.eq_of_levelVector_eq_smul
/--
info: 'TopComb.BorsukUlamForms.eq_of_levelVector_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.eq_of_levelVector_eq_smul

#check @TopComb.BorsukUlamForms.exists_smul_levelVector_eq
/--
info: 'TopComb.BorsukUlamForms.exists_smul_levelVector_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_smul_levelVector_eq

#check @TopComb.BorsukUlamForms.continuous_levelDirection
/--
info: 'TopComb.BorsukUlamForms.continuous_levelDirection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.continuous_levelDirection

#check @TopComb.BorsukUlamForms.bijective_levelDirection
/--
info: 'TopComb.BorsukUlamForms.bijective_levelDirection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.bijective_levelDirection

#check @TopComb.BorsukUlamForms.sphereHomeomorph_apply
/--
info: 'TopComb.BorsukUlamForms.sphereHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.sphereHomeomorph_apply

#check @TopComb.BorsukUlamForms.sphereHomeomorph_neg_one_smul
/--
info: 'TopComb.BorsukUlamForms.sphereHomeomorph_neg_one_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.sphereHomeomorph_neg_one_smul

#check @TopComb.BorsukUlamForms.exists_equivariantMap_sphere_of_colorable
/--
info: 'TopComb.BorsukUlamForms.exists_equivariantMap_sphere_of_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlamForms.exists_equivariantMap_sphere_of_colorable

#check @TopComb.PartitionKneser.multiplicityBound_one
/--
info: 'TopComb.PartitionKneser.multiplicityBound_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.multiplicityBound_one

#check @TopComb.PartitionKneser.multiplicityBound_mul
/--
info: 'TopComb.PartitionKneser.multiplicityBound_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.multiplicityBound_mul

#check @TopComb.PartitionKneser.multiplicityBound_prime
/--
info: 'TopComb.PartitionKneser.multiplicityBound_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.multiplicityBound_prime

#check @TopComb.PartitionKneser.multiplicityBound_two
/--
info: 'TopComb.PartitionKneser.multiplicityBound_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.multiplicityBound_two

#check @TopComb.PartitionKneser.multiplicityBound_two_pow
/--
info: 'TopComb.PartitionKneser.multiplicityBound_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.multiplicityBound_two_pow

#check @TopComb.PartitionKneser.one_le_multiplicityBound_and_le
/--
info: 'TopComb.PartitionKneser.one_le_multiplicityBound_and_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.one_le_multiplicityBound_and_le

#check @TopComb.PartitionKneser.PartitionBound.mono
/--
info: 'TopComb.PartitionKneser.PartitionBound.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.PartitionBound.mono

#check @TopComb.PartitionKneser.classRank_lt_classRank
/--
info: 'TopComb.PartitionKneser.classRank_lt_classRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.classRank_lt_classRank

#check @TopComb.PartitionKneser.classRank_injOn
/--
info: 'TopComb.PartitionKneser.classRank_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.classRank_injOn

#check @TopComb.PartitionKneser.classRank_lt_card
/--
info: 'TopComb.PartitionKneser.classRank_lt_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.classRank_lt_card

#check @TopComb.PartitionKneser.col_eq_of_refineCol_eq
/--
info: 'TopComb.PartitionKneser.col_eq_of_refineCol_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.col_eq_of_refineCol_eq

#check @TopComb.PartitionKneser.card_refineCol_le
/--
info: 'TopComb.PartitionKneser.card_refineCol_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.card_refineCol_le

#check @TopComb.PartitionKneser.card_filter_le_of_isTransversal_refineCol
/--
info: 'TopComb.PartitionKneser.card_filter_le_of_isTransversal_refineCol' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.card_filter_le_of_isTransversal_refineCol

#check @TopComb.PartitionKneser.IsTransversal.map
/--
info: 'TopComb.PartitionKneser.IsTransversal.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.IsTransversal.map

#check @TopComb.PartitionKneser.exists_mono_tuple_of_partitionBound
/--
info: 'TopComb.PartitionKneser.exists_mono_tuple_of_partitionBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.exists_mono_tuple_of_partitionBound

#check @TopComb.PartitionKneser.partitionBound_mul_arith
/--
info: 'TopComb.PartitionKneser.partitionBound_mul_arith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_mul_arith

#check @TopComb.PartitionKneser.partitionBound_mul
/--
info: 'TopComb.PartitionKneser.partitionBound_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_mul

#check @TopComb.PartitionKneser.partitionBound_one_one
/--
info: 'TopComb.PartitionKneser.partitionBound_one_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_one_one

#check @TopComb.PartitionKneser.partitionBound_two_two
/--
info: 'TopComb.PartitionKneser.partitionBound_two_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_two_two

#check @TopComb.PartitionKneser.partitionBound_prime
/--
info: 'TopComb.PartitionKneser.partitionBound_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_prime

#check @TopComb.PartitionKneser.partitionBound_multiplicityBound
/--
info: 'TopComb.PartitionKneser.partitionBound_multiplicityBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.partitionBound_multiplicityBound

#check @TopComb.PartitionKneser.sub_one_le_multiplicityBound
/--
info: 'TopComb.PartitionKneser.sub_one_le_multiplicityBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.sub_one_le_multiplicityBound

#check @TopComb.PartitionKneser.exists_monochromatic_card_le
/--
info: 'TopComb.PartitionKneser.exists_monochromatic_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.exists_monochromatic_card_le

#check @TopComb.PartitionKneser.exists_monochromatic_jwise
/--
info: 'TopComb.PartitionKneser.exists_monochromatic_jwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PartitionKneser.exists_monochromatic_jwise
