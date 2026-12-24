module

import TopComb.GysinModules.Sequence
import TopComb.GysinModules.Coordinates
import TopComb.GysinModules.Freeness
import TopComb.GysinModules.Duality

/-! # Axiom audit of the library: Gysin sequences of degree `d`

Prints the statements of the modules `TopComb.GysinModules.*` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/GysinModules.lean`. -/

#check TopComb.GysinModules.IsGysinSequence
/-- info: 'TopComb.GysinModules.IsGysinSequence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence

#check TopComb.GysinModules.residueSum
/-- info: 'TopComb.GysinModules.residueSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.residueSum

#check TopComb.GysinModules.residueSum_of_lt
/-- info: 'TopComb.GysinModules.residueSum_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.residueSum_of_lt

#check TopComb.GysinModules.residueSum_add
/-- info: 'TopComb.GysinModules.residueSum_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.residueSum_add

#check TopComb.GysinModules.residueSum_congr
/-- info: 'TopComb.GysinModules.residueSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.residueSum_congr

#check TopComb.GysinModules.sum_residueSum
/-- info: 'TopComb.GysinModules.sum_residueSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.sum_residueSum

#check TopComb.GysinModules.IsGysinSequence.surjective_iff_injective
/-- info: 'TopComb.GysinModules.IsGysinSequence.surjective_iff_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.surjective_iff_injective

#check TopComb.GysinModules.IsGysinSequence.forall_surjective_iff
/-- info: 'TopComb.GysinModules.IsGysinSequence.forall_surjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.forall_surjective_iff

#check TopComb.GysinModules.IsGysinSequence.bijective_t
/-- info: 'TopComb.GysinModules.IsGysinSequence.bijective_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.bijective_t

#check TopComb.GysinModules.IsGysinSequence.rankENat_eq
/-- info: 'TopComb.GysinModules.IsGysinSequence.rankENat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.rankENat_eq

#check TopComb.GysinModules.IsGysinSequence.rankENat_eq_of_lt
/-- info: 'TopComb.GysinModules.IsGysinSequence.rankENat_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.rankENat_eq_of_lt

#check TopComb.GysinModules.IsGysinSequence.rankENat_le
/-- info: 'TopComb.GysinModules.IsGysinSequence.rankENat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.rankENat_le

#check TopComb.GysinModules.IsGysinSequence.rankENat_eq_residueSum
/-- info: 'TopComb.GysinModules.IsGysinSequence.rankENat_eq_residueSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.rankENat_eq_residueSum

#check TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le
/-- info: 'TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le

#check TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le_of_modEq
/-- info: 'TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le_of_modEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.surjective_of_residueSum_le_of_modEq

#check TopComb.GysinModules.IsGysinSequence.rankENat_eq_iff
/-- info: 'TopComb.GysinModules.IsGysinSequence.rankENat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.rankENat_eq_iff

#check TopComb.GysinModules.IsGysinSequence.sum_rankENat_le
/-- info: 'TopComb.GysinModules.IsGysinSequence.sum_rankENat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.sum_rankENat_le

#check TopComb.GysinModules.IsGysinSequence.sum_rankENat_eq_iff
/-- info: 'TopComb.GysinModules.IsGysinSequence.sum_rankENat_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.sum_rankENat_eq_iff

#check TopComb.GysinModules.tIter
/-- info: 'TopComb.GysinModules.tIter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tIter

#check TopComb.GysinModules.tPow
/-- info: 'TopComb.GysinModules.tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow

#check TopComb.GysinModules.tPow_eq
/-- info: 'TopComb.GysinModules.tPow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_eq

#check TopComb.GysinModules.tPow_eq_zero
/-- info: 'TopComb.GysinModules.tPow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_eq_zero

#check TopComb.GysinModules.tPow_self
/-- info: 'TopComb.GysinModules.tPow_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_self

#check TopComb.GysinModules.t_tPow
/-- info: 'TopComb.GysinModules.t_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.t_tPow

#check TopComb.GysinModules.tPow_one
/-- info: 'TopComb.GysinModules.tPow_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_one

#check TopComb.GysinModules.tPow_tPow
/-- info: 'TopComb.GysinModules.tPow_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_tPow

#check TopComb.GysinModules.tPow_t
/-- info: 'TopComb.GysinModules.tPow_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.tPow_t

#check TopComb.GysinModules.map_tPow
/-- info: 'TopComb.GysinModules.map_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.map_tPow

#check TopComb.GysinModules.IsGysinSequence.exists_section
/-- info: 'TopComb.GysinModules.IsGysinSequence.exists_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.exists_section

#check TopComb.GysinModules.IsGysinSequence.injective_tPow
/-- info: 'TopComb.GysinModules.IsGysinSequence.injective_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.injective_tPow

#check TopComb.GysinModules.IsGysinSequence.π_tPow
/-- info: 'TopComb.GysinModules.IsGysinSequence.π_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.π_tPow

#check TopComb.GysinModules.IsGysinSequence.Degrees
/-- info: 'TopComb.GysinModules.IsGysinSequence.Degrees' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.Degrees

#check TopComb.GysinModules.IsGysinSequence.exists_degree_add
/-- info: 'TopComb.GysinModules.IsGysinSequence.exists_degree_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.exists_degree_add

#check TopComb.GysinModules.IsGysinSequence.Degrees.le
/-- info: 'TopComb.GysinModules.IsGysinSequence.Degrees.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.Degrees.le

#check TopComb.GysinModules.IsGysinSequence.expand
/-- info: 'TopComb.GysinModules.IsGysinSequence.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.expand

#check TopComb.GysinModules.IsGysinSequence.expand_apply
/-- info: 'TopComb.GysinModules.IsGysinSequence.expand_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.expand_apply

#check TopComb.GysinModules.IsGysinSequence.bijective_expand
/-- info: 'TopComb.GysinModules.IsGysinSequence.bijective_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.bijective_expand

#check TopComb.GysinModules.IsGysinSequence.coordEquiv
/-- info: 'TopComb.GysinModules.IsGysinSequence.coordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coordEquiv

#check TopComb.GysinModules.IsGysinSequence.coord
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord

#check TopComb.GysinModules.IsGysinSequence.coord_expand
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_expand

#check TopComb.GysinModules.IsGysinSequence.coord_eq_zero
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_eq_zero

#check TopComb.GysinModules.IsGysinSequence.sum_coord
/-- info: 'TopComb.GysinModules.IsGysinSequence.sum_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.sum_coord

#check TopComb.GysinModules.IsGysinSequence.coord_unique
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_unique

#check TopComb.GysinModules.IsGysinSequence.eq_of_coord
/-- info: 'TopComb.GysinModules.IsGysinSequence.eq_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.eq_of_coord

#check TopComb.GysinModules.IsGysinSequence.coord_tPow_s
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_tPow_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_tPow_s

#check TopComb.GysinModules.IsGysinSequence.coord_self
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_self

#check TopComb.GysinModules.IsGysinSequence.coord_tPow
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_tPow

#check TopComb.GysinModules.IsGysinSequence.coord_tPow_of_lt
/-- info: 'TopComb.GysinModules.IsGysinSequence.coord_tPow_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.coord_tPow_of_lt

#check TopComb.GysinModules.totalMap
/-- info: 'TopComb.GysinModules.totalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.totalMap

#check TopComb.GysinModules.totalMap_lof
/-- info: 'TopComb.GysinModules.totalMap_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.totalMap_lof

#check TopComb.GysinModules.PolynomialAction
/-- info: 'TopComb.GysinModules.PolynomialAction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.PolynomialAction

#check TopComb.GysinModules.actionEnd
/-- info: 'TopComb.GysinModules.actionEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.actionEnd

#check TopComb.GysinModules.X_smul_eq
/-- info: 'TopComb.GysinModules.X_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.X_smul_eq

#check TopComb.GysinModules.ofDegree
/-- info: 'TopComb.GysinModules.ofDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.ofDegree

#check TopComb.GysinModules.X_smul_ofDegree
/-- info: 'TopComb.GysinModules.X_smul_ofDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.X_smul_ofDegree

#check TopComb.GysinModules.X_pow_smul_ofDegree
/-- info: 'TopComb.GysinModules.X_pow_smul_ofDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.X_pow_smul_ofDegree

#check TopComb.GysinModules.IsGysinSequence.polynomialMap
/-- info: 'TopComb.GysinModules.IsGysinSequence.polynomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.polynomialMap

#check TopComb.GysinModules.IsGysinSequence.polynomialMap_tmul
/-- info: 'TopComb.GysinModules.IsGysinSequence.polynomialMap_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.polynomialMap_tmul

#check TopComb.GysinModules.IsGysinSequence.bijective_polynomialMap
/-- info: 'TopComb.GysinModules.IsGysinSequence.bijective_polynomialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.bijective_polynomialMap

#check TopComb.GysinModules.IsGysinSequence.polynomialEquiv
/-- info: 'TopComb.GysinModules.IsGysinSequence.polynomialEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.polynomialEquiv

#check TopComb.GysinModules.IsGysinSequence.polynomialEquiv_tmul
/-- info: 'TopComb.GysinModules.IsGysinSequence.polynomialEquiv_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.polynomialEquiv_tmul

#check TopComb.GysinModules.IsGysinSequence.free_polynomialAction
/-- info: 'TopComb.GysinModules.IsGysinSequence.free_polynomialAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.IsGysinSequence.free_polynomialAction

#check TopComb.GysinModules.GysinPairing
/-- info: 'TopComb.GysinModules.GysinPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing

#check TopComb.GysinModules.GysinPairing.mul_tPow
/-- info: 'TopComb.GysinModules.GysinPairing.mul_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.mul_tPow

#check TopComb.GysinModules.GysinPairing.tPow_mul
/-- info: 'TopComb.GysinModules.GysinPairing.tPow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.tPow_mul

#check TopComb.GysinModules.GysinPairing.IsDuality
/-- info: 'TopComb.GysinModules.GysinPairing.IsDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.IsDuality

#check TopComb.GysinModules.GysinPairing.exists_mul_ne_zero
/-- info: 'TopComb.GysinModules.GysinPairing.exists_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_mul_ne_zero

#check TopComb.GysinModules.GysinPairing.surjective_of_isDuality
/-- info: 'TopComb.GysinModules.GysinPairing.surjective_of_isDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.surjective_of_isDuality

#check TopComb.GysinModules.GysinPairing.exists_last_coord
/-- info: 'TopComb.GysinModules.GysinPairing.exists_last_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_last_coord

#check TopComb.GysinModules.GysinPairing.exists_coord_mul_ne_zero
/-- info: 'TopComb.GysinModules.GysinPairing.exists_coord_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_coord_mul_ne_zero

#check TopComb.GysinModules.GysinPairing.exists_mul_right_ne_zero
/-- info: 'TopComb.GysinModules.GysinPairing.exists_mul_right_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_mul_right_ne_zero

#check TopComb.GysinModules.GysinPairing.finiteDimensional_of_section
/-- info: 'TopComb.GysinModules.GysinPairing.finiteDimensional_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.finiteDimensional_of_section

#check TopComb.GysinModules.GysinPairing.Section
/-- info: 'TopComb.GysinModules.GysinPairing.Section' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.Section

#check TopComb.GysinModules.GysinPairing.Hom
/-- info: 'TopComb.GysinModules.GysinPairing.Hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.Hom

#check TopComb.GysinModules.GysinPairing.finiteDimensional_of_surjective
/-- info: 'TopComb.GysinModules.GysinPairing.finiteDimensional_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.finiteDimensional_of_surjective

#check TopComb.GysinModules.GysinPairing.Hom.map_tPow
/-- info: 'TopComb.GysinModules.GysinPairing.Hom.map_tPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.Hom.map_tPow

#check TopComb.GysinModules.GysinPairing.IsSocleClass
/-- info: 'TopComb.GysinModules.GysinPairing.IsSocleClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.IsSocleClass

#check TopComb.GysinModules.GysinPairing.exists_eigenvalue
/-- info: 'TopComb.GysinModules.GysinPairing.exists_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_eigenvalue

#check TopComb.GysinModules.GysinPairing.injective_tPow_ι
/-- info: 'TopComb.GysinModules.GysinPairing.injective_tPow_ι' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.injective_tPow_ι

#check TopComb.GysinModules.GysinPairing.eq_zero_of_coord_eq_zero
/-- info: 'TopComb.GysinModules.GysinPairing.eq_zero_of_coord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.eq_zero_of_coord_eq_zero

#check TopComb.GysinModules.GysinPairing.coord_ne_zero_of_socleClass
/-- info: 'TopComb.GysinModules.GysinPairing.coord_ne_zero_of_socleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.coord_ne_zero_of_socleClass

#check TopComb.GysinModules.GysinPairing.exists_eq_add_mul
/-- info: 'TopComb.GysinModules.GysinPairing.exists_eq_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_eq_add_mul

#check TopComb.GysinModules.GysinPairing.exists_smul_of_socleClass
/-- info: 'TopComb.GysinModules.GysinPairing.exists_smul_of_socleClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_smul_of_socleClass

#check TopComb.GysinModules.GysinPairing.socleClass_eq_zero_of_ne
/-- info: 'TopComb.GysinModules.GysinPairing.socleClass_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.socleClass_eq_zero_of_ne

#check TopComb.GysinModules.GysinPairing.socleClass_eq_smul
/-- info: 'TopComb.GysinModules.GysinPairing.socleClass_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.socleClass_eq_smul

#check TopComb.GysinModules.GysinPairing.exists_mulF_ne_zero
/-- info: 'TopComb.GysinModules.GysinPairing.exists_mulF_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.exists_mulF_ne_zero

#check TopComb.GysinModules.GysinPairing.surjective_top
/-- info: 'TopComb.GysinModules.GysinPairing.surjective_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GysinModules.GysinPairing.surjective_top
