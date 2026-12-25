module

import TopComb.Index.OrbitDegreeCompactCorollaries.CommutativeWeyl
import TopComb.Index.OrbitDegreeCompactCorollaries.FiniteIndexCongruence
import TopComb.Index.OrbitDegreeCompactCorollaries.GenericVectors
import TopComb.Index.OrbitDegreeCompactCorollaries.IsotropyCongruence
import TopComb.Index.OrbitDegreeCompactCorollaries.NormalModelPair
import TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeDegree
import TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeTorus

/-! Relations between the coefficients of normal maps for compact Lie groups: each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

-- TopComb.Index.OrbitDegreeCompactCorollaries.CommutativeWeyl

#check TopComb.OrbitDegreeCompact.exists_restrict_model
/--
info: 'TopComb.OrbitDegreeCompact.exists_restrict_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_restrict_model

#check TopComb.OrbitDegreeCompact.mem_normalizer_of_commGroup
/--
info: 'TopComb.OrbitDegreeCompact.mem_normalizer_of_commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_normalizer_of_commGroup

#check TopComb.OrbitDegreeCompact.weylHom
/--
info: 'TopComb.OrbitDegreeCompact.weylHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylHom

#check TopComb.OrbitDegreeCompact.weylHom_surjective
/--
info: 'TopComb.OrbitDegreeCompact.weylHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylHom_surjective

#check TopComb.OrbitDegreeCompact.weylPreimage_eq_comap
/--
info: 'TopComb.OrbitDegreeCompact.weylPreimage_eq_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylPreimage_eq_comap

#check TopComb.OrbitDegreeCompact.weylHom_eq_one_iff
/--
info: 'TopComb.OrbitDegreeCompact.weylHom_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylHom_eq_one_iff

#check TopComb.OrbitDegreeCompact.comap_map_weylHom
/--
info: 'TopComb.OrbitDegreeCompact.comap_map_weylHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.comap_map_weylHom

#check TopComb.OrbitDegreeCompact.comap_weylHom_stabilizer
/--
info: 'TopComb.OrbitDegreeCompact.comap_weylHom_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.comap_weylHom_stabilizer

#check TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant_of_commGroup
/--
info: 'TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant_of_commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant_of_commGroup

-- TopComb.Index.OrbitDegreeCompactCorollaries.FiniteIndexCongruence

#check TopComb.OrbitDegreeCompact.localDegree_modEq_index_of_finiteIndex
/--
info: 'TopComb.OrbitDegreeCompact.localDegree_modEq_index_of_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.localDegree_modEq_index_of_finiteIndex

#check TopComb.OrbitDegreeCompact.coeff_mul_localDegree_modEq_of_finiteIndex
/--
info: 'TopComb.OrbitDegreeCompact.coeff_mul_localDegree_modEq_of_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coeff_mul_localDegree_modEq_of_finiteIndex

#check TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_finiteIndex
/--
info: 'TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_finiteIndex

-- TopComb.Index.OrbitDegreeCompactCorollaries.GenericVectors

#check TopComb.OrbitDegreeCompact.orbitType_mk_injective_of_commGroup
/--
info: 'TopComb.OrbitDegreeCompact.orbitType_mk_injective_of_commGroup' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.orbitType_mk_injective_of_commGroup

#check TopComb.OrbitDegreeCompact.eventually_fixes_of_finite
/--
info: 'TopComb.OrbitDegreeCompact.eventually_fixes_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.eventually_fixes_of_finite

#check TopComb.OrbitDegreeCompact.finite_isotropy_of_commGroup
/--
info: 'TopComb.OrbitDegreeCompact.finite_isotropy_of_commGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.finite_isotropy_of_commGroup

#check TopComb.OrbitDegreeCompact.eventually_stabilizer_le
/--
info: 'TopComb.OrbitDegreeCompact.eventually_stabilizer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.eventually_stabilizer_le

#check TopComb.OrbitDegreeCompact.exists_chart_isotropy_eq
/--
info: 'TopComb.OrbitDegreeCompact.exists_chart_isotropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_chart_isotropy_eq

#check TopComb.OrbitDegreeCompact.exists_chart_isotropy_inter
/--
info: 'TopComb.OrbitDegreeCompact.exists_chart_isotropy_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_chart_isotropy_inter

-- TopComb.Index.OrbitDegreeCompactCorollaries.IsotropyCongruence

#check TopComb.OrbitDegreeCompact.fixAt_one_eq_fix_restrict
/--
info: 'TopComb.OrbitDegreeCompact.fixAt_one_eq_fix_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.fixAt_one_eq_fix_restrict

#check TopComb.OrbitDegreeCompact.finrank_fixAt_le_coveringDim
/--
info: 'TopComb.OrbitDegreeCompact.finrank_fixAt_le_coveringDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.finrank_fixAt_le_coveringDim

#check TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_isotropy_compact
/--
info: 'TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_isotropy_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_isotropy_compact

-- TopComb.Index.OrbitDegreeCompactCorollaries.NormalModelPair

#check TopComb.OrbitDegreeCompact.exists_equivariant_map_of_finrank_le_compact
/--
info: 'TopComb.OrbitDegreeCompact.exists_equivariant_map_of_finrank_le_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_equivariant_map_of_finrank_le_compact

#check TopComb.OrbitDegreeCompact.exists_isNormalMap_add_compact
/--
info: 'TopComb.OrbitDegreeCompact.exists_isNormalMap_add_compact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_isNormalMap_add_compact

#check TopComb.OrbitDegreeCompact.exists_stabilizer_iff_of_finite
/--
info: 'TopComb.OrbitDegreeCompact.exists_stabilizer_iff_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_stabilizer_iff_of_finite

#check TopComb.OrbitDegreeCompact.exists_normalModel_pair
/--
info: 'TopComb.OrbitDegreeCompact.exists_normalModel_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_normalModel_pair

-- TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeDegree

#check TopComb.OrbitDegree.FixedRow.coveringDim_eq_of_isLocallySmooth
/--
info: 'TopComb.OrbitDegree.FixedRow.coveringDim_eq_of_isLocallySmooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coveringDim_eq_of_isLocallySmooth

#check TopComb.OrbitDegreeCompact.exists_degree_sub_eq_mul_of_semifree
/--
info: 'TopComb.OrbitDegreeCompact.exists_degree_sub_eq_mul_of_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_degree_sub_eq_mul_of_semifree

-- TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeTorus

#check TopComb.OrbitDegreeCompact.exists_orderOf_eq_prime
/--
info: 'TopComb.OrbitDegreeCompact.exists_orderOf_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_orderOf_eq_prime

#check TopComb.OrbitDegreeCompact.coeff_eq_one_or_of_semifree
/--
info: 'TopComb.OrbitDegreeCompact.coeff_eq_one_or_of_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coeff_eq_one_or_of_semifree

#check TopComb.OrbitDegreeCompact.exists_isTorus_ne_bot
/--
info: 'TopComb.OrbitDegreeCompact.exists_isTorus_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_isTorus_ne_bot
