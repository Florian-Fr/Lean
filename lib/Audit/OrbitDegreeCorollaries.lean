module

import TopComb.Index.OrbitDegreeCorollaries.ChainCoefficients
import TopComb.Index.OrbitDegreeCorollaries.ChainModels
import TopComb.Index.OrbitDegreeCorollaries.CoefficientCongruence
import TopComb.Index.OrbitDegreeCorollaries.Collapse
import TopComb.Index.OrbitDegreeCorollaries.DivisibleOrbits
import TopComb.Index.OrbitDegreeCorollaries.GenericVectors
import TopComb.Index.OrbitDegreeCorollaries.InvariantSubspaces
import TopComb.Index.OrbitDegreeCorollaries.LocalDegreeCongruence
import TopComb.Index.OrbitDegreeCorollaries.ModelComparison
import TopComb.Index.OrbitDegreeCorollaries.SphereCongruence
import TopComb.Index.OrbitDegreeCorollaries.TargetManifold

/-! The equivariant collapse at a fixed point, and the coefficients of normal models along chains of
isotropy groups: each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain
/--
info: 'TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain

#check @TopComb.OrbitDegree.eq_mul_prod_of_chain
/--
info: 'TopComb.OrbitDegree.eq_mul_prod_of_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.eq_mul_prod_of_chain

#check @TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy
/--
info: 'TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy

#check @TopComb.OrbitDegree.LinearTube.IsNormalMap
/--
info: 'TopComb.OrbitDegree.LinearTube.IsNormalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsNormalMap

#check @TopComb.OrbitDegree.LinearTube.exists_isNormalMap_add
/--
info: 'TopComb.OrbitDegree.LinearTube.exists_isNormalMap_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.exists_isNormalMap_add

#check @TopComb.OrbitDegree.LinearTube.exists_isNormalMap_seq
/--
info: 'TopComb.OrbitDegree.LinearTube.exists_isNormalMap_seq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.exists_isNormalMap_seq

#check @TopComb.OrbitDegree.LinearTube.IsNormalMap.model
/--
info: 'TopComb.OrbitDegree.LinearTube.IsNormalMap.model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsNormalMap.model

#check @TopComb.OrbitDegree.FixedRow.coeff_mul_localDegree_modEq
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_mul_localDegree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_mul_localDegree_modEq

#check @TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_modEq
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_modEq

#check @TopComb.OrbitDegree.LinearTube.collapseRep
/--
info: 'TopComb.OrbitDegree.LinearTube.collapseRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.collapseRep

#check @TopComb.OrbitDegree.LinearTube.collapse
/--
info: 'TopComb.OrbitDegree.LinearTube.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.collapse

#check @TopComb.OrbitDegree.LinearTube.degree_collapse
/--
info: 'TopComb.OrbitDegree.LinearTube.degree_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.degree_collapse

#check @TopComb.OrbitDegree.FixedRow.index_dvd_orbitCoeff
/--
info: 'TopComb.OrbitDegree.FixedRow.index_dvd_orbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.index_dvd_orbitCoeff

#check @TopComb.OrbitDegree.degree_modEq_of_index_dvd
/--
info: 'TopComb.OrbitDegree.degree_modEq_of_index_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.degree_modEq_of_index_dvd

#check @TopComb.OrbitDegree.degree_sub_modEq_mul_of_index_dvd
/--
info: 'TopComb.OrbitDegree.degree_sub_modEq_mul_of_index_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.degree_sub_modEq_mul_of_index_dvd

#check @TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_semifree
/--
info: 'TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_semifree

#check @TopComb.OrbitDegree.LinearTube.exists_isotropy_eq
/--
info: 'TopComb.OrbitDegree.LinearTube.exists_isotropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.exists_isotropy_eq

#check @TopComb.OrbitDegree.LinearTube.IsTube.exists_isotropy_inter
/--
info: 'TopComb.OrbitDegree.LinearTube.IsTube.exists_isotropy_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.exists_isotropy_inter

#check @TopComb.OrbitDegree.LinearTube.IsTube.eq_or_finrank_lt
/--
info: 'TopComb.OrbitDegree.LinearTube.IsTube.eq_or_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.eq_or_finrank_lt

#check @TopComb.OrbitDegree.restrictInvariant
/--
info: 'TopComb.OrbitDegree.restrictInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.restrictInvariant

#check @TopComb.OrbitDegree.exists_equivariant_map_of_finrank_le
/--
info: 'TopComb.OrbitDegree.exists_equivariant_map_of_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_map_of_finrank_le

#check @TopComb.OrbitDegree.exists_localDegree_eq_degree_unitMap
/--
info: 'TopComb.OrbitDegree.exists_localDegree_eq_degree_unitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_localDegree_eq_degree_unitMap

#check @TopComb.OrbitDegree.localDegree_modEq_index_of_eqOn
/--
info: 'TopComb.OrbitDegree.localDegree_modEq_index_of_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.localDegree_modEq_index_of_eqOn

#check @TopComb.OrbitDegree.isCoprime_localDegree_of_semifree
/--
info: 'TopComb.OrbitDegree.isCoprime_localDegree_of_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isCoprime_localDegree_of_semifree

#check @TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_eq
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_eq

#check @TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt
/--
info: 'TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_homotopy_of_finrank_lt

#check @TopComb.OrbitDegree.degree_modEq_index_of_eqOn
/--
info: 'TopComb.OrbitDegree.degree_modEq_index_of_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.degree_modEq_index_of_eqOn

#check @TopComb.OrbitDegree.DegreeRow
/--
info: 'TopComb.OrbitDegree.DegreeRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.DegreeRow

#check @TopComb.OrbitDegree.DegreeRow.toFixedRow
/--
info: 'TopComb.OrbitDegree.DegreeRow.toFixedRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.DegreeRow.toFixedRow

#check @TopComb.OrbitDegree.coveringDim_fixedSphere_collapseRep
/--
info: 'TopComb.OrbitDegree.coveringDim_fixedSphere_collapseRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coveringDim_fixedSphere_collapseRep
