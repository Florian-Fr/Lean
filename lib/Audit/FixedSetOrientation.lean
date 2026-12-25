module

import TopComb.Index.FixedSetOrientation.DiagonalSpheres
import TopComb.Index.FixedSetOrientation.EmbeddingIndex
import TopComb.Index.FixedSetOrientation.EquivariantEmbedding
import TopComb.Index.FixedSetOrientation.FreeCoefficient
import TopComb.Index.FixedSetOrientation.LocalOrientationMap
import TopComb.Index.FixedSetOrientation.Orientability
import TopComb.Index.FixedSetOrientation.RepresentationCharts
import TopComb.Index.FixedSetOrientation.UnitSpheres

/-! Orientability of the fixed sets of finite `p`-groups for odd `p`,
and degrees on fixed sets of unit spheres: each `#print axioms` is guarded to list
only Lean's three standard axioms. -/

#check @TopComb.EmbeddingIndex.localIndex_comp
/--
info: 'TopComb.EmbeddingIndex.localIndex_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddingIndex.localIndex_comp

#check @TopComb.EmbeddingIndex.localIndex_eq
/--
info: 'TopComb.EmbeddingIndex.localIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddingIndex.localIndex_eq

#check @TopComb.EmbeddingIndex.localOrientationEquiv_apply
/--
info: 'TopComb.EmbeddingIndex.localOrientationEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddingIndex.localOrientationEquiv_apply

#check @TopComb.EmbeddingIndex.localIndex_eq_degree_mul_degree
/--
info: 'TopComb.EmbeddingIndex.localIndex_eq_degree_mul_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddingIndex.localIndex_eq_degree_mul_degree

#check @TopComb.EmbeddingIndex.OrientedPoint.map_orientation
/--
info: 'TopComb.EmbeddingIndex.OrientedPoint.map_orientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EmbeddingIndex.OrientedPoint.map_orientation

#check @TopComb.OrbitDegree.isLocallyLinear_sphereAction
/--
info: 'TopComb.OrbitDegree.isLocallyLinear_sphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isLocallyLinear_sphereAction

#check @TopComb.OrbitDegree.nonempty_fixedRow_sphere
/--
info: 'TopComb.OrbitDegree.nonempty_fixedRow_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.nonempty_fixedRow_sphere

#check @TopComb.OrbitDegree.localIndex_eq_deg_mul_deg
/--
info: 'TopComb.OrbitDegree.localIndex_eq_deg_mul_deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.localIndex_eq_deg_mul_deg

#check @TopComb.OrbitDegree.localIndex_restrictFixed
/--
info: 'TopComb.OrbitDegree.localIndex_restrictFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.localIndex_restrictFixed

#check @TopComb.OrbitDegree.IsRepChart.exists_transition
/--
info: 'TopComb.OrbitDegree.IsRepChart.exists_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsRepChart.exists_transition

#check @TopComb.OrbitDegree.IsRepChart.exists_of_isPreconnected
/--
info: 'TopComb.OrbitDegree.IsRepChart.exists_of_isPreconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsRepChart.exists_of_isPreconnected

#check @TopComb.OrbitDegree.IsRepChart.sign_map_eq
/--
info: 'TopComb.OrbitDegree.IsRepChart.sign_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsRepChart.sign_map_eq

#check @TopComb.OrbitDegree.nonempty_orientedFixedSet
/--
info: 'TopComb.OrbitDegree.nonempty_orientedFixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.nonempty_orientedFixedSet

#check @TopComb.OrbitDegree.FixedRow.nonempty_orientedFixedSet
/--
info: 'TopComb.OrbitDegree.FixedRow.nonempty_orientedFixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.nonempty_orientedFixedSet

#check @TopComb.OrbitDegree.FixedRow.natAbs_deg_eq
/--
info: 'TopComb.OrbitDegree.FixedRow.natAbs_deg_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.natAbs_deg_eq

#check @TopComb.OrbitDegree.finrank_fixedVec_diagonalRep
/--
info: 'TopComb.OrbitDegree.finrank_fixedVec_diagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_fixedVec_diagonalRep

#check @TopComb.OrbitDegree.FixedRow.normalizerConcordant_diagonal
/--
info: 'TopComb.OrbitDegree.FixedRow.normalizerConcordant_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.normalizerConcordant_diagonal

#check @TopComb.OrbitDegree.FixedRow.natAbs_deg_repSphere
/--
info: 'TopComb.OrbitDegree.FixedRow.natAbs_deg_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.natAbs_deg_repSphere

#check @TopComb.OrbitDegree.FixedRow.normalizerConcordant_repSphere
/--
info: 'TopComb.OrbitDegree.FixedRow.normalizerConcordant_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.normalizerConcordant_repSphere

#check @TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_free
/--
info: 'TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.isCoprime_coeff_of_free
