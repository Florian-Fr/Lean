module

import TopComb.EquivariantHomotopy.DegreeCongruences.BottCoefficients
import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
import TopComb.EquivariantHomotopy.DegreeCongruences.CongruenceSystems
import TopComb.EquivariantHomotopy.DegreeCongruences.CyclicExtensions
import TopComb.EquivariantHomotopy.DegreeCongruences.DegreeCharacters
import TopComb.EquivariantHomotopy.DegreeCongruences.DegreeRealization
import TopComb.EquivariantHomotopy.DegreeCongruences.DiagonalRepresentations
import TopComb.EquivariantHomotopy.DegreeCongruences.FixedPointCharacters
import TopComb.EquivariantHomotopy.DegreeCongruences.LineBundleNaturality
import TopComb.EquivariantHomotopy.DegreeCongruences.PointedCongruences
import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
import TopComb.EquivariantHomotopy.DegreeCongruences.PoleProjection
import TopComb.EquivariantHomotopy.DegreeCongruences.RadialCoefficients
import TopComb.EquivariantHomotopy.DegreeCongruences.TrivialSummands
import TopComb.EquivariantHomotopy.DegreeCongruences.WeylCoefficients
import TopComb.EquivariantHomotopy.DegreeCongruences.WeylSphereMaps

/-! # Axiom audit of the congruences between the degrees of maps of representation spheres

Each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.UnitaryRep.exists_fixedDegree_eq
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq

#check @TopComb.UnitaryRep.fixedDegree_conj
/--
info: 'TopComb.UnitaryRep.fixedDegree_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_conj

#check @TopComb.UnitaryRep.weylMap
/--
info: 'TopComb.UnitaryRep.weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylMap

#check @TopComb.UnitaryRep.fixedDegree_weylMap
/--
info: 'TopComb.UnitaryRep.fixedDegree_weylMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_weylMap

#check @TopComb.UnitaryRep.contRep
/--
info: 'TopComb.UnitaryRep.contRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.contRep

#check @TopComb.UnitaryRep.dimensions_contRep
/--
info: 'TopComb.UnitaryRep.dimensions_contRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.dimensions_contRep

#check @TopComb.UnitaryRep.degreeNumber
/--
info: 'TopComb.UnitaryRep.degreeNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degreeNumber

#check @TopComb.UnitaryRep.degreeNumber_eq
/--
info: 'TopComb.UnitaryRep.degreeNumber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degreeNumber_eq

#check @TopComb.UnitaryRep.weylCoefficient
/--
info: 'TopComb.UnitaryRep.weylCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylCoefficient

#check @TopComb.UnitaryRep.weylCoefficient_self
/--
info: 'TopComb.UnitaryRep.weylCoefficient_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylCoefficient_self

#check @TopComb.UnitaryRep.finsum_weylCoefficient
/--
info: 'TopComb.UnitaryRep.finsum_weylCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.finsum_weylCoefficient

#check @TopComb.UnitaryRep.index_normalizer_eq_relIndex
/--
info: 'TopComb.UnitaryRep.index_normalizer_eq_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.index_normalizer_eq_relIndex

#check @TopComb.UnitaryRep.IsDegreeCharacter.exists_classes_eq
/--
info: 'TopComb.UnitaryRep.IsDegreeCharacter.exists_classes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.IsDegreeCharacter.exists_classes_eq

#check @TopComb.UnitaryRep.SatisfiesCongruence
/--
info: 'TopComb.UnitaryRep.SatisfiesCongruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.SatisfiesCongruence

#check @TopComb.UnitaryRep.satisfiesCongruence_iff
/--
info: 'TopComb.UnitaryRep.satisfiesCongruence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_iff

#check @TopComb.UnitaryRep.SatisfiesCongruence.modEq
/--
info: 'TopComb.UnitaryRep.SatisfiesCongruence.modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.SatisfiesCongruence.modEq

#check @TopComb.UnitaryRep.satisfiesCongruence_iff_int
/--
info: 'TopComb.UnitaryRep.satisfiesCongruence_iff_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_iff_int

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_of_congruences
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_of_congruences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_of_congruences

#check @TopComb.UnitaryRep.exists_polynomial_value
/--
info: 'TopComb.UnitaryRep.exists_polynomial_value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_polynomial_value

#check @TopComb.UnitaryRep.value_contRep_eq
/--
info: 'TopComb.UnitaryRep.value_contRep_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.value_contRep_eq

#check @TopComb.UnitaryRep.value_contRep_congr
/--
info: 'TopComb.UnitaryRep.value_contRep_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.value_contRep_congr

#check @TopComb.UnitaryRep.RadialCoefficients.value_mul_degree
/--
info: 'TopComb.UnitaryRep.RadialCoefficients.value_mul_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.RadialCoefficients.value_mul_degree

#check @TopComb.UnitaryRep.RadialCoefficients.degree_eq
/--
info: 'TopComb.UnitaryRep.RadialCoefficients.degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.RadialCoefficients.degree_eq

#check @TopComb.UnitaryRep.RadialCoefficients.degreeEquation
/--
info: 'TopComb.UnitaryRep.RadialCoefficients.degreeEquation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.RadialCoefficients.degreeEquation

#check @TopComb.EquivariantThom.exists_smul_repBottK_eq
/--
info: 'TopComb.EquivariantThom.exists_smul_repBottK_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_smul_repBottK_eq

#check @TopComb.EquivariantThom.smul_repBottK_injective
/--
info: 'TopComb.EquivariantThom.smul_repBottK_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.smul_repBottK_injective

#check @TopComb.EquivariantThom.eq_repBottK
/--
info: 'TopComb.EquivariantThom.eq_repBottK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.eq_repBottK

#check @TopComb.EquivariantThom.resK_repBottK
/--
info: 'TopComb.EquivariantThom.resK_repBottK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.resK_repBottK

#check @TopComb.UnitaryRep.bottCoefficient
/--
info: 'TopComb.UnitaryRep.bottCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient

#check @TopComb.UnitaryRep.pull_repBottK
/--
info: 'TopComb.UnitaryRep.pull_repBottK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pull_repBottK

#check @TopComb.UnitaryRep.bottCoefficient_comp
/--
info: 'TopComb.UnitaryRep.bottCoefficient_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient_comp

#check @TopComb.UnitaryRep.bottCoefficient_homotopic
/--
info: 'TopComb.UnitaryRep.bottCoefficient_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient_homotopic

#check @TopComb.UnitaryRep.bottCoefficient_isometry
/--
info: 'TopComb.UnitaryRep.bottCoefficient_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient_isometry

#check @TopComb.UnitaryRep.bottCoefficient_res
/--
info: 'TopComb.UnitaryRep.bottCoefficient_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient_res

#check @TopComb.UnitaryRep.bottCoefficients
/--
info: 'TopComb.UnitaryRep.bottCoefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficients

#check @TopComb.UnitaryRep.exists_degreeEquation
/--
info: 'TopComb.UnitaryRep.exists_degreeEquation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_degreeEquation

#check @TopComb.UnitaryRep.exists_sum_degreeNumber
/--
info: 'TopComb.UnitaryRep.exists_sum_degreeNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_sum_degreeNumber

#check @TopComb.UnitaryRep.exists_weylClasses_eq
/--
info: 'TopComb.UnitaryRep.exists_weylClasses_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_weylClasses_eq

#check @TopComb.UnitaryRep.satisfiesCongruence_fixedDegree
/--
info: 'TopComb.UnitaryRep.satisfiesCongruence_fixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_fixedDegree

#check @TopComb.UnitaryRep.exists_fixedDegree_eq_iff
/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_iff

#check @TopComb.poleHomeomorph
/--
info: 'TopComb.poleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleHomeomorph

#check @TopComb.poleRadialMap
/--
info: 'TopComb.poleRadialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleRadialMap

#check @TopComb.degree_poleRadialMap
/--
info: 'TopComb.degree_poleRadialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_poleRadialMap

#check @TopComb.suspMap
/--
info: 'TopComb.suspMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspMap

#check @TopComb.onePointDegree
/--
info: 'TopComb.onePointDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree

#check @TopComb.onePointDegree_of_finrank_ne
/--
info: 'TopComb.onePointDegree_of_finrank_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_of_finrank_ne

#check @TopComb.onePointDegree_congr
/--
info: 'TopComb.onePointDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_congr

#check @TopComb.onePointDegree_eq_selfMapDegree
/--
info: 'TopComb.onePointDegree_eq_selfMapDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_eq_selfMapDegree

#check @TopComb.onePointDegree_id
/--
info: 'TopComb.onePointDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_id

#check @TopComb.onePointDegree_const
/--
info: 'TopComb.onePointDegree_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_const

#check @TopComb.onePointDegree_of_subsingleton
/--
info: 'TopComb.onePointDegree_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointDegree_of_subsingleton

#check @TopComb.UnitaryRep.fixedOnePointMap
/--
info: 'TopComb.UnitaryRep.fixedOnePointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedOnePointMap

#check @TopComb.UnitaryRep.onePointIncl_fixedOnePointMap
/--
info: 'TopComb.UnitaryRep.onePointIncl_fixedOnePointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointIncl_fixedOnePointMap

#check @TopComb.UnitaryRep.suspEquivariant
/--
info: 'TopComb.UnitaryRep.suspEquivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.suspEquivariant

#check @TopComb.UnitaryRep.fixedDegree_suspEquivariant
/--
info: 'TopComb.UnitaryRep.fixedDegree_suspEquivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_suspEquivariant

#check @TopComb.UnitaryRep.value_addTrivial
/--
info: 'TopComb.UnitaryRep.value_addTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.value_addTrivial

#check @TopComb.UnitaryRep.degreeNumber_addTrivial
/--
info: 'TopComb.UnitaryRep.degreeNumber_addTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.degreeNumber_addTrivial

#check @TopComb.UnitaryRep.weylCoefficient_addTrivial
/--
info: 'TopComb.UnitaryRep.weylCoefficient_addTrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.weylCoefficient_addTrivial

#check @TopComb.UnitaryRep.exists_degreeEquation_onePoint
/--
info: 'TopComb.UnitaryRep.exists_degreeEquation_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_degreeEquation_onePoint

#check @TopComb.UnitaryRep.exists_sum_onePointDegree
/--
info: 'TopComb.UnitaryRep.exists_sum_onePointDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_sum_onePointDegree

#check @TopComb.UnitaryRep.exists_weylClasses_eq_onePoint
/--
info: 'TopComb.UnitaryRep.exists_weylClasses_eq_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_weylClasses_eq_onePoint

#check @TopComb.UnitaryRep.satisfiesCongruence_onePointDegree
/--
info: 'TopComb.UnitaryRep.satisfiesCongruence_onePointDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.satisfiesCongruence_onePointDegree

#check @TopComb.UnitaryRep.onePointDegree_congr_fixed
/--
info: 'TopComb.UnitaryRep.onePointDegree_congr_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointDegree_congr_fixed
