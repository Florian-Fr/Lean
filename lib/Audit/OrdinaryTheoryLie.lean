module

import TopComb.Mackey.OrdinaryTheoryLie.BoundaryFormula
import TopComb.Mackey.OrdinaryTheoryLie.CellPairs
import TopComb.Mackey.OrdinaryTheoryLie.CellularClasses
import TopComb.Mackey.OrdinaryTheoryLie.CellularMaps
import TopComb.Mackey.OrdinaryTheoryLie.Classification
import TopComb.Mackey.OrdinaryTheoryLie.Coefficients
import TopComb.Mackey.OrdinaryTheoryLie.CohomologyClassification
import TopComb.Mackey.OrdinaryTheoryLie.CohomologyTheories
import TopComb.Mackey.OrdinaryTheoryLie.ComplexConstructions
import TopComb.Mackey.OrdinaryTheoryLie.ComplexPairs
import TopComb.Mackey.OrdinaryTheoryLie.Correspondence
import TopComb.Mackey.OrdinaryTheoryLie.FiniteGroups
import TopComb.Mackey.OrdinaryTheoryLie.FiniteGroupsCohomology
import TopComb.Mackey.OrdinaryTheoryLie.FiniteSums
import TopComb.Mackey.OrdinaryTheoryLie.FixedPointClasses
import TopComb.Mackey.OrdinaryTheoryLie.NaturalFamilies
import TopComb.Mackey.OrdinaryTheoryLie.OrbitDisks
import TopComb.Mackey.OrdinaryTheoryLie.OrbitTheories
import TopComb.Mackey.OrdinaryTheoryLie.PairSuspension
import TopComb.Mackey.OrdinaryTheoryLie.PullbackTheories
import TopComb.Mackey.OrdinaryTheoryLie.Skeletal

/-! Ordinary equivariant homology and cohomology theories for topological groups and their
coefficient systems; tom Dieck, *Transformation Groups*, Section II.9. Each `#print axioms` is
guarded to list at most Lean's three standard axioms. -/

#check @TopComb.PairPullback.fixedPoints
/--
info: 'TopComb.PairPullback.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairPullback.fixedPoints

#check @TopComb.PairPullback.underlying
/--
info: 'TopComb.PairPullback.underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairPullback.underlying

#check @TopComb.EquivariantHomologyTheory.pullback
/--
info: 'TopComb.EquivariantHomologyTheory.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.pullback

#check @TopComb.EquivariantHomologyTheory.toGHomologyTheory
/--
info: 'TopComb.EquivariantHomologyTheory.toGHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.toGHomologyTheory

#check @TopComb.EquivariantHomologyTheory.Transformation.pullback
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.pullback

#check @TopComb.GHomologyTheory.orbitTheory
/--
info: 'TopComb.GHomologyTheory.orbitTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.orbitTheory

#check @TopComb.GHomologyTheory.fixedPointTransformation
/--
info: 'TopComb.GHomologyTheory.fixedPointTransformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.fixedPointTransformation

#check @TopComb.GHomologyTheory.fixedPointTransformation_fixedPointClass
/--
info: 'TopComb.GHomologyTheory.fixedPointTransformation_fixedPointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.fixedPointTransformation_fixedPointClass

#check @TopComb.GHomologyTheory.coefficients
/--
info: 'TopComb.GHomologyTheory.coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.coefficients

#check @TopComb.RelGCWComplex.isFiniteOr_of_finite
/--
info: 'TopComb.RelGCWComplex.isFiniteOr_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isFiniteOr_of_finite

#check @TopComb.GTopPair.exists_cellular
/--
info: 'TopComb.GTopPair.exists_cellular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.exists_cellular

#check @TopComb.GTopPair.isCellularClass_isSubcomplexPair
/--
info: 'TopComb.GTopPair.isCellularClass_isSubcomplexPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isCellularClass_isSubcomplexPair

#check @TopComb.GTopPair.isCellularClass_isComplexPair
/--
info: 'TopComb.GTopPair.isCellularClass_isComplexPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.isCellularClass_isComplexPair

#check @TopComb.GHomologyTheory.TransformationOn.eq_of_orbit
/--
info: 'TopComb.GHomologyTheory.TransformationOn.eq_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.TransformationOn.eq_of_orbit

#check @TopComb.GHomologyTheory.existsUnique_transformationOn
/--
info: 'TopComb.GHomologyTheory.existsUnique_transformationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.existsUnique_transformationOn

#check @TopComb.GHomologyTheory.transformationOnEquiv
/--
info: 'TopComb.GHomologyTheory.transformationOnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.transformationOnEquiv

#check @TopComb.GHomologyTheory.existsUnique_equiv
/--
info: 'TopComb.GHomologyTheory.existsUnique_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.existsUnique_equiv

#check @TopComb.GHomologyTheory.TransformationOn.bijective_of_orbit
/--
info: 'TopComb.GHomologyTheory.TransformationOn.bijective_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.TransformationOn.bijective_of_orbit

#check @TopComb.exists_hom_of_dual
/--
info: 'TopComb.exists_hom_of_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hom_of_dual

#check @TopComb.GCohomologyTheory.dual
/--
info: 'TopComb.GCohomologyTheory.dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.dual

#check @TopComb.GCohomologyTheory.isOrdinary_dual
/--
info: 'TopComb.GCohomologyTheory.isOrdinary_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.isOrdinary_dual

#check @TopComb.GCohomologyTheory.coefficients
/--
info: 'TopComb.GCohomologyTheory.coefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.coefficients

#check @TopComb.GCohomologyTheory.TransformationOn.eq_of_orbit
/--
info: 'TopComb.GCohomologyTheory.TransformationOn.eq_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.TransformationOn.eq_of_orbit

#check @TopComb.GCohomologyTheory.existsUnique_transformationOn
/--
info: 'TopComb.GCohomologyTheory.existsUnique_transformationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.existsUnique_transformationOn

#check @TopComb.GCohomologyTheory.transformationOnEquiv
/--
info: 'TopComb.GCohomologyTheory.transformationOnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.transformationOnEquiv

#check @TopComb.GCohomologyTheory.existsUnique_equiv
/--
info: 'TopComb.GCohomologyTheory.existsUnique_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.existsUnique_equiv

#check @TopComb.GCohomologyTheory.TransformationOn.bijective_of_orbit
/--
info: 'TopComb.GCohomologyTheory.TransformationOn.bijective_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCohomologyTheory.TransformationOn.bijective_of_orbit

#check @TopComb.EquivariantHomologyTheory.isFiniteRelComplex_underlying_iff
/--
info: 'TopComb.EquivariantHomologyTheory.isFiniteRelComplex_underlying_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.isFiniteRelComplex_underlying_iff

#check @TopComb.EquivariantHomologyTheory.TransformationOn.eq_of_discrete
/--
info: 'TopComb.EquivariantHomologyTheory.TransformationOn.eq_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.TransformationOn.eq_of_discrete

#check @TopComb.EquivariantHomologyTheory.existsUnique_transformationOn
/--
info: 'TopComb.EquivariantHomologyTheory.existsUnique_transformationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.existsUnique_transformationOn

#check @TopComb.CoefficientHom.eq_toGHomologyTheory_classify
/--
info: 'TopComb.CoefficientHom.eq_toGHomologyTheory_classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.eq_toGHomologyTheory_classify

#check @TopComb.EquivariantCohomologyTheory.pullback
/--
info: 'TopComb.EquivariantCohomologyTheory.pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.pullback

#check @TopComb.EquivariantCohomologyTheory.TransformationOn.eq_of_discrete
/--
info: 'TopComb.EquivariantCohomologyTheory.TransformationOn.eq_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.TransformationOn.eq_of_discrete

#check @TopComb.EquivariantCohomologyTheory.existsUnique_transformationOn
/--
info: 'TopComb.EquivariantCohomologyTheory.existsUnique_transformationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.existsUnique_transformationOn

#check @TopComb.CoefficientCohom.eq_classify
/--
info: 'TopComb.CoefficientCohom.eq_classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.eq_classify
