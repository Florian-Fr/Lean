module

import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitContractible
import TopComb.TransformationGroups.OrbitSpaceContractible.TrivialCoefficients

/-!
# Axiom audit for orbit spaces of `G`-complexes of discrete groups

`TransformationGroups/OrbitSpaceContractible/`: the cells of the orbit pair, contractibility of
orbit spaces of finite groups, equivariant cellular cohomology with coefficients in the group ring
and in a trivial module. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.RelGCWComplex.full_ordMap
/--
info: 'TopComb.RelGCWComplex.full_ordMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.full_ordMap

#check @TopComb.RelGCWComplex.orbitRelCWComplex
/--
info: 'TopComb.RelGCWComplex.orbitRelCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.orbitRelCWComplex

#check @TopComb.RelGCWComplex.isEquivariant_incidenceSystem
/--
info: 'TopComb.RelGCWComplex.isEquivariant_incidenceSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isEquivariant_incidenceSystem

#check @TopComb.RelGCWComplex.isExact_incidenceSystem_orbit_iff
/--
info: 'TopComb.RelGCWComplex.isExact_incidenceSystem_orbit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isExact_incidenceSystem_orbit_iff

#check @TopComb.contractibleSpace_of_isExact
/--
info: 'TopComb.contractibleSpace_of_isExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_isExact

#check @TopComb.RelGCWComplex.contractibleSpace_orbitRel_quotient
/--
info: 'TopComb.RelGCWComplex.contractibleSpace_orbitRel_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.contractibleSpace_orbitRel_quotient

#check @TopComb.homLeftRegularEquiv
/--
info: 'TopComb.homLeftRegularEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homLeftRegularEquiv

#check @TopComb.cellularSingularCohomologyEquiv
/--
info: 'TopComb.cellularSingularCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellularSingularCohomologyEquiv

#check @TopComb.RelGCWComplex.cellularCohomologyLeftRegularEquiv
/--
info: 'TopComb.RelGCWComplex.cellularCohomologyLeftRegularEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCohomologyLeftRegularEquiv

#check @TopComb.precompTrivial_bijective
/--
info: 'TopComb.precompTrivial_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.precompTrivial_bijective

#check @TopComb.RelGCWComplex.cellularCochainsTrivialIso
/--
info: 'TopComb.RelGCWComplex.cellularCochainsTrivialIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCochainsTrivialIso

#check @TopComb.RelGCWComplex.cellularCohomologyTrivialEquiv
/--
info: 'TopComb.RelGCWComplex.cellularCohomologyTrivialEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCohomologyTrivialEquiv
