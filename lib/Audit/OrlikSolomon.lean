module

import TopComb.Arrangement.ExteriorBoundary
import TopComb.Arrangement.HyperplaneMatroid
import TopComb.Arrangement.OrlikSolomon

/-!
# Axiom audit: Orlik–Solomon algebras

The statements of the results on the boundary operator of an exterior algebra, on Orlik–Solomon
algebras of matroids, and on the matroid of a hyperplane arrangement, and a check that they depend
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.wedgeList
/--
info: 'TopComb.wedgeList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeList

#check TopComb.exteriorBoundary
/--
info: 'TopComb.exteriorBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorBoundary

#check TopComb.exteriorBoundary_wedgeList
/--
info: 'TopComb.exteriorBoundary_wedgeList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorBoundary_wedgeList

#check TopComb.eq_exteriorBoundary
/--
info: 'TopComb.eq_exteriorBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_exteriorBoundary

#check TopComb.exteriorBoundary_exteriorBoundary
/--
info: 'TopComb.exteriorBoundary_exteriorBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorBoundary_exteriorBoundary

#check TopComb.mul_exteriorBoundary_cons
/--
info: 'TopComb.mul_exteriorBoundary_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_exteriorBoundary_cons

#check TopComb.exteriorBoundary_mul_of_mem
/--
info: 'TopComb.exteriorBoundary_mul_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorBoundary_mul_of_mem

#check TopComb.exteriorBoundary_mem
/--
info: 'TopComb.exteriorBoundary_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorBoundary_mem

#check TopComb.RankOneFlat
/--
info: 'TopComb.RankOneFlat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RankOneFlat

#check TopComb.rankOneFlatMatroid
/--
info: 'TopComb.rankOneFlatMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankOneFlatMatroid

#check TopComb.rankOneFlatMatroid_indep_iff
/--
info: 'TopComb.rankOneFlatMatroid_indep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankOneFlatMatroid_indep_iff

#check TopComb.orlikSolomonIdeal
/--
info: 'TopComb.orlikSolomonIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonIdeal

#check TopComb.isHomogeneous_orlikSolomonIdeal
/--
info: 'TopComb.isHomogeneous_orlikSolomonIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomogeneous_orlikSolomonIdeal

#check TopComb.wedgeList_mem_orlikSolomonIdeal
/--
info: 'TopComb.wedgeList_mem_orlikSolomonIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeList_mem_orlikSolomonIdeal

#check TopComb.wedgeList_mem_orlikSolomonIdeal_of_eRk_lt
/--
info: 'TopComb.wedgeList_mem_orlikSolomonIdeal_of_eRk_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wedgeList_mem_orlikSolomonIdeal_of_eRk_lt

#check TopComb.orlikSolomonIdeal_eq_span_flats
/--
info: 'TopComb.orlikSolomonIdeal_eq_span_flats' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonIdeal_eq_span_flats

#check TopComb.OrlikSolomonAlgebra
/--
info: 'TopComb.OrlikSolomonAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrlikSolomonAlgebra

#check TopComb.orlikSolomonPiece
/--
info: 'TopComb.orlikSolomonPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonPiece

#check TopComb.orlikSolomonComplex
/--
info: 'TopComb.orlikSolomonComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonComplex

#check TopComb.orlikSolomonComplex_d
/--
info: 'TopComb.orlikSolomonComplex_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonComplex_d

#check TopComb.orlikSolomonAlgEquivOfSimple
/--
info: 'TopComb.orlikSolomonAlgEquivOfSimple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orlikSolomonAlgEquivOfSimple

#check TopComb.linearMatroid
/--
info: 'TopComb.linearMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearMatroid

#check TopComb.mem_closure_linearMatroid_iff
/--
info: 'TopComb.mem_closure_linearMatroid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_linearMatroid_iff

#check TopComb.hyperplaneMatroid
/--
info: 'TopComb.hyperplaneMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hyperplaneMatroid

#check TopComb.mem_closure_hyperplaneMatroid_iff
/--
info: 'TopComb.mem_closure_hyperplaneMatroid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_hyperplaneMatroid_iff

#check TopComb.flatsOrderIsoIntersectionLattice
/--
info: 'TopComb.flatsOrderIsoIntersectionLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flatsOrderIsoIntersectionLattice
