module

import TopComb.Buildings.Overview

/-! Buildings: shellings, the Solomon–Tits theorem, apartments and retractions, and the building of
the general linear group.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Building.dist_comm
/--
info: 'TopComb.Building.dist_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.dist_comm

#check @TopComb.Building.isShellingOrder_of_linearExtension
/--
info: 'TopComb.Building.isShellingOrder_of_linearExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.isShellingOrder_of_linearExtension

#check @TopComb.Building.isShellable_complex
/--
info: 'TopComb.Building.isShellable_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.isShellable_complex

#check @TopComb.Building.hNumber_complex
/--
info: 'TopComb.Building.hNumber_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.hNumber_complex

#check @TopComb.Building.contractibleSpace_nonOppositeComplex
/--
info: 'TopComb.Building.contractibleSpace_nonOppositeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.contractibleSpace_nonOppositeComplex

#check @TopComb.Building.contractibleSpace_realization
/--
info: 'TopComb.Building.contractibleSpace_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.contractibleSpace_realization

#check @TopComb.Building.nonempty_homotopyEquiv_sphereWedge
/--
info: 'TopComb.Building.nonempty_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.nonempty_homotopyEquiv_sphereWedge

#check @TopComb.Building.nonempty_homotopyEquiv_sphereWedge_of_isLongest
/--
info: 'TopComb.Building.nonempty_homotopyEquiv_sphereWedge_of_isLongest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.nonempty_homotopyEquiv_sphereWedge_of_isLongest

#check @TopComb.Building.IsThin.isCombinatorialSphere
/--
info: 'TopComb.Building.IsThin.isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.IsThin.isCombinatorialSphere

#check @TopComb.Building.IsThin.nonempty_homeomorph_sphere
/--
info: 'TopComb.Building.IsThin.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.IsThin.nonempty_homeomorph_sphere

#check @TopComb.Building.existsUnique_between
/--
info: 'TopComb.Building.existsUnique_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.existsUnique_between

#check @TopComb.Building.exists_isApartment_of_opposite
/--
info: 'TopComb.Building.exists_isApartment_of_opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.exists_isApartment_of_opposite

#check @TopComb.Building.exists_isApartment_of_isometry
/--
info: 'TopComb.Building.exists_isApartment_of_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.exists_isApartment_of_isometry

#check @TopComb.Building.exists_isApartment
/--
info: 'TopComb.Building.exists_isApartment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.exists_isApartment

#check @TopComb.Building.retraction_comp_apartmentMap
/--
info: 'TopComb.Building.retraction_comp_apartmentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.retraction_comp_apartmentMap

#check @TopComb.Building.exists_retract
/--
info: 'TopComb.Building.exists_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Building.exists_retract

#check @TopComb.BruhatDecomposition.nonempty_homeomorph_cosetComplex
/--
info: 'TopComb.BruhatDecomposition.nonempty_homeomorph_cosetComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatDecomposition.nonempty_homeomorph_cosetComplex

#check @TopComb.BruhatDecomposition.nonempty_homotopyEquiv_sphereWedge_cosetComplex
/--
info: 'TopComb.BruhatDecomposition.nonempty_homotopyEquiv_sphereWedge_cosetComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatDecomposition.nonempty_homotopyEquiv_sphereWedge_cosetComplex

#check @TopComb.parabolic_bruhatDecompositionOfTitsSystem
/--
info: 'TopComb.parabolic_bruhatDecompositionOfTitsSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.parabolic_bruhatDecompositionOfTitsSystem

#check @TopComb.nonempty_homotopyEquiv_sphereWedge_titsSystem
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_titsSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_titsSystem

#check @TopComb.glPos_eq_iff
/--
info: 'TopComb.glPos_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glPos_eq_iff

#check @TopComb.exists_basis_of_isChain
/--
info: 'TopComb.exists_basis_of_isChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_isChain

#check @TopComb.nonempty_homeomorph_glBuilding
/--
info: 'TopComb.nonempty_homeomorph_glBuilding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_glBuilding

#check @TopComb.isLongest_revPerm
/--
info: 'TopComb.isLongest_revPerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLongest_revPerm

#check @TopComb.nonempty_homotopyEquiv_sphereWedge_submodule_of_field
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereWedge_submodule_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereWedge_submodule_of_field

#check @TopComb.Nerve.contractibleSpace_poly_of_finite_faces
/--
info: 'TopComb.Nerve.contractibleSpace_poly_of_finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.contractibleSpace_poly_of_finite_faces

#check @TopComb.Buildings.nonempty_homeomorph_sphere_perm
/--
info: 'TopComb.Buildings.nonempty_homeomorph_sphere_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Buildings.nonempty_homeomorph_sphere_perm

#check @TopComb.Buildings.ncard_facets_perm
/--
info: 'TopComb.Buildings.ncard_facets_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Buildings.ncard_facets_perm

#check @TopComb.Buildings.nonempty_homotopyEquiv_projectivePlane
/--
info: 'TopComb.Buildings.nonempty_homotopyEquiv_projectivePlane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Buildings.nonempty_homotopyEquiv_projectivePlane

#check @TopComb.Buildings.nonempty_homotopyEquiv_projectiveLine
/--
info: 'TopComb.Buildings.nonempty_homotopyEquiv_projectiveLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Buildings.nonempty_homotopyEquiv_projectiveLine
