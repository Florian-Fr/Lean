module

import TopComb.PLMfd.CrossSphereMesh

/-!
# Equivariant fine triangulations

Statements and transitive axioms for the finite-polyhedron compatibility theorems,
fine affine-involution triangulations (and their case `A = id`), and antipodal mesh estimates.
-/

#check TopComb.DGBridge.subdivision_iff
/--
info: 'TopComb.DGBridge.subdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DGBridge.subdivision_iff

#check TopComb.DGBridge.restrict_eq
/--
info: 'TopComb.DGBridge.restrict_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DGBridge.restrict_eq

#check TopComb.DGBridge.polyhedron_iff
/--
info: 'TopComb.DGBridge.polyhedron_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DGBridge.polyhedron_iff

#check TopComb.IsCompactPolyhedron.exists_fine_affineInvolution
/--
info: 'TopComb.IsCompactPolyhedron.exists_fine_affineInvolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.exists_fine_affineInvolution

#check TopComb.IsCompactPolyhedron.exists_fine_triangulation
/--
info: 'TopComb.IsCompactPolyhedron.exists_fine_triangulation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.exists_fine_triangulation

#check TopComb.IsCompactPolyhedron.exists_fine_antipodal_image
/--
info: 'TopComb.IsCompactPolyhedron.exists_fine_antipodal_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.exists_fine_antipodal_image

#check TopComb.IsCompactPolyhedron.exists_fine_antipodal_radial
/--
info: 'TopComb.IsCompactPolyhedron.exists_fine_antipodal_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.exists_fine_antipodal_radial

#check TopComb.exists_fine_crossSphere_euclidean
/--
info: 'TopComb.exists_fine_crossSphere_euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fine_crossSphere_euclidean
