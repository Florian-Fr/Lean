module

import TopComb.ConvexEquipartitions.PartitionTheorems

/-!
# Axiom audit: convex partitions that equalize functions

The statements on convex partitions into a prime power number of parts of equal measure that
equalize `d - 1` functions, and a check that they depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
-/

#check TopComb.ConvexEquipartitions.exists_sites_forall_eq
/--
info: 'TopComb.ConvexEquipartitions.exists_sites_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_sites_forall_eq

#check TopComb.ConvexEquipartitions.exists_partition_forall_eq
/--
info: 'TopComb.ConvexEquipartitions.exists_partition_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_partition_forall_eq

#check TopComb.ConvexEquipartitions.forall_exists_partition_iff_isPrimePow
/--
info: 'TopComb.ConvexEquipartitions.forall_exists_partition_iff_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.forall_exists_partition_iff_isPrimePow

#check TopComb.ConvexEquipartitions.exists_partition_convexBody_forall_eq
/--
info: 'TopComb.ConvexEquipartitions.exists_partition_convexBody_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_partition_convexBody_forall_eq

#check TopComb.ConvexEquipartitions.exists_convexBodies_equal_volume
/--
info: 'TopComb.ConvexEquipartitions.exists_convexBodies_equal_volume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_convexBodies_equal_volume

#check TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter
/--
info: 'TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter

#check TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter_polygon
/--
info: 'TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter_polygon' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_convexBodies_equal_area_perimeter_polygon
