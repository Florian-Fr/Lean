module

import TopComb.ConvexEquipartitions.PartitionFunctions

/-!
# Axiom audit: functions on the space of equal measure partitions

The statements on equivariant functions on the space of partitions into convex sets of equal
measure, for numbers of parts that are not prime powers, and a check that they depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.ConvexEquipartitions.exists_equivariant_map_partition_Wne
/--
info: 'TopComb.ConvexEquipartitions.exists_equivariant_map_partition_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_equivariant_map_partition_Wne

#check TopComb.ConvexEquipartitions.exists_functions_not_equalized
/--
info: 'TopComb.ConvexEquipartitions.exists_functions_not_equalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_functions_not_equalized
