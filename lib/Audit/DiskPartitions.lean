import TopComb.Geometry.HexagonPartition

/-! # Axiom audit: partitions of the plane and of space into disks

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/DiskPartitions.lean`.

Source: J. B. Wilker, *Tiling `R³` with circles and disks*, Geom. Dedicata 32 (1989), 203–209. -/

#check TopComb.not_isPartition_isDisk

/--
info: 'TopComb.not_isPartition_isDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartition_isDisk

#check TopComb.mk_compl_iUnion_isClosed_real

/--
info: 'TopComb.mk_compl_iUnion_isClosed_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_compl_iUnion_isClosed_real

#check TopComb.exists_isPartition_regularHexagon

/--
info: 'TopComb.exists_isPartition_regularHexagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPartition_regularHexagon

#check TopComb.exists_isPartition_hexagon

/--
info: 'TopComb.exists_isPartition_hexagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPartition_hexagon

#check TopComb.not_isPartition_cubes

/--
info: 'TopComb.not_isPartition_cubes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartition_cubes

#check TopComb.not_isPartition_isCompact

/--
info: 'TopComb.not_isPartition_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPartition_isCompact

#check TopComb.exists_eq_univ_of_iUnion_isClosed

/--
info: 'TopComb.exists_eq_univ_of_iUnion_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_univ_of_iUnion_isClosed

#check TopComb.mk_compl_iUnion_isClosed_eq_continuum

/--
info: 'TopComb.mk_compl_iUnion_isClosed_eq_continuum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_compl_iUnion_isClosed_eq_continuum
