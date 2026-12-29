import TopComb.Convex.ToleratedTverbergAsymptotics

/-! # Axiom audit of the library: the tolerated Tverberg theorem for large tolerance

Source: N. García-Colín, M. Raggi, E. Roldán-Pensado, *A note on the tolerated Tverberg theorem*,
arXiv:1606.01559. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ToleratedTverbergAsymptotics.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.toleratedTverbergNumber_sub_isLittleO

/-- info: 'TopComb.toleratedTverbergNumber_sub_isLittleO' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toleratedTverbergNumber_sub_isLittleO

-- Theorem 1.1, the upper bound.
#check TopComb.eventually_toleratedTverbergNumber_le

/-- info: 'TopComb.eventually_toleratedTverbergNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_toleratedTverbergNumber_le

-- Theorem 1.1, the lower bound.
#check TopComb.mul_add_one_le_toleratedTverbergNumber

/-- info: 'TopComb.mul_add_one_le_toleratedTverbergNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_add_one_le_toleratedTverbergNumber

-- The property in the definition of the number.
#check TopComb.toleratedTverbergNumber_le_iff

/-- info: 'TopComb.toleratedTverbergNumber_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toleratedTverbergNumber_le_iff

-- An upper bound for every tolerance.
#check TopComb.exists_toleratedTverbergNumber_le

/-- info: 'TopComb.exists_toleratedTverbergNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_toleratedTverbergNumber_le

-- Partitions of large sets with large tolerance.
#check TopComb.exists_forall_hasTolerantPartition

/-- info: 'TopComb.exists_forall_hasTolerantPartition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_hasTolerantPartition

-- Homogeneous sequences.
#check TopComb.exists_radonHomogeneous

/-- info: 'TopComb.exists_radonHomogeneous' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_radonHomogeneous

-- The tolerance of the alternating partition.
#check TopComb.IsRadonHomogeneous.exists_mem_convexHull

/-- info: 'TopComb.IsRadonHomogeneous.exists_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRadonHomogeneous.exists_mem_convexHull
