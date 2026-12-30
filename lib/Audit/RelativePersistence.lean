import TopComb.RelativePersistence.Main

/-! # Computing Persistent Relative Homology -/

#check TopComb.RelativePersistence.exists_umatch
/-- info: 'TopComb.RelativePersistence.exists_umatch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.exists_umatch

#check TopComb.RelativePersistence.exists_matrix_umatch
/-- info: 'TopComb.RelativePersistence.exists_matrix_umatch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.exists_matrix_umatch

#check TopComb.RelativePersistence.MatrixUMatch.toLinear
/-- info: 'TopComb.RelativePersistence.MatrixUMatch.toLinear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.MatrixUMatch.toLinear

#check TopComb.RelativePersistence.basis_of_columns
/-- info: 'TopComb.RelativePersistence.basis_of_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.basis_of_columns

#check TopComb.RelativePersistence.UMatch.compatible
/-- info: 'TopComb.RelativePersistence.UMatch.compatible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.UMatch.compatible

#check TopComb.RelativePersistence.UMatch.disjoint
/-- info: 'TopComb.RelativePersistence.UMatch.disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.UMatch.disjoint

#check TopComb.RelativePersistence.UMatch.range_eq
/-- info: 'TopComb.RelativePersistence.UMatch.range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.UMatch.range_eq

#check TopComb.RelativePersistence.UMatch.ker_eq
/-- info: 'TopComb.RelativePersistence.UMatch.ker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.UMatch.ker_eq

#check TopComb.RelativePersistence.UMatch.exists_perm
/-- info: 'TopComb.RelativePersistence.UMatch.exists_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.UMatch.exists_perm

#check TopComb.RelativePersistence.FilteredQuotient.Adapted.coordinates_bijective
/-- info: 'TopComb.RelativePersistence.FilteredQuotient.Adapted.coordinates_bijective'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FilteredQuotient.Adapted.coordinates_bijective

#check TopComb.RelativePersistence.FilteredQuotient.Adapted.decomposition
/-- info: 'TopComb.RelativePersistence.FilteredQuotient.Adapted.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FilteredQuotient.Adapted.decomposition

#check TopComb.RelativePersistence.FilteredQuotient.Adapted.basis_apply
/-- info: 'TopComb.RelativePersistence.FilteredQuotient.Adapted.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FilteredQuotient.Adapted.basis_apply

#check TopComb.RelativePersistence.entry_le_iff
/-- info: 'TopComb.RelativePersistence.entry_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.entry_le_iff

#check TopComb.RelativePersistence.chains_entry
/-- info: 'TopComb.RelativePersistence.chains_entry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.chains_entry

#check TopComb.RelativePersistence.Pair.ofFiltrations
/-- info: 'TopComb.RelativePersistence.Pair.ofFiltrations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Pair.ofFiltrations

#check TopComb.RelativePersistence.Pair.boundaries_le_cycles
/-- info: 'TopComb.RelativePersistence.Pair.boundaries_le_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Pair.boundaries_le_cycles

#check TopComb.RelativePersistence.exists_firstStage
/-- info: 'TopComb.RelativePersistence.exists_firstStage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.exists_firstStage

#check TopComb.RelativePersistence.FirstStage.cycles_eq
/-- info: 'TopComb.RelativePersistence.FirstStage.cycles_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.cycles_eq

#check TopComb.RelativePersistence.FirstStage.boundaries_eq
/-- info: 'TopComb.RelativePersistence.FirstStage.boundaries_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.boundaries_eq

#check TopComb.RelativePersistence.FirstStage.birth_of_pivot
/-- info: 'TopComb.RelativePersistence.FirstStage.birth_of_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.birth_of_pivot

#check TopComb.RelativePersistence.FirstStage.birth_of_zero
/-- info: 'TopComb.RelativePersistence.FirstStage.birth_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.birth_of_zero

#check TopComb.RelativePersistence.FirstStage.death_of_pivot
/-- info: 'TopComb.RelativePersistence.FirstStage.death_of_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.death_of_pivot

#check TopComb.RelativePersistence.FirstStage.death_of_zero
/-- info: 'TopComb.RelativePersistence.FirstStage.death_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.death_of_zero

#check TopComb.RelativePersistence.FirstStage.birth_isLeast
/-- info: 'TopComb.RelativePersistence.FirstStage.birth_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.birth_isLeast

#check TopComb.RelativePersistence.FirstStage.death_isLeast
/-- info: 'TopComb.RelativePersistence.FirstStage.death_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.FirstStage.death_isLeast

#check TopComb.RelativePersistence.exists_reduction
/-- info: 'TopComb.RelativePersistence.exists_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.exists_reduction

#check TopComb.RelativePersistence.Reduction.pivot_iff
/-- info: 'TopComb.RelativePersistence.Reduction.pivot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.pivot_iff

#check TopComb.RelativePersistence.Reduction.boundaries_eq
/-- info: 'TopComb.RelativePersistence.Reduction.boundaries_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.boundaries_eq

#check TopComb.RelativePersistence.Reduction.cycles_eq
/-- info: 'TopComb.RelativePersistence.Reduction.cycles_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.cycles_eq

#check TopComb.RelativePersistence.Reduction.boundaries_initial
/-- info: 'TopComb.RelativePersistence.Reduction.boundaries_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.boundaries_initial

#check TopComb.RelativePersistence.Reduction.cycles_initial
/-- info: 'TopComb.RelativePersistence.Reduction.cycles_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.cycles_initial

#check TopComb.RelativePersistence.Reduction.boundary_time
/-- info: 'TopComb.RelativePersistence.Reduction.boundary_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.boundary_time

#check TopComb.RelativePersistence.Reduction.cycle_time
/-- info: 'TopComb.RelativePersistence.Reduction.cycle_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.cycle_time

#check TopComb.RelativePersistence.Reduction.birth_isLeast
/-- info: 'TopComb.RelativePersistence.Reduction.birth_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.birth_isLeast

#check TopComb.RelativePersistence.Reduction.death_isLeast
/-- info: 'TopComb.RelativePersistence.Reduction.death_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.death_isLeast

#check TopComb.RelativePersistence.Reduction.birth_le_death
/-- info: 'TopComb.RelativePersistence.Reduction.birth_le_death' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.birth_le_death

#check TopComb.RelativePersistence.Reduction.adapted
/-- info: 'TopComb.RelativePersistence.Reduction.adapted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.adapted

#check TopComb.RelativePersistence.Reduction.essential
/-- info: 'TopComb.RelativePersistence.Reduction.essential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.essential

#check TopComb.RelativePersistence.Reduction.barcode_nonempty
/-- info: 'TopComb.RelativePersistence.Reduction.barcode_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.barcode_nonempty

#check TopComb.RelativePersistence.Reduction.decomposition
/-- info: 'TopComb.RelativePersistence.Reduction.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.decomposition

#check TopComb.RelativePersistence.Reduction.decomposition_basis
/-- info: 'TopComb.RelativePersistence.Reduction.decomposition_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.decomposition_basis

#check TopComb.RelativePersistence.Reduction.rank
/-- info: 'TopComb.RelativePersistence.Reduction.rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.rank

#check TopComb.RelativePersistence.Reduction.barcode_equiv
/-- info: 'TopComb.RelativePersistence.Reduction.barcode_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.Reduction.barcode_equiv

#check TopComb.RelativePersistence.exists_barcode
/-- info: 'TopComb.RelativePersistence.exists_barcode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativePersistence.exists_barcode
