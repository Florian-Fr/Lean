import TopComb.PersistentVolume.Barcode
import TopComb.PersistentVolume.LinearProgram

/-!
# Axiom audit for persistent volumes

Interval decompositions, persistent volumes, replacement of cycles and optimization in
Section 4 of arXiv:1712.05103.
-/

#check TopComb.PersistentVolume.exists_basis_mkQ_of_isTop
/--
info: 'TopComb.PersistentVolume.exists_basis_mkQ_of_isTop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.exists_basis_mkQ_of_isTop

#check TopComb.PersistentVolume.Filtration.range_active
/--
info: 'TopComb.PersistentVolume.Filtration.range_active'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.range_active

#check TopComb.PersistentVolume.Filtration.IsPersistenceCycle.mem_boundaries_iff
/--
info: 'TopComb.PersistentVolume.Filtration.IsPersistenceCycle.mem_boundaries_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.IsPersistenceCycle.mem_boundaries_iff

#check TopComb.PersistentVolume.Filtration.IsPersistenceCycle.birth_decomposition
/--
info: 'TopComb.PersistentVolume.Filtration.IsPersistenceCycle.birth_decomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.IsPersistenceCycle.birth_decomposition

#check TopComb.PersistentVolume.Filtration.Paired.death_decomposition
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.death_decomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.death_decomposition

#check TopComb.PersistentVolume.Filtration.isPersistenceBasis_of_forall
/--
info: 'TopComb.PersistentVolume.Filtration.isPersistenceBasis_of_forall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.isPersistenceBasis_of_forall

#check TopComb.PersistentVolume.Filtration.exists_persistenceBasis
/--
info: 'TopComb.PersistentVolume.Filtration.exists_persistenceBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.exists_persistenceBasis

#check TopComb.PersistentVolume.Filtration.IsPersistenceBasis.exists_decomposition
/--
info: 'TopComb.PersistentVolume.Filtration.IsPersistenceBasis.exists_decomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.IsPersistenceBasis.exists_decomposition

#check TopComb.PersistentVolume.Filtration.nonempty_intervalDecomposition
/--
info: 'TopComb.PersistentVolume.Filtration.nonempty_intervalDecomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.nonempty_intervalDecomposition

#check TopComb.PersistentVolume.Filtration.finite_bar_iff
/--
info: 'TopComb.PersistentVolume.Filtration.finite_bar_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.finite_bar_iff

#check TopComb.PersistentVolume.Filtration.Paired.exists_volume
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.exists_volume'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.exists_volume

#check TopComb.PersistentVolume.Filtration.exists_volume_of_finite_bar
/--
info: 'TopComb.PersistentVolume.Filtration.exists_volume_of_finite_bar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.exists_volume_of_finite_bar

#check TopComb.PersistentVolume.Filtration.IsVolume.isPersistenceCycle
/--
info: 'TopComb.PersistentVolume.Filtration.IsVolume.isPersistenceCycle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.IsVolume.isPersistenceCycle

#check TopComb.PersistentVolume.Filtration.IsPersistenceBasis.replace
/--
info: 'TopComb.PersistentVolume.Filtration.IsPersistenceBasis.replace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.IsPersistenceBasis.replace

#check TopComb.PersistentVolume.Filtration.Paired.exists_optimalVolume
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.exists_optimalVolume'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.exists_optimalVolume

#check TopComb.PersistentVolume.Filtration.exists_optimalPersistenceBasis
/--
info: 'TopComb.PersistentVolume.Filtration.exists_optimalPersistenceBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.exists_optimalPersistenceBasis

#check TopComb.PersistentVolume.Filtration.Paired.birth_coeff_eq
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.birth_coeff_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.birth_coeff_eq

#check TopComb.PersistentVolume.Filtration.Paired.isVolume_iff
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.isVolume_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.isVolume_iff

#check TopComb.PersistentVolume.Filtration.Paired.equations_iff_isVolume
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.equations_iff_isVolume'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.equations_iff_isVolume

#check TopComb.PersistentVolume.OneNorm.mem_primal_iff
/--
info: 'TopComb.PersistentVolume.OneNorm.mem_primal_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.OneNorm.mem_primal_iff

#check TopComb.PersistentVolume.OneNorm.exists_certificate
/--
info: 'TopComb.PersistentVolume.OneNorm.exists_certificate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.OneNorm.exists_certificate

#check TopComb.PersistentVolume.Filtration.Paired.minimal_of_certificate
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.minimal_of_certificate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.minimal_of_certificate

#check TopComb.PersistentVolume.Filtration.Paired.exists_oneNorm_minimum
/--
info: 'TopComb.PersistentVolume.Filtration.Paired.exists_oneNorm_minimum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistentVolume.Filtration.Paired.exists_oneNorm_minimum
