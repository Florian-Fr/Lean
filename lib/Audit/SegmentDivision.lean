import TopComb.SegmentDivision.Characterization
import TopComb.SegmentDivision.DroppedParts
import TopComb.SegmentDivision.FreeActionOdd

/-! # Axiom audit of the library: envy-free divisions of a segment and mapping degree

 The main theorems of S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*,
arXiv:1907.11183. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SegmentDivision.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Corollary 3.1
#check TopComb.SegmentDivision.exists_perm_forall_mem_or_exists_eq_zero

/-- info: 'TopComb.SegmentDivision.exists_perm_forall_mem_or_exists_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_perm_forall_mem_or_exists_eq_zero

-- Theorem 3.3 for maps
#check TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isBoundaryEquivariantOn

/-- info: 'TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isBoundaryEquivariantOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isBoundaryEquivariantOn

-- Theorem 3.3, one family of sets
#check TopComb.SegmentDivision.exists_forall_mem_of_isBoundaryEquivariantPreference

/-- info: 'TopComb.SegmentDivision.exists_forall_mem_of_isBoundaryEquivariantPreference'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_forall_mem_of_isBoundaryEquivariantPreference

-- Theorem 3.3, several persons
#check TopComb.SegmentDivision.hasEnvyFreeDivision_of_isBoundaryEquivariantPreference

/-- info: 'TopComb.SegmentDivision.hasEnvyFreeDivision_of_isBoundaryEquivariantPreference'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.hasEnvyFreeDivision_of_isBoundaryEquivariantPreference

-- Theorem 4.1
#check TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isPseudoEquivariantOn

/-- info: 'TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isPseudoEquivariantOn'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isPseudoEquivariantOn

-- Envy-free division for prime powers
#check TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow

/-- info: 'TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow

-- Theorem 4.3
#check TopComb.SegmentDivision.exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map

/-- info: 'TopComb.SegmentDivision.exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map

-- Preferences without an envy-free division
#check TopComb.SegmentDivision.exists_isSegmentPreference_not_hasEnvyFreeDivision

/-- info: 'TopComb.SegmentDivision.exists_isSegmentPreference_not_hasEnvyFreeDivision'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_isSegmentPreference_not_hasEnvyFreeDivision

-- The characterization
#check TopComb.SegmentDivision.forall_hasEnvyFreeDivision_iff_isPrimePow

/-- info: 'TopComb.SegmentDivision.forall_hasEnvyFreeDivision_iff_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.forall_hasEnvyFreeDivision_iff_isPrimePow

-- Theorem 4.2
#check TopComb.SegmentDivision.exists_nullhomotopic_equivariant_simplexBoundary_map

/-- info: 'TopComb.SegmentDivision.exists_nullhomotopic_equivariant_simplexBoundary_map'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_nullhomotopic_equivariant_simplexBoundary_map

-- Equivariant preferences without an envy-free division
#check TopComb.SegmentDivision.exists_isBoundaryEquivariantPreference_not_hasEnvyFreeDivision

/-- info: 'TopComb.SegmentDivision.exists_isBoundaryEquivariantPreference_not_hasEnvyFreeDivision'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_isBoundaryEquivariantPreference_not_hasEnvyFreeDivision

-- Theorem 5.1
#check TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd

/-- info: 'TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd

-- Lemma 5.2
#check TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero

/-- info: 'TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero

-- Lemma 5.2 for spaces with a null-homotopic self-map
#check TopComb.exists_equivariant_map_of_free_of_nullhomotopic

/-- info: 'TopComb.exists_equivariant_map_of_free_of_nullhomotopic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_map_of_free_of_nullhomotopic

-- Degree of the push map
#check TopComb.PushData.IsAdmissible.sphereDegree_sphereMap

/-- info: 'TopComb.PushData.IsAdmissible.sphereDegree_sphereMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PushData.IsAdmissible.sphereDegree_sphereMap
