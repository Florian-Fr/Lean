module

import TopComb.TransformationGroups.HomeomorphismGroupInversion

/-! The homeomorphism group of a locally compact, locally connected Hausdorff space as a topological
group in the compact-open topology, and a locally compact space for which the inversion of
homeomorphisms is not continuous. Each `#print axioms` is guarded to list only standard axioms. -/

#check @TopComb.CompactOpenHomeo.topology_eq_generateFrom
/--
info: 'TopComb.CompactOpenHomeo.topology_eq_generateFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.topology_eq_generateFrom

#check @TopComb.CompactOpenHomeo.topology_eq
/--
info: 'TopComb.CompactOpenHomeo.topology_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.topology_eq

#check @TopComb.CompactOpenHomeo.isOpen_setOfPred_mapsTo
/--
info: 'TopComb.CompactOpenHomeo.isOpen_setOfPred_mapsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.isOpen_setOfPred_mapsTo

#check @TopComb.CompactOpenHomeo.exists_mem_nhds_eventually_mapsTo_inv
/--
info: 'TopComb.CompactOpenHomeo.exists_mem_nhds_eventually_mapsTo_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.exists_mem_nhds_eventually_mapsTo_inv

#check @TopComb.CompactOpenHomeo.continuous_inv_of_locallyConnected
/--
info: 'TopComb.CompactOpenHomeo.continuous_inv_of_locallyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_inv_of_locallyConnected

#check @TopComb.CompactOpenHomeo.isTopologicalGroup_of_locallyConnected
/--
info: 'TopComb.CompactOpenHomeo.isTopologicalGroup_of_locallyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.isTopologicalGroup_of_locallyConnected

#check @TopComb.CompactOpenHomeo.smul_def
/--
info: 'TopComb.CompactOpenHomeo.smul_def' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.smul_def

#check @TopComb.CompactOpenHomeo.continuous_monoidHom_iff
/--
info: 'TopComb.CompactOpenHomeo.continuous_monoidHom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactOpenHomeo.continuous_monoidHom_iff

#check @TopComb.isTopologicalGroup_homeomorph_of_locallyConnected
/--
info: 'TopComb.isTopologicalGroup_homeomorph_of_locallyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicalGroup_homeomorph_of_locallyConnected

#check @TopComb.SequenceSum.continuous_of_tendsto
/--
info: 'TopComb.SequenceSum.continuous_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequenceSum.continuous_of_tendsto

#check @TopComb.SequenceSum.eventually_nhds_infty
/--
info: 'TopComb.SequenceSum.eventually_nhds_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequenceSum.eventually_nhds_infty

#check @TopComb.sequenceShiftEquiv_inl
/--
info: 'TopComb.sequenceShiftEquiv_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequenceShiftEquiv_inl

#check @TopComb.sequenceShiftEquiv_symm_self
/--
info: 'TopComb.sequenceShiftEquiv_symm_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequenceShiftEquiv_symm_self

#check @TopComb.sequenceShift
/--
info: 'TopComb.sequenceShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sequenceShift

#check @TopComb.tendsto_sequenceShift
/--
info: 'TopComb.tendsto_sequenceShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_sequenceShift

#check @TopComb.not_continuous_inv_compactOpenHomeo
/--
info: 'TopComb.not_continuous_inv_compactOpenHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_continuous_inv_compactOpenHomeo

#check @TopComb.not_isTopologicalGroup_compactOpenHomeo
/--
info: 'TopComb.not_isTopologicalGroup_compactOpenHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isTopologicalGroup_compactOpenHomeo
