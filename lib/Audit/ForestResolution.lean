import TopComb.ForestResolution.Tower

/-! # The forest computation for poset towers -/

#check TopComb.ForestResolution.choose_edges
/-- info: 'TopComb.ForestResolution.choose_edges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.choose_edges

#check TopComb.ForestResolution.Forest.present
/-- info: 'TopComb.ForestResolution.Forest.present' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.present

#check TopComb.ForestResolution.Forest.spans_all
/-- info: 'TopComb.ForestResolution.Forest.spans_all' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.spans_all

#check TopComb.ForestResolution.Forest.full
/-- info: 'TopComb.ForestResolution.Forest.full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.full

#check TopComb.ForestResolution.Forest.size
/-- info: 'TopComb.ForestResolution.Forest.size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.size

#check TopComb.ForestResolution.Forest.solved
/-- info: 'TopComb.ForestResolution.Forest.solved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.solved

#check TopComb.ForestResolution.Forest.supported
/-- info: 'TopComb.ForestResolution.Forest.supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.supported

#check TopComb.ForestResolution.Forest.project_mem
/-- info: 'TopComb.ForestResolution.Forest.project_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.project_mem

#check TopComb.ForestResolution.Forest.active_cycle
/-- info: 'TopComb.ForestResolution.Forest.active_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.active_cycle

#check TopComb.ForestResolution.Forest.inherited_cycle
/-- info: 'TopComb.ForestResolution.Forest.inherited_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.inherited_cycle

#check TopComb.ForestResolution.Forest.all_cycles
/-- info: 'TopComb.ForestResolution.Forest.all_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.all_cycles

#check TopComb.ForestResolution.Forest.relRel_column
/-- info: 'TopComb.ForestResolution.Forest.relRel_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.relRel_column

#check TopComb.ForestResolution.Forest.exact_relRel
/-- info: 'TopComb.ForestResolution.Forest.exact_relRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.exact_relRel

#check TopComb.ForestResolution.Forest.reduce_cover
/-- info: 'TopComb.ForestResolution.Forest.reduce_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.reduce_cover

#check TopComb.ForestResolution.Forest.reduce_column
/-- info: 'TopComb.ForestResolution.Forest.reduce_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.reduce_column

#check TopComb.ForestResolution.Forest.retained
/-- info: 'TopComb.ForestResolution.Forest.retained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.retained

#check TopComb.ForestResolution.Forest.support_cycle
/-- info: 'TopComb.ForestResolution.Forest.support_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.support_cycle

#check TopComb.ForestResolution.Forest.chords_bound
/-- info: 'TopComb.ForestResolution.Forest.chords_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.chords_bound

#check TopComb.ForestResolution.Forest.relRel_bound
/-- info: 'TopComb.ForestResolution.Forest.relRel_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Forest.relRel_bound

#check TopComb.ForestResolution.generators_eq
/-- info: 'TopComb.ForestResolution.generators_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.generators_eq

#check TopComb.ForestResolution.simplex_bound
/-- info: 'TopComb.ForestResolution.simplex_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.simplex_bound

#check TopComb.ForestResolution.column_bounds
/-- info: 'TopComb.ForestResolution.column_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.column_bounds

#check TopComb.ForestResolution.tower_output
/-- info: 'TopComb.ForestResolution.tower_output' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.tower_output

#check TopComb.ForestResolution.reduced_minimal
/-- info: 'TopComb.ForestResolution.reduced_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.reduced_minimal

#check TopComb.ForestResolution.presentation_exists
/-- info: 'TopComb.ForestResolution.presentation_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.presentation_exists

#check TopComb.ForestResolution.Presentation.bounds
/-- info: 'TopComb.ForestResolution.Presentation.bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Presentation.bounds

#check TopComb.ForestResolution.Presentation.minimal_spec
/-- info: 'TopComb.ForestResolution.Presentation.minimal_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.Presentation.minimal_spec

#check TopComb.ForestResolution.piRep
/-- info: 'TopComb.ForestResolution.piRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.piRep

#check TopComb.ForestResolution.homologyIso
/-- info: 'TopComb.ForestResolution.homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.homologyIso

#check TopComb.ForestResolution.degree_basis
/-- info: 'TopComb.ForestResolution.degree_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.degree_basis

#check TopComb.ForestResolution.piRep_spec
/-- info: 'TopComb.ForestResolution.piRep_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.piRep_spec

#check TopComb.ForestResolution.towerIso
/-- info: 'TopComb.ForestResolution.towerIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.towerIso

#check TopComb.ForestResolution.tower_spec
/-- info: 'TopComb.ForestResolution.tower_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ForestResolution.tower_spec
