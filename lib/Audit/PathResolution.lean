import TopComb.PathResolution.Resolution

/-! # Axiom audit for path resolutions of bifiltered chain complexes -/

#check TopComb.PathResolution.ChainMap.component_boundary
/-- info: 'TopComb.PathResolution.ChainMap.component_boundary'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.ChainMap.component_boundary

#check TopComb.PathResolution.ChainMap.isIso_onHomology
/-- info: 'TopComb.PathResolution.ChainMap.isIso_onHomology'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.ChainMap.isIso_onHomology

#check TopComb.PathResolution.Staircase.minimal_iff
/-- info: 'TopComb.PathResolution.Staircase.minimal_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.minimal_iff

#check TopComb.PathResolution.Staircase.path_eq_sum
/-- info: 'TopComb.PathResolution.Staircase.path_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.path_eq_sum

#check TopComb.PathResolution.Staircase.path_unique
/-- info: 'TopComb.PathResolution.Staircase.path_unique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.path_unique

#check TopComb.PathResolution.Staircase.existsUnique_path
/-- info: 'TopComb.PathResolution.Staircase.existsUnique_path'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.existsUnique_path

#check TopComb.PathResolution.Staircase.path_mem
/-- info: 'TopComb.PathResolution.Staircase.path_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.path_mem

#check TopComb.PathResolution.Staircase.exact_row
/-- info: 'TopComb.PathResolution.Staircase.exact_row'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Staircase.exact_row

#check TopComb.PathResolution.Bifiltration.cellDecomposition
/-- info: 'TopComb.PathResolution.Bifiltration.cellDecomposition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.cellDecomposition

#check TopComb.PathResolution.Bifiltration.select
/-- info: 'TopComb.PathResolution.Bifiltration.select'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.select

#check TopComb.PathResolution.Bifiltration.Selection.first_unit
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.first_unit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.first_unit

#check TopComb.PathResolution.Bifiltration.Selection.correction_unit
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.correction_unit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.correction_unit

#check TopComb.PathResolution.Bifiltration.Selection.correction_eq_of_pairs
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.correction_eq_of_pairs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.correction_eq_of_pairs

#check TopComb.PathResolution.Bifiltration.Selection.incidence_first
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.incidence_first'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.incidence_first

#check TopComb.PathResolution.Bifiltration.Selection.incidence_correction
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.incidence_correction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.incidence_correction

#check TopComb.PathResolution.Bifiltration.Selection.correction_incidence
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.correction_incidence'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.correction_incidence

#check TopComb.PathResolution.Bifiltration.Selection.correction_zeroth
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.correction_zeroth'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.correction_zeroth

#check TopComb.PathResolution.Bifiltration.Selection.differential_square
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.differential_square'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.differential_square

#check TopComb.PathResolution.Bifiltration.Selection.negative
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.negative'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.negative

#check TopComb.PathResolution.Bifiltration.Selection.degree_zero
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.degree_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.degree_zero

#check TopComb.PathResolution.Bifiltration.Selection.decomposition
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.decomposition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.decomposition

#check TopComb.PathResolution.Bifiltration.Selection.simultaneous_lift
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.simultaneous_lift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.simultaneous_lift

#check TopComb.PathResolution.Bifiltration.Selection.liftsCycles
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.liftsCycles'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.liftsCycles

#check TopComb.PathResolution.Bifiltration.Selection.free_resolution
/-- info: 'TopComb.PathResolution.Bifiltration.Selection.free_resolution'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.Selection.free_resolution

#check TopComb.PathResolution.Bifiltration.path_free_resolution
/-- info: 'TopComb.PathResolution.Bifiltration.path_free_resolution'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PathResolution.Bifiltration.path_free_resolution
