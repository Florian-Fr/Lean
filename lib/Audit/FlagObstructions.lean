import TopComb.FlagObstructions.Flag

/-! # Vertex decomposable graphs and obstructions to shellability

R. Woodroofe, arXiv:0810.0311. The checks cover the path and shedding arguments,
Theorems 1, 10 and 18, Corollaries 7 and 19, and Propositions 22–24.
-/

#check TopComb.FlagObstructions.Allowed.not_extendible
/-- info: 'TopComb.FlagObstructions.Allowed.not_extendible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Allowed.not_extendible

#check TopComb.FlagObstructions.Allowed.extension
/-- info: 'TopComb.FlagObstructions.Allowed.extension' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Allowed.extension

#check TopComb.FlagObstructions.Allowed.decomposable
/-- info: 'TopComb.FlagObstructions.Allowed.decomposable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Allowed.decomposable

#check TopComb.FlagObstructions.Decomposable.shellable
/-- info: 'TopComb.FlagObstructions.Decomposable.shellable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Decomposable.shellable

#check TopComb.FlagObstructions.Decomposable.layer_shellable
/-- info: 'TopComb.FlagObstructions.Decomposable.layer_shellable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Decomposable.layer_shellable

#check TopComb.FlagObstructions.Decomposable.sequential
/-- info: 'TopComb.FlagObstructions.Decomposable.sequential' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Decomposable.sequential

#check TopComb.FlagObstructions.Allowed.conclusions
/-- info: 'TopComb.FlagObstructions.Allowed.conclusions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Allowed.conclusions

#check TopComb.FlagObstructions.chordal_conclusions
/-- info: 'TopComb.FlagObstructions.chordal_conclusions' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.chordal_conclusions

#check TopComb.FlagObstructions.faceCount_odd
/-- info: 'TopComb.FlagObstructions.faceCount_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.faceCount_odd

#check TopComb.FlagObstructions.not_cm_odd
/-- info: 'TopComb.FlagObstructions.not_cm_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.not_cm_odd

#check TopComb.FlagObstructions.not_cm_cycle
/-- info: 'TopComb.FlagObstructions.not_cm_cycle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.not_cm_cycle

#check TopComb.FlagObstructions.cycle_iff
/-- info: 'TopComb.FlagObstructions.cycle_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.cycle_iff

#check TopComb.FlagObstructions.proper_allowed
/-- info: 'TopComb.FlagObstructions.proper_allowed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.proper_allowed

#check TopComb.FlagObstructions.obstruction_iff
/-- info: 'TopComb.FlagObstructions.obstruction_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.obstruction_iff

#check TopComb.FlagObstructions.eq_indPre_compl
/-- info: 'TopComb.FlagObstructions.eq_indPre_compl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.eq_indPre_compl

#check TopComb.FlagObstructions.flag_obstruction_iff
/-- info: 'TopComb.FlagObstructions.flag_obstruction_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.flag_obstruction_iff

#check TopComb.FlagObstructions.Sequential.independent_domination
/-- info: 'TopComb.FlagObstructions.Sequential.independent_domination' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.Sequential.independent_domination

#check TopComb.FlagObstructions.star_clique
/-- info: 'TopComb.FlagObstructions.star_clique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.star_clique

#check TopComb.FlagObstructions.split_clique
/-- info: 'TopComb.FlagObstructions.split_clique' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.split_clique

#check TopComb.FlagObstructions.sheds_twins
/-- info: 'TopComb.FlagObstructions.sheds_twins' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagObstructions.sheds_twins
