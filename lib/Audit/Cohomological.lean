import TopComb.Index.Cohomological

/-! Exact axiom guards for the canonical orbit-cover class and cohomological index API. -/

#check TopComb.cohomIndex
#check TopComb.coindex
#check TopComb.involutionClass

#check TopComb.cohomIndex_eq_bot_iff

/-- info: 'TopComb.cohomIndex_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomIndex_eq_bot_iff

#check TopComb.coindex_eq_bot_iff

/-- info: 'TopComb.coindex_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindex_eq_bot_iff

#check TopComb.cohomIndex_of_isEmpty

/-- info: 'TopComb.cohomIndex_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomIndex_of_isEmpty

#check TopComb.coindex_of_isEmpty

/-- info: 'TopComb.coindex_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindex_of_isEmpty

#check TopComb.CoindexGE.le_coindex

/-- info: 'TopComb.CoindexGE.le_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoindexGE.le_coindex

#check TopComb.le_coindex_iff

/-- info: 'TopComb.le_coindex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_coindex_iff

#check TopComb.cohomIndex_orbitCover

/-- info: 'TopComb.cohomIndex_orbitCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomIndex_orbitCover

#check TopComb.cohomIndex_le_iff_power

/-- info: 'TopComb.cohomIndex_le_iff_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomIndex_le_iff_power

#check TopComb.le_cohomIndex_iff_power

/-- info: 'TopComb.le_cohomIndex_iff_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_cohomIndex_iff_power

#check TopComb.CoindexGE.le_cohomIndex

/-- info: 'TopComb.CoindexGE.le_cohomIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoindexGE.le_cohomIndex

#check TopComb.IndexLE.cohomIndex_le

/-- info: 'TopComb.IndexLE.cohomIndex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexLE.cohomIndex_le

#check TopComb.coindex_le_cohomIndex

/-- info: 'TopComb.coindex_le_cohomIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindex_le_cohomIndex

#check TopComb.OddSphereMap.cohomIndex_lt

/-- info: 'TopComb.OddSphereMap.cohomIndex_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddSphereMap.cohomIndex_lt
