import TopComb.TverbergGraphs.BlockGraphsEndBlocks

/-! Graphs whose blocks are chordal graphs or cycles (Section 1 and Step 3 of the proof of Theorem
3.3 of arXiv:2611.41670): public statements and their transitive axioms. No statement has a cited
theorem as a hypothesis. -/

#check TopComb.TverbergGraphs.HasNoCutVertex
/--
info: 'TopComb.TverbergGraphs.HasNoCutVertex'
depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.HasNoCutVertex

#check TopComb.TverbergGraphs.IsBlock
/--
info: 'TopComb.TverbergGraphs.IsBlock'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsBlock

#check TopComb.TverbergGraphs.IsBlockChordalOrCycle
/--
info: 'TopComb.TverbergGraphs.IsBlockChordalOrCycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsBlockChordalOrCycle

#check TopComb.TverbergGraphs.OnLongInducedCycle
/--
info: 'TopComb.TverbergGraphs.OnLongInducedCycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.OnLongInducedCycle

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_iff
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_iff

#check TopComb.TverbergGraphs.OnLongInducedCycle.map
/--
info: 'TopComb.TverbergGraphs.OnLongInducedCycle.map'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.OnLongInducedCycle.map

#check TopComb.TverbergGraphs.IsBlockChordalOrCycle.isChordal_or_isCycle
/--
info: 'TopComb.TverbergGraphs.IsBlockChordalOrCycle.isChordal_or_isCycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsBlockChordalOrCycle.isChordal_or_isCycle

#check TopComb.TverbergGraphs.IsBlockChordalOrCycle.of_embedding
/--
info: 'TopComb.TverbergGraphs.IsBlockChordalOrCycle.of_embedding'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsBlockChordalOrCycle.of_embedding

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_of_components
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_of_components'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_of_components

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_of_union
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_of_union'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_of_union

#check TopComb.TverbergGraphs.isChordal_iff_exists_chord
/--
info: 'TopComb.TverbergGraphs.isChordal_iff_exists_chord'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isChordal_iff_exists_chord

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isChordal
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isChordal'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isChordal

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isCycle
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isCycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isCycle

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isAcyclic
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isAcyclic'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_of_isAcyclic

#check TopComb.TverbergGraphs.not_onLongInducedCycle_of_isAcyclic
/--
info: 'TopComb.TverbergGraphs.not_onLongInducedCycle_of_isAcyclic'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.not_onLongInducedCycle_of_isAcyclic

#check TopComb.TverbergGraphs.isBlockChordalOrCycle_top
/--
info: 'TopComb.TverbergGraphs.isBlockChordalOrCycle_top'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isBlockChordalOrCycle_top

#check TopComb.TverbergGraphs.exists_simplicial_or_cycle_vertex_of_finset
/--
info: 'TopComb.TverbergGraphs.exists_simplicial_or_cycle_vertex_of_finset'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_simplicial_or_cycle_vertex_of_finset

#check TopComb.TverbergGraphs.IsBlockChordalOrCycle.exists_simplicial_or_cycle_vertex
/--
info: 'TopComb.TverbergGraphs.IsBlockChordalOrCycle.exists_simplicial_or_cycle_vertex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.IsBlockChordalOrCycle.exists_simplicial_or_cycle_vertex
