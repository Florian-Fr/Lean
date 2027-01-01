import TopComb.TverbergGraphs.SmallComponents

/-! Tverberg graphs for affine and for continuous maps, and the connectivity of complexes of partial
proper list colorings, after *Tverberg graphs beyond prime powers* (arXiv:2611.41670): public
statements and their transitive axioms. No statement has a cited theorem as a hypothesis. -/

#check TopComb.TverbergGraphs.link_listColoringComplex
/--
info: 'TopComb.TverbergGraphs.link_listColoringComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.link_listColoringComplex

#check TopComb.TverbergGraphs.fullSub_coloringComplex
/--
info: 'TopComb.TverbergGraphs.fullSub_coloringComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.fullSub_coloringComplex

#check TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_of_erase_of_link

#check TopComb.TverbergGraphs.isAcyclicBelow_erase
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_erase

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_disjoint
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_disjoint

#check TopComb.TverbergGraphs.exists_tverbergFace_forall_mem
/--
info: 'TopComb.TverbergGraphs.exists_tverbergFace_forall_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_tverbergFace_forall_mem

#check TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq
/--
info: 'TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_subgroup_card_orbit_eq

#check TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower
/--
info: 'TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_card_orbit_le_largestPrimePower

#check TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex
/--
info: 'TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex

#check TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex_of_continuousOn
/--
info: 'TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex_of_continuousOn'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.exists_isTverbergFace_mem_coloringComplex_of_continuousOn

#check TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isAcyclicBelow
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isAcyclicBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isAcyclicBelow

#check TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isAcyclicBelow
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isAcyclicBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isAcyclicBelow

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_cones

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_chain

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_partition

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_starGraph

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficit

#check TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard
/--
info: 'TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard

#check TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isPrimePow

#check TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_graphDeficit

#check TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_graphDeficit

#check TopComb.TverbergGraphs.graphDeficit_eq_zero
/--
info: 'TopComb.TverbergGraphs.graphDeficit_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.graphDeficit_eq_zero

#check TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent

#check TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent
/--
info: 'TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent
