import KushkuleyBalanov.Chapter3.InvariantFoliationCompact

/-! # Chapter 3: audit of Remark 3.4, Lemma 3.6 and Lemma A for compact Lie groups -/

-- KushkuleyBalanov.Chapter3.InvariantFoliationCompact

#check KushkuleyBalanov.invariantFoliation_of_isFoliatedTube
/--
info: 'KushkuleyBalanov.invariantFoliation_of_isFoliatedTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.invariantFoliation_of_isFoliatedTube

#check KushkuleyBalanov.remark_3_4_orbit_types
/--
info: 'KushkuleyBalanov.remark_3_4_orbit_types' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_4_orbit_types

#check KushkuleyBalanov.remark_3_4_lemma_3_6
/--
info: 'KushkuleyBalanov.remark_3_4_lemma_3_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_4_lemma_3_6

#check KushkuleyBalanov.remark_3_4_lemma_A
/--
info: 'KushkuleyBalanov.remark_3_4_lemma_A' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_4_lemma_A

#check KushkuleyBalanov.remark_3_4_projection
/--
info: 'KushkuleyBalanov.remark_3_4_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_4_projection

#check KushkuleyBalanov.remark_3_4_finite
/--
info: 'KushkuleyBalanov.remark_3_4_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KushkuleyBalanov.remark_3_4_finite

/-! The orbit space of a connected manifold is connected, so that the results apply to it. -/

example {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] [ConnectedSpace M] :
    PreconnectedSpace (MulAction.orbitRel.Quotient G M) := inferInstance
