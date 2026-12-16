import TopComb.Convex.Unfolding

/-! # Axiom audit of the library: unfolding adjacent faces into the plane

Prints the results of `TopComb/Convex/Unfolding.lean` and checks that each of them depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/Unfolding.lean`. The file imports only the module
of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper the results first served ("[2508.19362, ...]"). -/

-- Unfolding a face along a common edge [2508.19362, Lemma 2.2].
#check TopComb.existsUnique_hingeEmbedding
/-- info: 'TopComb.existsUnique_hingeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_hingeEmbedding
#check TopComb.HingeEmbedding.symm
/-- info: 'TopComb.HingeEmbedding.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HingeEmbedding.symm

-- Frames: isometric embeddings of a set preserve frame coordinates [2508.19362, Lemma 2.2].
#check TopComb.Unfolding.isometry_coords
/-- info: 'TopComb.Unfolding.isometry_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Unfolding.isometry_coords
#check TopComb.Unfolding.isometry_expansion
/-- info: 'TopComb.Unfolding.isometry_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Unfolding.isometry_expansion

-- Isometric embeddings into strictly convex spaces and segments [2508.19362, Lemma 2.5].
#check TopComb.isometry_lineMap
/-- info: 'TopComb.isometry_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometry_lineMap
