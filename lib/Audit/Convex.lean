import TopComb.Convex.Kirchberger
import TopComb.LinAlg.PerlesSigron
import TopComb.Por.Generic
import TopComb.Por.LevelGreedy
import TopComb.Por.LevelPair
import TopComb.Por.Main
import TopComb.Por.Occurs
import TopComb.Por.PLines
import TopComb.Por.Ramsey
import TopComb.Por.Stretch
import TopComb.Por.StretchedBridge
import TopComb.Por.StretchedColorful
import TopComb.Por.StretchedConverse
import TopComb.Por.StretchedSeq
import TopComb.Por.StretchedTuples
import TopComb.Por.Theorem
import TopComb.Por.Tverberg
import TopComb.Por.Universal
import TopComb.Convex.MomentCurve
import TopComb.LinAlg.StrongGenPosFaces
import TopComb.Convex.StrongGeneralPosition

/-! # Axiom audit of the library: convex geometry and linear algebra

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Convex.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- Perles–Sigron: strong general position exists (= PerlesSigronStatement), proved.
#check TopComb.exists_strongGenPos

/-- info: 'TopComb.exists_strongGenPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_strongGenPos

-- The limiting argument: occurring partitions form a closed set.
#check TopComb.isClosed_occurs

/-- info: 'TopComb.isClosed_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_occurs

-- Sanity check: PorStatement holds for r = 1.
#check TopComb.porInput_one

/-- info: 'TopComb.porInput_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.porInput_one

-- Pór's theorem, occurrence direction (= PorStatement), proved for all r, d.
#check TopComb.exists_dense_occurs_of_colorful

/-- info: 'TopComb.exists_dense_occurs_of_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_dense_occurs_of_colorful

-- Pór: colourful colourings occur in every long sequence in general position.
#check TopComb.occurs_of_generic

/-- info: 'TopComb.occurs_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.occurs_of_generic

-- Pór's theorem (Theorem 1.6 of arXiv:1805.07197), first half: colorful partitions occur in
-- every long enough generic sequence.
#check TopComb.por_occurs

/-- info: 'TopComb.por_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.por_occurs

-- Pór's theorem, second half: other partitions fail to occur in arbitrarily long generic
-- sequences.
#check TopComb.por_not_occurs

/-- info: 'TopComb.por_not_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.por_not_occurs

-- Pór's theorem, both halves as an equivalence.
#check TopComb.por_iff

/-- info: 'TopComb.por_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.por_iff

-- Pór: colourful colourings of q-ordered sequences are Tverberg partitions.
#check TopComb.tverberg_of_ordQ

/-- info: 'TopComb.tverberg_of_ordQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tverberg_of_ordQ

-- Pór, Thm 1.3: universality of stretched sequences.
#check TopComb.universal

/-- info: 'TopComb.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.universal

-- Pór, Lemma 3.2: one stretching stage.
#check TopComb.stage

/-- info: 'TopComb.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.stage

-- Pór, Lemma 2.1: linear functions along q-ordered sequences.
#check TopComb.plines

/-- info: 'TopComb.plines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plines

-- Finite Ramsey theorem for hypergraphs.
#check TopComb.ramsey_fin

/-- info: 'TopComb.ramsey_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ramsey_fin

-- Sequences in general position are dense.
#check TopComb.dense_generic

/-- info: 'TopComb.dense_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.dense_generic

-- The stretched moment curve is in general position.
#check TopComb.affineIndependent_stretchedPts

/-- info: 'TopComb.affineIndependent_stretchedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.affineIndependent_stretchedPts

-- Common points of the class hulls as weights with equal class sums.
#check TopComb.exists_mem_convexHull_iff

/-- info: 'TopComb.exists_mem_convexHull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_convexHull_iff

-- Stretched moment curve: the leading term fixes the sign of a Cramer coordinate.
#check TopComb.StretchedTverberg.sign_cramer

/-- info: 'TopComb.StretchedTverberg.sign_cramer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.StretchedTverberg.sign_cramer

-- Colorful partitions occur in the stretched moment curve (every r).
#check TopComb.occurs_stretchedPts_of_colorful

/-- info: 'TopComb.occurs_stretchedPts_of_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.occurs_stretchedPts_of_colorful

-- Level assignments: the greedy assignment is a level assignment.
#check TopComb.LevelGreedy.valid_glv

/-- info: 'TopComb.LevelGreedy.valid_glv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.LevelGreedy.valid_glv

-- Level assignments: the greedy assignment has the largest weight.
#check TopComb.LevelGreedy.weight_le_glv

/-- info: 'TopComb.LevelGreedy.weight_le_glv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.LevelGreedy.weight_le_glv

-- Level assignments: a non-colorful coloring has a pair with equal greedy patterns.
#check TopComb.LevelGreedy.exists_pair

/-- info: 'TopComb.LevelGreedy.exists_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.LevelGreedy.exists_pair

-- Level assignments: equal greedy patterns give assignments related by the exchange.
#check TopComb.LevelGreedy.glv_pair

/-- info: 'TopComb.LevelGreedy.glv_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.LevelGreedy.glv_pair

-- Stretched moment curve: Cramer coordinates of a proper coloring are nonzero.
#check TopComb.StretchedTverberg.cramer_ne_zero

/-- info: 'TopComb.StretchedTverberg.cramer_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.StretchedTverberg.cramer_ne_zero

-- Stretched moment curve: a proper non-colorful coloring has Cramer coordinates of opposite signs.
#check TopComb.StretchedTverberg.exists_cramer_mul_neg

/-- info: 'TopComb.StretchedTverberg.exists_cramer_mul_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.StretchedTverberg.exists_cramer_mul_neg

-- Stretched moment curve: a proper coloring with a nonnegative Tverberg relation is colorful.
#check TopComb.StretchedTverberg.colorful_of_relation

/-- info: 'TopComb.StretchedTverberg.colorful_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.StretchedTverberg.colorful_of_relation

-- Only colorful partitions are Tverberg partitions of the stretched moment curve.
#check TopComb.colorful_of_occurs_stretchedPts

/-- info: 'TopComb.colorful_of_occurs_stretchedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.colorful_of_occurs_stretchedPts

-- Fewer than (r-1)(d+1)+1 points of the stretched moment curve are never Tverberg.
#check TopComb.not_occurs_stretchedPts_of_lt

/-- info: 'TopComb.not_occurs_stretchedPts_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_occurs_stretchedPts_of_lt

-- [1710.09434, Lemma 3.2] Tverberg partitions of the stretched moment curve = colorful partitions.
#check TopComb.occurs_stretchedPts_iff

/-- info: 'TopComb.occurs_stretchedPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.occurs_stretchedPts_iff

-- [2205.04776, Prop. 9] Multipartite Kirchberger: a Tverberg r-tuple has one with at most (r-1)(dim+1)+1 points.
#check TopComb.exists_isTverbergTuple_card_le

/-- info: 'TopComb.exists_isTverbergTuple_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isTverbergTuple_card_le

-- Stretched moment curve: Tverberg r-tuples have at least (r-1)(d+1)+1 points.
#check TopComb.card_le_of_isTverbergTuple_stretchedPts

/-- info: 'TopComb.card_le_of_isTverbergTuple_stretchedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_le_of_isTverbergTuple_stretchedPts

-- [2205.04776, Lemma 13] Tverberg tuples of the stretched moment curve contain colorful tuples.
#check TopComb.isTverbergTuple_stretchedPts_iff

/-- info: 'TopComb.isTverbergTuple_stretchedPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isTverbergTuple_stretchedPts_iff

-- [2205.04776, Lemma 13] Minimal Tverberg tuples of the stretched moment curve = colorful tuples.
#check TopComb.isColorfulTuple_iff_minimal

/-- info: 'TopComb.isColorfulTuple_iff_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isColorfulTuple_iff_minimal

-- Codimension count for strong general position [1607.01003, after Cor. 4.7].
#check TopComb.affMap_mem_affineSpan_of_mem_face

/--
info: 'TopComb.affMap_mem_affineSpan_of_mem_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affMap_mem_affineSpan_of_mem_face

#check TopComb.StrongGenPos.not_imagesMeet_affMap

/--
info: 'TopComb.StrongGenPos.not_imagesMeet_affMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StrongGenPos.not_imagesMeet_affMap

#check TopComb.exists_affMap_not_imagesMeet

/--
info: 'TopComb.exists_affMap_not_imagesMeet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_affMap_not_imagesMeet

-- Alternating subsets on the moment curve [1607.01003, Lemma 6.3].
#check TopComb.MomentCurve.point

#check TopComb.MomentCurve.card_le_of_sum_eq_zero
/-- info: 'TopComb.MomentCurve.card_le_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.card_le_of_sum_eq_zero

#check TopComb.MomentCurve.mul_neg_of_consecutive
/-- info: 'TopComb.MomentCurve.mul_neg_of_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.mul_neg_of_consecutive

#check TopComb.MomentCurve.exists_alternating
/-- info: 'TopComb.MomentCurve.exists_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.exists_alternating

-- Definition 10 and Theorem 11 of arXiv:2205.04776: strong general position and full
-- independence; Lemma 1 of Doignon and Valette.
#check TopComb.StrongGeneralPosition
#check TopComb.FullyIndependent
#check TopComb.LinearFullyIndependent

#check TopComb.LinearFullyIndependent.insert
/-- info: 'TopComb.LinearFullyIndependent.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LinearFullyIndependent.insert

#check TopComb.strongGeneralPosition_of_linear
/-- info: 'TopComb.strongGeneralPosition_of_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strongGeneralPosition_of_linear

#check TopComb.fullyIndependent_of_linear
/-- info: 'TopComb.fullyIndependent_of_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fullyIndependent_of_linear

#check TopComb.exists_subset_strongGeneralPosition_fullyIndependent
/-- info: 'TopComb.exists_subset_strongGeneralPosition_fullyIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subset_strongGeneralPosition_fullyIndependent
