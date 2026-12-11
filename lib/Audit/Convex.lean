import TopComb.LinAlg.PerlesSigron
import TopComb.Por.Generic
import TopComb.Por.Main
import TopComb.Por.Occurs
import TopComb.Por.PLines
import TopComb.Por.Ramsey
import TopComb.Por.Stretch
import TopComb.Por.Tverberg
import TopComb.Por.Universal

/-! # Axiom audit of the library: convex geometry and linear algebra

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Convex.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- Perles–Sigron: strong general position exists (= PerlesSigronInput), proved.
#check TopComb.perlesSigronInput

/-- info: 'TopComb.perlesSigronInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.perlesSigronInput

-- The limiting argument: occurring partitions form a closed set.
#check TopComb.isClosed_occurs

/-- info: 'TopComb.isClosed_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isClosed_occurs

-- Sanity check: PorInput holds for r = 1.
#check TopComb.porInput_one

/-- info: 'TopComb.porInput_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.porInput_one

-- Pór's theorem, occurrence direction (= PorInput), proved for all r, d.
#check TopComb.porInput

/-- info: 'TopComb.porInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.porInput

-- Pór: colourful colourings occur in every long sequence in general position.
#check TopComb.occurs_of_generic

/-- info: 'TopComb.occurs_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.occurs_of_generic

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
