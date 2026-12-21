module

-- A `module`, so that only the public part of each imported module is mapped.
-- `#print axioms` still sees every proof.

import TopComb.HW.PWZStmt
import TopComb.HW.LocalEmb

/-! # Axiom audit: Haefliger–Weber, the embedded local theorems (embedded `r = 2` local theorems)

Axiom audit of `HW/LocalEmb.lean`: the `r = 2` local disjunction and local realization theorems in
the embedded pairing `TopComb.MW.FamilyClass.emb`, from the PWZ embedding step
`TopComb.HW.PWZStdWRStmt` (`HW/PWZ.lean`, an explicit hypothesis proved there as `pwzStdWR`). For each main result
(8 here), a `#guard_msgs` check that its axioms are only `propext`, `Classical.choice` and
`Quot.sound`. Run as `lake env lean -DwarningAsError=true Audit/HWM2.lean`. -/

#check TopComb.HW.PWZStdStmt
#check TopComb.HW.LocalRealizationEmbStmt
#check TopComb.HW.LocalDisjunctionEmbStmt
#check TopComb.HW.PWZStdWRStmt
#check TopComb.MW.FamilyClass.emb

-- The embedded `r = 2` local theorems.

#check TopComb.HW.localDisjunctionEmb

/-- info: 'TopComb.HW.localDisjunctionEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.localDisjunctionEmb

#check TopComb.HW.localRealizationEmb

/-- info: 'TopComb.HW.localRealizationEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.localRealizationEmb


-- Their pair forms and the model step.

#check TopComb.HW.localDisjunction2Emb

/-- info: 'TopComb.HW.localDisjunction2Emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.localDisjunction2Emb

#check TopComb.HW.localRealization2Emb

/-- info: 'TopComb.HW.localRealization2Emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.localRealization2Emb

#check TopComb.HW.exists_embed_rel

/-- info: 'TopComb.HW.exists_embed_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_embed_rel

#check TopComb.HW.continuousOn_pconcat_uncurry

/-- info: 'TopComb.HW.continuousOn_pconcat_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.continuousOn_pconcat_uncurry

-- The embedded pairing.

#check TopComb.MW.FamilyClass.hasPL_emb

/-- info: 'TopComb.MW.FamilyClass.hasPL_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.FamilyClass.hasPL_emb

#check TopComb.MW.FamilyClass.pfix_of_emb

/-- info: 'TopComb.MW.FamilyClass.pfix_of_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.FamilyClass.pfix_of_emb
