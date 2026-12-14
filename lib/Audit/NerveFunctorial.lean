import TopComb.Nerve.TwoOutOfThree
import TopComb.Nerve.HomotopyNerveMap
import TopComb.Nerve.Functorial
import TopComb.Nerve.CechHomotopy
import TopComb.Nerve.LevelN

/-! # Axiom audit of the library: the functorial nerve lemma

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/NerveFunctorial.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2309.16648, ...]"). -/

-- Projections of the homotopy colimit (Hatcher, Prop. 4G.2).
#check TopComb.Nerve.exists_homotopyEquiv_projSpace
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_projSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_projSpace
#check TopComb.Nerve.exists_homotopyEquiv_projRealization
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_projRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_projRealization
-- Two-out-of-three.
#check TopComb.Nerve.exists_homotopyEquiv_of_homotopic
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_homotopic
#check TopComb.Nerve.exists_homotopyEquiv_of_homotopic_comp
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_of_homotopic_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_homotopic_comp
#check TopComb.Nerve.exists_homotopyEquiv_of_comp_left
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_of_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_comp_left
#check TopComb.Nerve.exists_homotopyEquiv_of_comp_right
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_of_comp_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_of_comp_right
-- Functorial nerve lemma [2309.16648, Lemma 2.3].
#check TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve
-- Čech complexes of good ball covers [2309.16648, Cor. 2.4].
#check TopComb.Nerve.nonempty_homotopyEquiv_cechComplex
/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_cechComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_cechComplex
#check TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex
-- Homotopy groups through a level of the nerve [2206.08812, Lemma 5.1 and Theorem 1].
#check TopComb.Nerve.exists_homotopyEquiv_stage
/-- info: 'TopComb.Nerve.exists_homotopyEquiv_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_homotopyEquiv_stage
#check TopComb.Nerve.bijective_homotopyGroupMap_stageProj
/-- info: 'TopComb.Nerve.bijective_homotopyGroupMap_stageProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.bijective_homotopyGroupMap_stageProj
#check TopComb.Nerve.bijective_homotopyGroupMap_stageCoord
/-- info: 'TopComb.Nerve.bijective_homotopyGroupMap_stageCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.bijective_homotopyGroupMap_stageCoord
#check TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve
/-- info: 'TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve
#check TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve
/-- info: 'TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve
#check TopComb.Nerve.bijective_homotopyGroupMap_of_levelN
/-- info: 'TopComb.Nerve.bijective_homotopyGroupMap_of_levelN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.bijective_homotopyGroupMap_of_levelN
