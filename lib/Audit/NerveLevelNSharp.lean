import TopComb.Nerve.LevelNSharp

/-! # Axiom audit of the library: homotopy groups through a level of the nerve, full range

Prints main results of `TopComb.Nerve.LevelNSharp` and checks that each of them depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/NerveLevelNSharp.lean`. The file imports only the
module of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2206.08812, ...]"). -/

-- Hat functions of the Freudenthal–Kuhn triangulation and cube partitions of order `card M + 1`.
#check TopComb.Nerve.card_filter_hat_ne_zero_le
/-- info: 'TopComb.Nerve.card_filter_hat_ne_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.card_filter_hat_ne_zero_le
#check TopComb.Nerve.exists_cube_partition_sharp
/-- info: 'TopComb.Nerve.exists_cube_partition_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_cube_partition_sharp

-- Lifting cubes to the homotopy colimit with at most `card M + 1` support vertices.
#check TopComb.Nerve.exists_lift_cube_sharp
/-- info: 'TopComb.Nerve.exists_lift_cube_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_lift_cube_sharp

-- Extension over the `m`-cells of the nerve.
#check TopComb.Nerve.exists_extend_stageProj_inv
/-- info: 'TopComb.Nerve.exists_extend_stageProj_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_extend_stageProj_inv

-- Homotopy groups through a level of the nerve, full range [2206.08812, Lemma 5.1].
#check TopComb.Nerve.surjective_homotopyGroupMap_stageProj_sharp
/-- info: 'TopComb.Nerve.surjective_homotopyGroupMap_stageProj_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.surjective_homotopyGroupMap_stageProj_sharp
#check TopComb.Nerve.surjective_homotopyGroupMap_stageCoord_sharp
/-- info: 'TopComb.Nerve.surjective_homotopyGroupMap_stageCoord_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.surjective_homotopyGroupMap_stageCoord_sharp
#check TopComb.Nerve.map_stageProj_eq_of_map_stageCoord_eq
/-- info: 'TopComb.Nerve.map_stageProj_eq_of_map_stageCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_stageProj_eq_of_map_stageCoord_eq
#check TopComb.Nerve.map_stageProj_eq_iff_map_stageCoord_eq
/-- info: 'TopComb.Nerve.map_stageProj_eq_iff_map_stageCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_stageProj_eq_iff_map_stageCoord_eq
#check TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp
/-- info: 'TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp
#check TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp
/-- info: 'TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp
