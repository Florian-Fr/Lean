module

import TopComb.Index.GroupGenus
import TopComb.Index.GroupGenusOne
import TopComb.Index.GroupGenusCompact
import TopComb.Index.GroupGenusGIndex
import TopComb.Index.GroupGenusJoin
import TopComb.Index.GroupGenusZ2

/-!
# Axiom audit for group genus

Checks the open-slice genus and its topological characterizations. Every guarded axiom list
is contained in `[propext, Classical.choice, Quot.sound]`. The elementary slice implications
use fewer axioms; their exact lists are recorded below.
-/

-- Open slices and numerical genus

#check @TopComb.GroupGenus.IsOpenSlice

#check TopComb.GroupGenus.GenusLE.mono

/--
info: 'TopComb.GroupGenus.GenusLE.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.mono

#check TopComb.GroupGenus.genusLE_zero_iff

/--
info: 'TopComb.GroupGenus.genusLE_zero_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_zero_iff

#check TopComb.GroupGenus.genus_le_iff

/--
info: 'TopComb.GroupGenus.genus_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_iff

#check TopComb.GroupGenus.genus_eq_top_iff

/--
info: 'TopComb.GroupGenus.genus_eq_top_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_top_iff

#check TopComb.GroupGenus.genus_lt_top_iff

/--
info: 'TopComb.GroupGenus.genus_lt_top_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_lt_top_iff

#check TopComb.GroupGenus.genus_eq_zero_iff

/--
info: 'TopComb.GroupGenus.genus_eq_zero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_zero_iff

#check TopComb.GroupGenus.one_le_genus_iff

/--
info: 'TopComb.GroupGenus.one_le_genus_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.one_le_genus_iff

#check TopComb.GroupGenus.genusLE_one_of_subsingleton

/--
info: 'TopComb.GroupGenus.genusLE_one_of_subsingleton' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_one_of_subsingleton

#check TopComb.GroupGenus.genus_eq_one_of_subsingleton

/--
info: 'TopComb.GroupGenus.genus_eq_one_of_subsingleton' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_one_of_subsingleton

#check TopComb.GroupGenus.GenusLE.eq_one_of_smul_eq

/--
info: 'TopComb.GroupGenus.GenusLE.eq_one_of_smul_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.eq_one_of_smul_eq

#check TopComb.GroupGenus.GenusLE.isFreeAction

/--
info: 'TopComb.GroupGenus.GenusLE.isFreeAction' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.isFreeAction

#check TopComb.GroupGenus.genus_eq_top_of_not_free

/--
info: 'TopComb.GroupGenus.genus_eq_top_of_not_free' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_top_of_not_free

#check TopComb.GroupGenus.IsOpenSlice.preimage

/--
info: 'TopComb.GroupGenus.IsOpenSlice.preimage' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.IsOpenSlice.preimage

#check TopComb.GroupGenus.GenusLE.pullback

/--
info: 'TopComb.GroupGenus.GenusLE.pullback' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.pullback

#check TopComb.GroupGenus.genus_mono

/--
info: 'TopComb.GroupGenus.genus_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_mono

#check TopComb.GroupGenus.genus_eq_of_homeomorph_of_smul

/--
info: 'TopComb.GroupGenus.genus_eq_of_homeomorph_of_smul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_of_homeomorph_of_smul

-- One slice and equivariant maps

#check TopComb.GroupGenus.GenusLE.of_map

/--
info: 'TopComb.GroupGenus.GenusLE.of_map' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.of_map

#check TopComb.GroupGenus.genus_le_of_map

/--
info: 'TopComb.GroupGenus.genus_le_of_map' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_of_map

#check TopComb.GroupGenus.genus_eq_of_equivariantHomeomorph

/--
info: 'TopComb.GroupGenus.genus_eq_of_equivariantHomeomorph' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_of_equivariantHomeomorph

#check TopComb.GroupGenus.genusLE_one_iff_exists_map

/--
info: 'TopComb.GroupGenus.genusLE_one_iff_exists_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_one_iff_exists_map

#check TopComb.GroupGenus.genus_le_one_iff_exists_map

/--
info: 'TopComb.GroupGenus.genus_le_one_iff_exists_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_one_iff_exists_map

#check TopComb.GroupGenus.genus_eq_one_iff_exists_map

/--
info: 'TopComb.GroupGenus.genus_eq_one_iff_exists_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_one_iff_exists_map

#check TopComb.GroupGenus.genusLE_one_iff_exists_equivariantMap

/--
info: 'TopComb.GroupGenus.genusLE_one_iff_exists_equivariantMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_one_iff_exists_equivariantMap

#check TopComb.GroupGenus.genus_le_one_iff_exists_equivariantMap

/--
info: 'TopComb.GroupGenus.genus_le_one_iff_exists_equivariantMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_one_iff_exists_equivariantMap

#check TopComb.GroupGenus.genus_eq_one_iff_exists_equivariantMap

/--
info: 'TopComb.GroupGenus.genus_eq_one_iff_exists_equivariantMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_one_iff_exists_equivariantMap

#check TopComb.GroupGenus.genus_self_eq_one

/--
info: 'TopComb.GroupGenus.genus_self_eq_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_self_eq_one

-- Invariant covers (Definition 2.1 of arXiv:1211.5003 as printed)

#check TopComb.GroupGenus.genusLE_iff_exists_invariant_cover

/--
info: 'TopComb.GroupGenus.genusLE_iff_exists_invariant_cover' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_iff_exists_invariant_cover

-- Local slices and compact free actions

#check TopComb.GroupGenus.exists_isOpenSlice_mem

/--
info: 'TopComb.GroupGenus.exists_isOpenSlice_mem' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.exists_isOpenSlice_mem

#check TopComb.GroupGenus.exists_genusLE_of_free

/--
info: 'TopComb.GroupGenus.exists_genusLE_of_free' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.exists_genusLE_of_free

#check TopComb.GroupGenus.genus_lt_top_of_free

/--
info: 'TopComb.GroupGenus.genus_lt_top_of_free' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_lt_top_of_free

#check TopComb.GroupGenus.genus_lt_top_iff_free

/--
info: 'TopComb.GroupGenus.genus_lt_top_iff_free' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_lt_top_iff_free

-- Finite-join characterization

#check TopComb.GroupGenus.genusLE_of_indexedJoin_map

/--
info: 'TopComb.GroupGenus.genusLE_of_indexedJoin_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_of_indexedJoin_map

#check TopComb.GroupGenus.GenusLE.exists_indexedJoin_map

/--
info: 'TopComb.GroupGenus.GenusLE.exists_indexedJoin_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.GenusLE.exists_indexedJoin_map

#check TopComb.GroupGenus.genusLE_iff_exists_indexedJoin_map

/--
info: 'TopComb.GroupGenus.genusLE_iff_exists_indexedJoin_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_iff_exists_indexedJoin_map

#check TopComb.GroupGenus.genus_le_iff_exists_indexedJoin_map

/--
info: 'TopComb.GroupGenus.genus_le_iff_exists_indexedJoin_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_iff_exists_indexedJoin_map

-- The join model of the G-index

#check TopComb.GroupGenus.smul_val_apply

/--
info: 'TopComb.GroupGenus.smul_val_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.smul_val_apply

#check TopComb.GroupGenus.map_smul_iff_coord

/--
info: 'TopComb.GroupGenus.map_smul_iff_coord' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.map_smul_iff_coord

#check TopComb.GroupGenus.genusLE_succ_of_equivariantMap

/--
info: 'TopComb.GroupGenus.genusLE_succ_of_equivariantMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_succ_of_equivariantMap

#check TopComb.GroupGenus.genusLE_succ_iff_nonempty_equivariantMap

/--
info: 'TopComb.GroupGenus.genusLE_succ_iff_nonempty_equivariantMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_succ_iff_nonempty_equivariantMap

#check TopComb.GroupGenus.genus_le_succ_iff_gIndex_le

/--
info: 'TopComb.GroupGenus.genus_le_succ_iff_gIndex_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_le_succ_iff_gIndex_le

#check TopComb.GroupGenus.genus_eq_withBotSucc_gIndex

/--
info: 'TopComb.GroupGenus.genus_eq_withBotSucc_gIndex' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_withBotSucc_gIndex

#check TopComb.GroupGenus.genus_eq_succ_iff_gIndex_eq

/--
info: 'TopComb.GroupGenus.genus_eq_succ_iff_gIndex_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_eq_succ_iff_gIndex_eq

-- Involution compatibility

#check TopComb.GroupGenus.genusLE_z2_iff

/--
info: 'TopComb.GroupGenus.genusLE_z2_iff' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_z2_iff

#check TopComb.GroupGenus.genus_z2

/--
info: 'TopComb.GroupGenus.genus_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_z2

#check TopComb.GroupGenus.genusLE_z2_succ_iff

/--
info: 'TopComb.GroupGenus.genusLE_z2_succ_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genusLE_z2_succ_iff

#check TopComb.GroupGenus.genus_z2_le_succ_iff

/--
info: 'TopComb.GroupGenus.genus_z2_le_succ_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_z2_le_succ_iff

#check TopComb.GroupGenus.genus_z2_eq_succ_iff

/--
info: 'TopComb.GroupGenus.genus_z2_eq_succ_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GroupGenus.genus_z2_eq_succ_iff
