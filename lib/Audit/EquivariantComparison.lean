import TopComb.Equivariant
import TopComb.EquivariantComparison.GMap
import TopComb.EquivariantComparison.GSpaceCat
import TopComb.Index.GIndexIntUnits
import TopComb.Spaces.LinearJoin
import TopComb.LensSpace.SphereIndex
import TopComb.HW.OddSphereMap

/-! # Axiom audit of the library: comparisons between forms of the basic notions

Prints the definitions and theorems of the entry module `TopComb.Equivariant` on equivariant maps
and of the modules that compare the forms of equivariant maps, of the `ℤ/2`-index, of joins, of
spheres over lens spaces, of cones and of odd maps on configuration spaces, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/EquivariantComparison.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

/-! ### `TopComb.Equivariant` -/

#check EquivariantMap.isEquivariant

/-- info: 'EquivariantMap.isEquivariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.isEquivariant

#check EquivariantMap.exists_coe_eq_iff

/-- info: 'EquivariantMap.exists_coe_eq_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.exists_coe_eq_iff

#check EquivariantMap.equivSubtype

/-- info: 'EquivariantMap.equivSubtype' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.equivSubtype

#check EquivariantMap.coe_equivSubtype

/-- info: 'EquivariantMap.coe_equivSubtype' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.coe_equivSubtype

#check EquivariantMap.coe_equivSubtype_symm

/-- info: 'EquivariantMap.coe_equivSubtype_symm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantMap.coe_equivSubtype_symm

#check equivariantHomotopic_iff_exists

/-- info: 'equivariantHomotopic_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equivariantHomotopic_iff_exists

#check EquivariantHomotopyEquiv.exists_toFun_eq_iff

/-- info: 'EquivariantHomotopyEquiv.exists_toFun_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantHomotopyEquiv.exists_toFun_eq_iff

/-! ### `TopComb.EquivariantComparison.GMap` -/

#check TopComb.GMap.equivEquivariantMap

/-- info: 'TopComb.GMap.equivEquivariantMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.equivEquivariantMap

#check TopComb.GMap.coe_equivEquivariantMap

/-- info: 'TopComb.GMap.coe_equivEquivariantMap' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.coe_equivEquivariantMap

#check TopComb.GMap.toContinuousMap_equivEquivariantMap

/-- info: 'TopComb.GMap.toContinuousMap_equivEquivariantMap' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.toContinuousMap_equivEquivariantMap

#check TopComb.GMap.coe_equivEquivariantMap_symm

/-- info: 'TopComb.GMap.coe_equivEquivariantMap_symm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.coe_equivEquivariantMap_symm

#check TopComb.GMap.equivEquivariantMap_id

/-- info: 'TopComb.GMap.equivEquivariantMap_id' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.equivEquivariantMap_id

#check TopComb.GMap.equivEquivariantMap_comp

/-- info: 'TopComb.GMap.equivEquivariantMap_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.equivEquivariantMap_comp

#check TopComb.isGHomotopic_iff_equivariantHomotopic

/-- info: 'TopComb.isGHomotopic_iff_equivariantHomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGHomotopic_iff_equivariantHomotopic

#check TopComb.GMap.equivariantHomotopic_equivEquivariantMap_iff

/-- info: 'TopComb.GMap.equivariantHomotopic_equivEquivariantMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GMap.equivariantHomotopic_equivEquivariantMap_iff

#check TopComb.GHomotopySet.equivEquivariantHomotopyClasses

/-- info: 'TopComb.GHomotopySet.equivEquivariantHomotopyClasses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopySet.equivEquivariantHomotopyClasses

#check TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mk

/-- info: 'TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mk

#check TopComb.GHomotopySet.equivEquivariantHomotopyClasses_symm_mk

/-- info: 'TopComb.GHomotopySet.equivEquivariantHomotopyClasses_symm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopySet.equivEquivariantHomotopyClasses_symm_mk

#check TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mapRight

/-- info: 'TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mapRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomotopySet.equivEquivariantHomotopyClasses_mapRight

#check TopComb.RelGCWComplex.bijective_postcomp

/-- info: 'TopComb.RelGCWComplex.bijective_postcomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.bijective_postcomp

#check TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv

/-- info: 'TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv

/-! ### `TopComb.EquivariantComparison.Pointed` -/

/-! ### `TopComb.EquivariantComparison.GSpaceCat` -/

#check TopComb.GSpaceCat.homEquiv

/-- info: 'TopComb.GSpaceCat.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.homEquiv

#check TopComb.GSpaceCat.coe_homEquiv

/-- info: 'TopComb.GSpaceCat.coe_homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.coe_homEquiv

#check TopComb.GSpaceCat.homEquiv_symm_toFun

/-- info: 'TopComb.GSpaceCat.homEquiv_symm_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.homEquiv_symm_toFun

#check TopComb.GSpaceCat.homEquiv_id

/-- info: 'TopComb.GSpaceCat.homEquiv_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.homEquiv_id

#check TopComb.GSpaceCat.homEquiv_comp

/-- info: 'TopComb.GSpaceCat.homEquiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.homEquiv_comp

#check TopComb.GSpaceCat.gHomotopic_iff

/-- info: 'TopComb.GSpaceCat.gHomotopic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.gHomotopic_iff

#check TopComb.GSpaceCat.isGHomotopyEquiv_iff

/-- info: 'TopComb.GSpaceCat.isGHomotopyEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSpaceCat.isGHomotopyEquiv_iff

/-! ### `TopComb.EquivariantComparison.Covering` -/

/-! ### `TopComb.EquivariantComparison.HomotopyEquiv` -/

/-! ### `TopComb.EquivariantComparison.SrMap` -/

/-! ### `TopComb.Index.GIndexIntUnits` -/

#check TopComb.Z2.map_smul_of_neg_one

/-- info: 'TopComb.Z2.map_smul_of_neg_one' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.map_smul_of_neg_one

#check TopComb.Z2.indexLE_iff_nonempty_equivariantMap_sphere

/-- info: 'TopComb.Z2.indexLE_iff_nonempty_equivariantMap_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_iff_nonempty_equivariantMap_sphere

#check TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_sphere

/-- info: 'TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_sphere

#check TopComb.GIndex.nonempty_equivariantMap_sphere_EG

/-- info: 'TopComb.GIndex.nonempty_equivariantMap_sphere_EG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.nonempty_equivariantMap_sphere_EG

#check TopComb.GIndex.nonempty_equivariantMap_EG_sphere

/-- info: 'TopComb.GIndex.nonempty_equivariantMap_EG_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.nonempty_equivariantMap_EG_sphere

#check TopComb.Z2.indexLE_iff_nonempty_equivariantMap_EG

/-- info: 'TopComb.Z2.indexLE_iff_nonempty_equivariantMap_EG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_iff_nonempty_equivariantMap_EG

#check TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_EG

/-- info: 'TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_EG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_iff_nonempty_equivariantMap_EG

#check TopComb.GIndex.gIndex_intUnits_le_iff

/-- info: 'TopComb.GIndex.gIndex_intUnits_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_intUnits_le_iff

#check TopComb.GIndex.gIndex_intUnits

/-- info: 'TopComb.GIndex.gIndex_intUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_intUnits

#check TopComb.GIndex.coind_le_gIndex_intUnits

/-- info: 'TopComb.GIndex.coind_le_gIndex_intUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.coind_le_gIndex_intUnits

/-! ### `TopComb.Index.JoinComparison` -/

/-! ### `TopComb.Spaces.LinearJoin` -/

#check TopComb.QuotientJoin.mk_eq_mk_iff_coords

/-- info: 'TopComb.QuotientJoin.mk_eq_mk_iff_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.mk_eq_mk_iff_coords

#check TopComb.QuotientJoin.toLinearJoin

/-- info: 'TopComb.QuotientJoin.toLinearJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.toLinearJoin

#check TopComb.QuotientJoin.coe_toLinearJoin_mk

/-- info: 'TopComb.QuotientJoin.coe_toLinearJoin_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.coe_toLinearJoin_mk

#check TopComb.QuotientJoin.toLinearJoin_injective

/-- info: 'TopComb.QuotientJoin.toLinearJoin_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.toLinearJoin_injective

#check TopComb.QuotientJoin.toLinearJoin_bijective

/-- info: 'TopComb.QuotientJoin.toLinearJoin_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.toLinearJoin_bijective

#check TopComb.QuotientJoin.linearJoinHomeomorph

/-- info: 'TopComb.QuotientJoin.linearJoinHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.linearJoinHomeomorph

#check TopComb.QuotientJoin.coe_linearJoinHomeomorph

/-- info: 'TopComb.QuotientJoin.coe_linearJoinHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.coe_linearJoinHomeomorph

/-! ### `TopComb.TransformationGroups.FamilyJoin.QuotientJoin` -/

/-! ### `TopComb.LensSpace.SphereIndex` -/

#check TopComb.CyclicSphere.chi_ofAdd

/-- info: 'TopComb.CyclicSphere.chi_ofAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSphere.chi_ofAdd

#check TopComb.LensSphere.diagSphereHomeomorph

/-- info: 'TopComb.LensSphere.diagSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.diagSphereHomeomorph

#check TopComb.LensSphere.val_diagSphereHomeomorph

/-- info: 'TopComb.LensSphere.val_diagSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.val_diagSphereHomeomorph

#check TopComb.LensSphere.coord_diagSphereHomeomorph_symm

/-- info: 'TopComb.LensSphere.coord_diagSphereHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.coord_diagSphereHomeomorph_symm

#check TopComb.LensSphere.gIndex_eq

/-- info: 'TopComb.LensSphere.gIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.gIndex_eq

#check TopComb.LensSphere.le_of_equivariantMap

/-- info: 'TopComb.LensSphere.le_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LensSphere.le_of_equivariantMap

/-! ### `TopComb.PLMfd.ConeOver` -/

/-! ### `TopComb.HW.OddSphereMap` -/

#check TopComb.HW.oddSphereMap_iff

/-- info: 'TopComb.HW.oddSphereMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_iff

#check TopComb.HW.oddSphereMap_succ_iff_indexLE

/-- info: 'TopComb.HW.oddSphereMap_succ_iff_indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_succ_iff_indexLE

#check TopComb.HW.oddSphereMap_succ_iff_ind_le

/-- info: 'TopComb.HW.oddSphereMap_succ_iff_ind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_succ_iff_ind_le

#check TopComb.HW.oddSphereMap_zero_iff

/-- info: 'TopComb.HW.oddSphereMap_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_zero_iff
