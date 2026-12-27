module

import TopBounds

/-!
# Audit of the Catalogue of Topological Bounds

For every declaration of an entry of status `formalized` or `partial`: its statement and
a guard that it depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`; for `stated` entries, the statement. Generated from the data by
`python3 scripts/check.py --write-audit`; `scripts/check.py` checks that it is current.
-/

-- bier-sphere.z2.ind (formalized)

#check @TopBounds.DeletedJoin.ind_skeleton
/-- info: 'TopBounds.DeletedJoin.ind_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.ind_skeleton

#check @TopBounds.DeletedJoin.coind_skeleton
/-- info: 'TopBounds.DeletedJoin.coind_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.coind_skeleton

#check @TopBounds.DeletedJoin.ht_skeleton
/-- info: 'TopBounds.DeletedJoin.ht_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.ht_skeleton

#check @TopBounds.DeletedJoin.indexLE_skeleton
/-- info: 'TopBounds.DeletedJoin.indexLE_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.indexLE_skeleton

#check @TopBounds.DeletedJoin.ind_skeleton_le
/-- info: 'TopBounds.DeletedJoin.ind_skeleton_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.ind_skeleton_le

#check @TopBounds.DeletedJoin.coindexGE_skeleton
/-- info: 'TopBounds.DeletedJoin.coindexGE_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.coindexGE_skeleton

-- box-complex.complete.z2 (formalized)

#check @TopBounds.BoxComplex.ind_complete
/-- info: 'TopBounds.BoxComplex.ind_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_complete

#check @TopBounds.BoxComplex.coind_complete
/-- info: 'TopBounds.BoxComplex.coind_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coind_complete

-- box-complex.join (partial)

#check @TopBounds.BoxComplex.isQuotientMap_joinPoint
/-- info: 'TopBounds.BoxComplex.isQuotientMap_joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.isQuotientMap_joinPoint

#check @TopBounds.BoxComplex.indexLE_join
/-- info: 'TopBounds.BoxComplex.indexLE_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.indexLE_join

#check @TopBounds.BoxComplex.coindexGE_join
/-- info: 'TopBounds.BoxComplex.coindexGE_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coindexGE_join

#check @TopBounds.BoxComplex.ind_join_le
/-- info: 'TopBounds.BoxComplex.ind_join_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_join_le

#check @TopBounds.BoxComplex.le_coind_join
/-- info: 'TopBounds.BoxComplex.le_coind_join' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind_join

-- box-complex.kneser.z2 (formalized)

#check @TopBounds.BoxComplex.ind_le_kneser
/-- info: 'TopBounds.BoxComplex.ind_le_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_le_kneser

#check @TopBounds.BoxComplex.le_coind_kneser
/-- info: 'TopBounds.BoxComplex.le_coind_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind_kneser

#check @TopBounds.BoxComplex.le_coind_kneser_gale
/-- info: 'TopBounds.BoxComplex.le_coind_kneser_gale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind_kneser_gale

#check @TopBounds.BoxComplex.ind_eq_kneser
/-- info: 'TopBounds.BoxComplex.ind_eq_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_eq_kneser

#check @TopBounds.BoxComplex.coind_eq_kneser
/-- info: 'TopBounds.BoxComplex.coind_eq_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coind_eq_kneser

#check @TopBounds.BoxComplex.chromaticNumber_kneser
/-- info: 'TopBounds.BoxComplex.chromaticNumber_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.chromaticNumber_kneser

#check @TopBounds.BoxComplex.ind_boxB_kneser
/-- info: 'TopBounds.BoxComplex.ind_boxB_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_boxB_kneser

#check @TopBounds.BoxComplex.coind_boxB_kneser
/-- info: 'TopBounds.BoxComplex.coind_boxB_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coind_boxB_kneser

#check @TopBounds.BoxComplex.ht_boxB_kneser
/-- info: 'TopBounds.BoxComplex.ht_boxB_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ht_boxB_kneser

-- box-complex.z2.chain (formalized)

#check @TopBounds.BoxComplex.ind_le
/-- info: 'TopBounds.BoxComplex.ind_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_le

#check @TopBounds.BoxComplex.le_coind
/-- info: 'TopBounds.BoxComplex.le_coind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind

#check @TopBounds.BoxComplex.le_coind_of_clique
/-- info: 'TopBounds.BoxComplex.le_coind_of_clique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind_of_clique

#check @TopBounds.BoxComplex.indexLE
/-- info: 'TopBounds.BoxComplex.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.indexLE

#check @TopBounds.BoxComplex.coindexGE
/-- info: 'TopBounds.BoxComplex.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coindexGE

#check @TopBounds.BoxComplex.index_le
/-- info: 'TopBounds.BoxComplex.index_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.index_le

-- chessboard.conn (formalized)

#check @TopBounds.Chessboard.connGE_general
/-- info: 'TopBounds.Chessboard.connGE_general' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.connGE_general

#check @TopBounds.Chessboard.le_conn_general
/-- info: 'TopBounds.Chessboard.le_conn_general' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.le_conn_general

#check @TopBounds.Chessboard.connGE
/-- info: 'TopBounds.Chessboard.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.connGE

#check @TopBounds.Chessboard.isShellable
/-- info: 'TopBounds.Chessboard.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.isShellable

-- chessboard.sym.bmz (formalized)

#check @TopBounds.Chessboard.not_exists_srMap
/-- info: 'TopBounds.Chessboard.not_exists_srMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.not_exists_srMap

#check @TopBounds.Chessboard.optimal_colored_tverberg
/-- info: 'TopBounds.Chessboard.optimal_colored_tverberg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.optimal_colored_tverberg

-- clique-circular.conn (formalized)

#check @TopBounds.Nerve.conn_cliqueComplex
/-- info: 'TopBounds.Nerve.conn_cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Nerve.conn_cliqueComplex

#check @TopBounds.Nerve.homotopyEquiv_cliqueComplex
/-- info: 'TopBounds.Nerve.homotopyEquiv_cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Nerve.homotopyEquiv_cliqueComplex

-- conf.sym.bz (formalized)

#check @TopBounds.Conf.exists_srMap_iff
/-- info: 'TopBounds.Conf.exists_srMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.exists_srMap_iff

#check @TopBounds.Conf.not_exists_sylow_map
/-- info: 'TopBounds.Conf.not_exists_sylow_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.not_exists_sylow_map

-- conf.sym.conn (formalized)

#check @TopBounds.Conf.conn_eq
/-- info: 'TopBounds.Conf.conn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.conn_eq

#check @TopBounds.Conf.connGE
/-- info: 'TopBounds.Conf.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.connGE

#check @TopBounds.Conf.not_connGE
/-- info: 'TopBounds.Conf.not_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.not_connGE

-- conf.zn.blz (formalized)

#check @TopBounds.Conf.exists_cyclic_map_iff
/-- info: 'TopBounds.Conf.exists_cyclic_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.exists_cyclic_map_iff

-- conf2.z2.ind (formalized)

#check @TopBounds.Conf.ind_eq
/-- info: 'TopBounds.Conf.ind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.ind_eq

#check @TopBounds.Conf.coind_eq
/-- info: 'TopBounds.Conf.coind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.coind_eq

#check @TopBounds.Conf.ht_eq
/-- info: 'TopBounds.Conf.ht_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Conf.ht_eq

-- crosspolytope-skeleton.z2.ind (formalized)

#check @TopBounds.Sphere.ind_crossSkeleton
/-- info: 'TopBounds.Sphere.ind_crossSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ind_crossSkeleton

#check @TopBounds.Sphere.coind_crossSkeleton
/-- info: 'TopBounds.Sphere.coind_crossSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.coind_crossSkeleton

#check @TopBounds.Sphere.ht_crossSkeleton
/-- info: 'TopBounds.Sphere.ht_crossSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ht_crossSkeleton

#check @TopBounds.Sphere.indexLE_crossSkeleton
/-- info: 'TopBounds.Sphere.indexLE_crossSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.indexLE_crossSkeleton

-- cs-polytope.z2.ind (formalized)

#check @TopBounds.Sphere.ind_symmFrontier
/-- info: 'TopBounds.Sphere.ind_symmFrontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ind_symmFrontier

#check @TopBounds.Sphere.coind_symmFrontier
/-- info: 'TopBounds.Sphere.coind_symmFrontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.coind_symmFrontier

#check @TopBounds.Sphere.ht_symmFrontier
/-- info: 'TopBounds.Sphere.ht_symmFrontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ht_symmFrontier

#check @TopBounds.Sphere.equivariantMaps_symmFrontier
/-- info: 'TopBounds.Sphere.equivariantMaps_symmFrontier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.equivariantMaps_symmFrontier

-- deleted-join-simplex.sym.conn (formalized)

#check @TopBounds.DeletedJoin.connGE
/-- info: 'TopBounds.DeletedJoin.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.connGE

#check @TopBounds.DeletedJoin.le_conn
/-- info: 'TopBounds.DeletedJoin.le_conn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.le_conn

#check @TopBounds.DeletedJoin.isConnBelow
/-- info: 'TopBounds.DeletedJoin.isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.isConnBelow

-- deleted-join-simplex.z2.ind (formalized)

#check @TopBounds.DeletedJoin.ind_eq
/-- info: 'TopBounds.DeletedJoin.ind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.ind_eq

#check @TopBounds.DeletedJoin.coind_eq
/-- info: 'TopBounds.DeletedJoin.coind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.coind_eq

#check @TopBounds.DeletedJoin.ht_eq
/-- info: 'TopBounds.DeletedJoin.ht_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.ht_eq

-- deleted-product.sym.conn (partial)

#check @TopBounds.DeletedProduct.connGE
/-- info: 'TopBounds.DeletedProduct.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.connGE

#check @TopBounds.DeletedProduct.le_conn
/-- info: 'TopBounds.DeletedProduct.le_conn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.le_conn

#check @TopBounds.DeletedProduct.connGE_DP
/-- info: 'TopBounds.DeletedProduct.connGE_DP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.connGE_DP

#check @TopBounds.DeletedProduct.conn_eq
/-- info: 'TopBounds.DeletedProduct.conn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.conn_eq

#check @TopBounds.DeletedProduct.conn_DP
/-- info: 'TopBounds.DeletedProduct.conn_DP' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.conn_DP

#check @TopBounds.DeletedProduct.isFreeAction
/-- info: 'TopBounds.DeletedProduct.isFreeAction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.isFreeAction

#check @TopBounds.DeletedProduct.exists_homeomorph_sphere
/-- info: 'TopBounds.DeletedProduct.exists_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedProduct.exists_homeomorph_sphere

-- grassmannian.ht (formalized)

#check @TopBounds.Grassmannian.ht_eq_stongHeight
/-- info: 'TopBounds.Grassmannian.ht_eq_stongHeight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_eq_stongHeight

#check @TopBounds.Grassmannian.le_ht
/-- info: 'TopBounds.Grassmannian.le_ht' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.le_ht

#check @TopBounds.Grassmannian.heightGE
/-- info: 'TopBounds.Grassmannian.heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.heightGE

#check @TopBounds.Grassmannian.power_ne_zero
/-- info: 'TopBounds.Grassmannian.power_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.power_ne_zero

#check @TopBounds.Grassmannian.exists_power_ne_zero
/-- info: 'TopBounds.Grassmannian.exists_power_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.exists_power_ne_zero

#check @TopBounds.Grassmannian.power_ne_zero_max
/-- info: 'TopBounds.Grassmannian.power_ne_zero_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.power_ne_zero_max

#check @TopBounds.Grassmannian.ht_lines
/-- info: 'TopBounds.Grassmannian.ht_lines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_lines

#check @TopBounds.Grassmannian.ht_hyperplanes
/-- info: 'TopBounds.Grassmannian.ht_hyperplanes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_hyperplanes

#check @TopBounds.Grassmannian.ht_fullRank
/-- info: 'TopBounds.Grassmannian.ht_fullRank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_fullRank

#check @TopBounds.Grassmannian.ht_two_four
/-- info: 'TopBounds.Grassmannian.ht_two_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_two_four

#check @TopBounds.Grassmannian.ht_two_eight
/-- info: 'TopBounds.Grassmannian.ht_two_eight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_two_eight

#check @TopBounds.Grassmannian.ht_six_eight
/-- info: 'TopBounds.Grassmannian.ht_six_eight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.ht_six_eight

-- hom-complex.chromatic (formalized)

#check @TopBounds.HomComplex.oddCycle_le_chromaticNumber
/-- info: 'TopBounds.HomComplex.oddCycle_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.oddCycle_le_chromaticNumber

#check @TopBounds.HomComplex.oddCycle_ht_add_three_le
/-- info: 'TopBounds.HomComplex.oddCycle_ht_add_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.oddCycle_ht_add_three_le

#check @TopBounds.HomComplex.le_chromaticNumber_of_heightGE
/-- info: 'TopBounds.HomComplex.le_chromaticNumber_of_heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.le_chromaticNumber_of_heightGE

#check @TopBounds.HomComplex.le_chromaticNumber_of_le_ht
/-- info: 'TopBounds.HomComplex.le_chromaticNumber_of_le_ht' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.le_chromaticNumber_of_le_ht

#check @TopBounds.HomComplex.le_chromaticNumber_of_coindexGE
/-- info: 'TopBounds.HomComplex.le_chromaticNumber_of_coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.le_chromaticNumber_of_coindexGE

#check @TopBounds.HomComplex.indexLE_of_colorable
/-- info: 'TopBounds.HomComplex.indexLE_of_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.indexLE_of_colorable

-- hom-complex.complete.z2 (formalized)

#check @TopBounds.HomComplex.ind_complete
/-- info: 'TopBounds.HomComplex.ind_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.ind_complete

#check @TopBounds.HomComplex.coind_complete
/-- info: 'TopBounds.HomComplex.coind_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.coind_complete

#check @TopBounds.HomComplex.ht_complete
/-- info: 'TopBounds.HomComplex.ht_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.ht_complete

#check @TopBounds.HomComplex.le_card
/-- info: 'TopBounds.HomComplex.le_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.le_card

#check @TopBounds.HomComplex.neg_one_smul_ne
/-- info: 'TopBounds.HomComplex.neg_one_smul_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.neg_one_smul_ne

-- hom-complex.conn (partial)

#check @TopBounds.HomComplex.connGE_homSet
/-- info: 'TopBounds.HomComplex.connGE_homSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.connGE_homSet

#check @TopBounds.HomComplex.homSet_top_completeGraph
/-- info: 'TopBounds.HomComplex.homSet_top_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.homSet_top_completeGraph

#check @TopBounds.HomComplex.connGE_complete
/-- info: 'TopBounds.HomComplex.connGE_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.connGE_complete

#check @TopBounds.HomComplex.not_connGE_complete
/-- info: 'TopBounds.HomComplex.not_connGE_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.not_connGE_complete

#check @TopBounds.HomComplex.conn_complete
/-- info: 'TopBounds.HomComplex.conn_complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.conn_complete

#check @TopBounds.HomComplex.exists_homeomorph_sphere
/-- info: 'TopBounds.HomComplex.exists_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.HomComplex.exists_homeomorph_sphere

-- kneser-hypergraph.sym (formalized)

#check @TopBounds.Kneser.familyChromatic_kneser
/-- info: 'TopBounds.Kneser.familyChromatic_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.familyChromatic_kneser

#check @TopBounds.Kneser.le_familyChromatic_kneser
/-- info: 'TopBounds.Kneser.le_familyChromatic_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.le_familyChromatic_kneser

#check @TopBounds.Kneser.not_familyColorable_kneser
/-- info: 'TopBounds.Kneser.not_familyColorable_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.not_familyColorable_kneser

-- multiple-chessboard.conn (formalized)

#check @TopBounds.Chessboard.connGE_multi
/-- info: 'TopBounds.Chessboard.connGE_multi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.connGE_multi

#check @TopBounds.Chessboard.isShellable_multi
/-- info: 'TopBounds.Chessboard.isShellable_multi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Chessboard.isShellable_multi

-- neighbourhood.conn (formalized)

#check @TopBounds.Neighbourhood.le_chromaticNumber
/-- info: 'TopBounds.Neighbourhood.le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Neighbourhood.le_chromaticNumber

#check @TopBounds.Neighbourhood.connGE_boxComplex
/-- info: 'TopBounds.Neighbourhood.connGE_boxComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Neighbourhood.connGE_boxComplex

#check @TopBounds.Neighbourhood.connGE_kneser
/-- info: 'TopBounds.Neighbourhood.connGE_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Neighbourhood.connGE_kneser

#check @TopBounds.Neighbourhood.le_conn_kneser
/-- info: 'TopBounds.Neighbourhood.le_conn_kneser' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Neighbourhood.le_conn_kneser

#check @TopBounds.Neighbourhood.chromaticNumber_kneser_ge
/-- info: 'TopBounds.Neighbourhood.chromaticNumber_kneser_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Neighbourhood.chromaticNumber_kneser_ge

-- nerve-circular.conn (formalized)

#check @TopBounds.Nerve.conn_nerveComplex
/-- info: 'TopBounds.Nerve.conn_nerveComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Nerve.conn_nerveComplex

#check @TopBounds.Nerve.homotopyEquiv_nerveComplex
/-- info: 'TopBounds.Nerve.homotopyEquiv_nerveComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Nerve.homotopyEquiv_nerveComplex

-- oriented-grassmannian.z2.coind (formalized)

#check @TopBounds.Grassmannian.le_coind
/-- info: 'TopBounds.Grassmannian.le_coind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.le_coind

#check @TopBounds.Grassmannian.coindexGE
/-- info: 'TopBounds.Grassmannian.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Grassmannian.coindexGE

-- polytope-skeleton.conn (formalized)

#check @TopBounds.PolytopeSkeleton.connGE
/-- info: 'TopBounds.PolytopeSkeleton.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.PolytopeSkeleton.connGE

#check @TopBounds.PolytopeSkeleton.isNConnected
/-- info: 'TopBounds.PolytopeSkeleton.isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.PolytopeSkeleton.isNConnected

-- products.z2.diagonal (formalized)

#check @TopBounds.SphereProduct.ind_prod
/-- info: 'TopBounds.SphereProduct.ind_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.ind_prod

#check @TopBounds.SphereProduct.coind_prod
/-- info: 'TopBounds.SphereProduct.coind_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.coind_prod

#check @TopBounds.SphereProduct.ht_prod
/-- info: 'TopBounds.SphereProduct.ht_prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.ht_prod

-- products.z2k.criterion (formalized)

#check @TopBounds.SphereProduct.exists_zero
/-- info: 'TopBounds.SphereProduct.exists_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero

#check @TopBounds.SphereProduct.exists_zero_le
/-- info: 'TopBounds.SphereProduct.exists_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero_le

#check @TopBounds.SphereProduct.exists_zero_of_heights
/-- info: 'TopBounds.SphereProduct.exists_zero_of_heights' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero_of_heights

-- products.z2k.fh (partial)

#check @TopBounds.SphereProduct.index_spheres
/-- info: 'TopBounds.SphereProduct.index_spheres' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.index_spheres

#check @TopBounds.SphereProduct.exists_zero_of_not_mem_span
/-- info: 'TopBounds.SphereProduct.exists_zero_of_not_mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero_of_not_mem_span

#check @TopBounds.SphereProduct.exists_zero_regular
/-- info: 'TopBounds.SphereProduct.exists_zero_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero_regular

#check @TopBounds.SphereProduct.exists_zero_regular_of_admissibleOdd
/-- info: 'TopBounds.SphereProduct.exists_zero_regular_of_admissibleOdd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.exists_zero_regular_of_admissibleOdd

-- products.z2k.hopf (formalized)

#check @TopBounds.SphereProduct.hopf
/-- info: 'TopBounds.SphereProduct.hopf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.hopf

#check @TopBounds.SphereProduct.hopf3
/-- info: 'TopBounds.SphereProduct.hopf3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.hopf3

#check @TopBounds.SphereProduct.hopf_multi
/-- info: 'TopBounds.SphereProduct.hopf_multi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.hopf_multi

#check @TopBounds.SphereProduct.hopf_heights
/-- info: 'TopBounds.SphereProduct.hopf_heights' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.hopf_heights

#check @TopBounds.SphereProduct.ramos_mixed
/-- info: 'TopBounds.SphereProduct.ramos_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.ramos_mixed

#check @TopBounds.SphereProduct.hopf_conf₂
/-- info: 'TopBounds.SphereProduct.hopf_conf₂' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.SphereProduct.hopf_conf₂

-- rep-sphere.free.dold (formalized)

#check @TopBounds.RepSphere.exists_zero_of_free
/-- info: 'TopBounds.RepSphere.exists_zero_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.exists_zero_of_free

-- rep-sphere.sym.aks (formalized)

#check @TopBounds.RepSphere.exists_srMap
/-- info: 'TopBounds.RepSphere.exists_srMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.exists_srMap

-- rep-sphere.sym.volovikov (formalized)

#check @TopBounds.RepSphere.not_connGE
/-- info: 'TopBounds.RepSphere.not_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.not_connGE

#check @TopBounds.RepSphere.not_isNConnected
/-- info: 'TopBounds.RepSphere.not_isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.not_isNConnected

#check @TopBounds.RepSphere.exists_zero
/-- info: 'TopBounds.RepSphere.exists_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.exists_zero

-- rep-sphere.zpk.characters (formalized)

#check @TopBounds.RepSphere.exists_common_zero
/-- info: 'TopBounds.RepSphere.exists_common_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.exists_common_zero

#check @TopBounds.RepSphere.exists_common_zero_of_isNConnected
/-- info: 'TopBounds.RepSphere.exists_common_zero_of_isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RepSphere.exists_common_zero_of_isNConnected

-- rips-circle.conn (partial)

#check @TopBounds.RipsCircle.not_connGE
/-- info: 'TopBounds.RipsCircle.not_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.not_connGE

#check @TopBounds.RipsCircle.conn_lt
/-- info: 'TopBounds.RipsCircle.conn_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.conn_lt

-- rips-circle.z2.coind (formalized)

#check @TopBounds.RipsCircle.coind_eq
/-- info: 'TopBounds.RipsCircle.coind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.coind_eq

#check @TopBounds.RipsCircle.coindexGE
/-- info: 'TopBounds.RipsCircle.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.coindexGE

#check @TopBounds.RipsCircle.not_coindexGE
/-- info: 'TopBounds.RipsCircle.not_coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.not_coindexGE

-- rips-circle.z2.ind (formalized)

#check @TopBounds.RipsCircle.ind_eq
/-- info: 'TopBounds.RipsCircle.ind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.ind_eq

#check @TopBounds.RipsCircle.ind_le
/-- info: 'TopBounds.RipsCircle.ind_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.ind_le

#check @TopBounds.RipsCircle.indexLE
/-- info: 'TopBounds.RipsCircle.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsCircle.indexLE

-- rips-sphere.conn (partial)

#check @TopBounds.RipsSphere.connGE
/-- info: 'TopBounds.RipsSphere.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.connGE

#check @TopBounds.RipsSphere.le_conn
/-- info: 'TopBounds.RipsSphere.le_conn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.le_conn

#check @TopBounds.RipsSphere.isConnBelow
/-- info: 'TopBounds.RipsSphere.isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.isConnBelow

#check @TopBounds.RipsSphere.not_connGE
/-- info: 'TopBounds.RipsSphere.not_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.not_connGE

#check @TopBounds.RipsSphere.conn_lt
/-- info: 'TopBounds.RipsSphere.conn_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.conn_lt

#check @TopBounds.RipsSphere.exists_conn_lt_conn
/-- info: 'TopBounds.RipsSphere.exists_conn_lt_conn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.exists_conn_lt_conn

-- rips-sphere.z2.odd-upper (formalized)

#check @TopBounds.RipsSphere.indexLE
/-- info: 'TopBounds.RipsSphere.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.indexLE

#check @TopBounds.RipsSphere.ind_le_of_positive
/-- info: 'TopBounds.RipsSphere.ind_le_of_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.ind_le_of_positive

-- rips-sphere.z2.sandwich (formalized)

#check @TopBounds.RipsSphere.le_coind
/-- info: 'TopBounds.RipsSphere.le_coind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.le_coind

#check @TopBounds.RipsSphere.ind_le
/-- info: 'TopBounds.RipsSphere.ind_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.ind_le

#check @TopBounds.RipsSphere.coindexGE
/-- info: 'TopBounds.RipsSphere.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.coindexGE

#check @TopBounds.RipsSphere.index_sandwich
/-- info: 'TopBounds.RipsSphere.index_sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.index_sandwich

-- rips-sphere.z2.simplex (formalized)

#check @TopBounds.RipsSphere.coindexGE_simplex
/-- info: 'TopBounds.RipsSphere.coindexGE_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.coindexGE_simplex

#check @TopBounds.RipsSphere.not_coindexGE_simplex
/-- info: 'TopBounds.RipsSphere.not_coindexGE_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.not_coindexGE_simplex

#check @TopBounds.RipsSphere.coind_eq_simplex
/-- info: 'TopBounds.RipsSphere.coind_eq_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.coind_eq_simplex

#check @TopBounds.RipsSphere.cnk_eq_simplexAngle
/-- info: 'TopBounds.RipsSphere.cnk_eq_simplexAngle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.RipsSphere.cnk_eq_simplexAngle

-- sarkaria.sym (formalized)

#check @TopBounds.Kneser.le_familyChromatic
/-- info: 'TopBounds.Kneser.le_familyChromatic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.le_familyChromatic

#check @TopBounds.Kneser.exists_tverberg_of_kgColorable
/-- info: 'TopBounds.Kneser.exists_tverberg_of_kgColorable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.exists_tverberg_of_kgColorable

#check @TopBounds.Kneser.sarkaria
/-- info: 'TopBounds.Kneser.sarkaria' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Kneser.sarkaria

-- schrijver.z2.ind (partial)

#check @TopBounds.BoxComplex.ind_le_schrijver
/-- info: 'TopBounds.BoxComplex.ind_le_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_le_schrijver

#check @TopBounds.BoxComplex.le_coind_schrijver
/-- info: 'TopBounds.BoxComplex.le_coind_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.le_coind_schrijver

#check @TopBounds.BoxComplex.ind_eq_schrijver
/-- info: 'TopBounds.BoxComplex.ind_eq_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_eq_schrijver

#check @TopBounds.BoxComplex.coind_eq_schrijver
/-- info: 'TopBounds.BoxComplex.coind_eq_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coind_eq_schrijver

#check @TopBounds.BoxComplex.ind_boxB_schrijver
/-- info: 'TopBounds.BoxComplex.ind_boxB_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ind_boxB_schrijver

#check @TopBounds.BoxComplex.coind_boxB_schrijver
/-- info: 'TopBounds.BoxComplex.coind_boxB_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.coind_boxB_schrijver

#check @TopBounds.BoxComplex.ht_boxB_schrijver
/-- info: 'TopBounds.BoxComplex.ht_boxB_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.ht_boxB_schrijver

#check @TopBounds.BoxComplex.chromaticNumber_schrijver_ge
/-- info: 'TopBounds.BoxComplex.chromaticNumber_schrijver_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.chromaticNumber_schrijver_ge

#check @TopBounds.BoxComplex.chromaticNumber_schrijver
/-- info: 'TopBounds.BoxComplex.chromaticNumber_schrijver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.BoxComplex.chromaticNumber_schrijver

-- sphere-cyclic.zp.gindex (partial)

#check @TopBounds.CyclicSphere.gIndex_eq
/-- info: 'TopBounds.CyclicSphere.gIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.CyclicSphere.gIndex_eq

#check @TopBounds.CyclicSphere.gIndex_eq_scalar
/-- info: 'TopBounds.CyclicSphere.gIndex_eq_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.CyclicSphere.gIndex_eq_scalar

-- sphere.conn (formalized)

#check @TopBounds.Sphere.conn_eq
/-- info: 'TopBounds.Sphere.conn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.conn_eq

#check @TopBounds.Sphere.connGE
/-- info: 'TopBounds.Sphere.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.connGE

#check @TopBounds.Sphere.not_connGE
/-- info: 'TopBounds.Sphere.not_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.not_connGE

-- sphere.z2.genus (formalized)

#check @TopBounds.Sphere.genus_eq
/-- info: 'TopBounds.Sphere.genus_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.genus_eq

#check @TopBounds.Sphere.genusLE
/-- info: 'TopBounds.Sphere.genusLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.genusLE

#check @TopBounds.Sphere.not_genusLE
/-- info: 'TopBounds.Sphere.not_genusLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.not_genusLE

-- sphere.z2.ht (formalized)

#check @TopBounds.Sphere.ht_eq
/-- info: 'TopBounds.Sphere.ht_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ht_eq

#check @TopBounds.Sphere.heightGE
/-- info: 'TopBounds.Sphere.heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.heightGE

#check @TopBounds.Sphere.heightLE
/-- info: 'TopBounds.Sphere.heightLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.heightLE

#check @TopBounds.Sphere.power_ne_zero_iff
/-- info: 'TopBounds.Sphere.power_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.power_ne_zero_iff

-- sphere.z2.ind (formalized)

#check @TopBounds.Sphere.ind_eq
/-- info: 'TopBounds.Sphere.ind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.ind_eq

#check @TopBounds.Sphere.coind_eq
/-- info: 'TopBounds.Sphere.coind_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.coind_eq

#check @TopBounds.Sphere.index_eq
/-- info: 'TopBounds.Sphere.index_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.index_eq

#check @TopBounds.Sphere.le_of_indexLE
/-- info: 'TopBounds.Sphere.le_of_indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.le_of_indexLE

#check @TopBounds.Sphere.indexLE
/-- info: 'TopBounds.Sphere.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.indexLE

#check @TopBounds.Sphere.coindexGE
/-- info: 'TopBounds.Sphere.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Sphere.coindexGE

-- spin.z2.coind (formalized)

#check @TopBounds.Spin.le_coind
/-- info: 'TopBounds.Spin.le_coind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Spin.le_coind

#check @TopBounds.Spin.coindexGE
/-- info: 'TopBounds.Spin.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Spin.coindexGE

#check @TopBounds.Spin.le_ht
/-- info: 'TopBounds.Spin.le_ht' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Spin.le_ht

#check @TopBounds.Spin.heightGE
/-- info: 'TopBounds.Spin.heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Spin.heightGE

#check @TopBounds.Spin.power_ne_zero
/-- info: 'TopBounds.Spin.power_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Spin.power_ne_zero

-- stiefel.z2 (formalized)

#check @TopBounds.Stiefel.coindexGE
/-- info: 'TopBounds.Stiefel.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.coindexGE

#check @TopBounds.Stiefel.le_coind
/-- info: 'TopBounds.Stiefel.le_coind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.le_coind

#check @TopBounds.Stiefel.connGE
/-- info: 'TopBounds.Stiefel.connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.connGE

#check @TopBounds.Stiefel.indexLE
/-- info: 'TopBounds.Stiefel.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.indexLE

#check @TopBounds.Stiefel.ind_le
/-- info: 'TopBounds.Stiefel.ind_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.ind_le

-- stiefel.z2k (formalized)

#check @TopBounds.Stiefel.exists_zero
/-- info: 'TopBounds.Stiefel.exists_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.exists_zero

#check @TopBounds.Stiefel.exists_zero_fadellHusseini
/-- info: 'TopBounds.Stiefel.exists_zero_fadellHusseini' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.exists_zero_fadellHusseini

#check @TopBounds.Stiefel.exists_zero_le
/-- info: 'TopBounds.Stiefel.exists_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.exists_zero_le

#check @TopBounds.Stiefel.exists_zero_of_not_mem_span
/-- info: 'TopBounds.Stiefel.exists_zero_of_not_mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Stiefel.exists_zero_of_not_mem_span

-- thickening-circle.conn (partial)

#check @TopBounds.Thickening.not_connGE_circle
/-- info: 'TopBounds.Thickening.not_connGE_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.not_connGE_circle

#check @TopBounds.Thickening.conn_lt_circle
/-- info: 'TopBounds.Thickening.conn_lt_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.conn_lt_circle

-- thickening-circle.z2 (formalized)

#check @TopBounds.Thickening.ind_eq_circle
/-- info: 'TopBounds.Thickening.ind_eq_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.ind_eq_circle

#check @TopBounds.Thickening.indexLE_circle
/-- info: 'TopBounds.Thickening.indexLE_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.indexLE_circle

#check @TopBounds.Thickening.coindexGE_circle
/-- info: 'TopBounds.Thickening.coindexGE_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.coindexGE_circle

-- thickening-sphere.z2 (formalized)

#check @TopBounds.Thickening.coind_le_ind_le
/-- info: 'TopBounds.Thickening.coind_le_ind_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.coind_le_ind_le

#check @TopBounds.Thickening.coindexGE
/-- info: 'TopBounds.Thickening.coindexGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.coindexGE

#check @TopBounds.Thickening.indexLE
/-- info: 'TopBounds.Thickening.indexLE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.indexLE

#check @TopBounds.Thickening.oddSphereMap_of_positive
/-- info: 'TopBounds.Thickening.oddSphereMap_of_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.Thickening.oddSphereMap_of_positive

-- tverberg-test.sym.ozaydin (formalized)

#check @TopBounds.DeletedJoin.not_exists_srMap
/-- info: 'TopBounds.DeletedJoin.not_exists_srMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.not_exists_srMap

#check @TopBounds.DeletedJoin.exists_cyclic_map
/-- info: 'TopBounds.DeletedJoin.exists_cyclic_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.exists_cyclic_map

-- vkf.sym (formalized)

#check @TopBounds.DeletedJoin.exists_disjFaces
/-- info: 'TopBounds.DeletedJoin.exists_disjFaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.exists_disjFaces

#check @TopBounds.DeletedJoin.exists_disjFaces_mul
/-- info: 'TopBounds.DeletedJoin.exists_disjFaces_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopBounds.DeletedJoin.exists_disjFaces_mul
