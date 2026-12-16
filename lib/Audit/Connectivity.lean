import TopComb.Combinatorics.Chessboard.Connectivity
import TopComb.Connectivity.AugChains
import TopComb.Connectivity.Bridge
import TopComb.Connectivity.Glue
import TopComb.Connectivity.GlueComplex
import TopComb.Connectivity.GlueCover
import TopComb.Connectivity.IJoin
import TopComb.Connectivity.Join
import TopComb.Connectivity.JoinChains
import TopComb.Connectivity.JoinLow
import TopComb.Connectivity.Polyhedron
import TopComb.Connectivity.TensorConn
import TopComb.Connectivity.ArrangementComplement
import TopComb.Connectivity.Configuration
import TopComb.Connectivity.DeletedProduct
import TopComb.Connectivity.GlueConnGE
import TopComb.Homotopy.LineRetract
/-! # Axiom audit of the library: gluing and the connectivity of joins

Prints the gluing lemma for connectivity (open covers of spaces and unions of subcomplexes), the
connectivity of joins of simplicial complexes and of iterated joins, and the bridges between
connectivity and integral homology they rest on, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Connectivity.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Reduced homology of an `IsConnBelow (k + 1)` space vanishes in degrees `≤ k`
-- (Connectivity/Bridge.lean).
#check TopComb.IsConnBelow.isZero_reducedHomology

/-- info: 'TopComb.IsConnBelow.isZero_reducedHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConnBelow.isZero_reducedHomology

-- Hurewicz assembly: simply connected with vanishing homology in degrees `2, …, n + 1`
-- (Connectivity/Bridge.lean).
#check TopComb.isConnBelow_add_two_of_homology

/-- info: 'TopComb.isConnBelow_add_two_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_add_two_of_homology

-- Gluing along an open cover (Connectivity/Glue.lean).
#check TopComb.isConnBelow_of_isOpen_cover

/-- info: 'TopComb.isConnBelow_of_isOpen_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_of_isOpen_cover

-- Gluing of polyhedra, Lemma 2.2 of arXiv:2005.05251 (Connectivity/GlueComplex.lean).
#check TopComb.isConnBelow_poly_sup

/-- info: 'TopComb.isConnBelow_poly_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_sup

-- Iterated gluing of polyhedra (Connectivity/GlueComplex.lean).
#check TopComb.isConnBelow_poly_chain

/-- info: 'TopComb.isConnBelow_poly_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_chain

-- Gluing for the whole realization (Connectivity/GlueComplex.lean).
#check TopComb.isConnBelow_realization_of_sup

/-- info: 'TopComb.isConnBelow_realization_of_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_realization_of_sup

-- The polyhedron of a cone is contractible (Connectivity/Polyhedron.lean).
#check TopComb.contractibleSpace_poly_of_isCone

/-- info: 'TopComb.contractibleSpace_poly_of_isCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_poly_of_isCone

-- Invariance under injective relabeling (Connectivity/Polyhedron.lean).
#check TopComb.isConnBelow_poly_relabel

/-- info: 'TopComb.isConnBelow_poly_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_relabel

-- Connectivity kills the low homology of the augmented chains (Connectivity/AugChains.lean).
#check TopComb.isZero_augChains_homology

/-- info: 'TopComb.isZero_augChains_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_augChains_homology

-- Augmented simplicial homology is singular homology of the realization
-- (Connectivity/AugChains.lean).
#check TopComb.augChainsHomologyIso

/-- info: 'TopComb.augChainsHomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augChainsHomologyIso

-- The augmented chains of a join are the tensor product of those of the factors
-- (Connectivity/JoinChains.lean).
#check TopComb.augChainsJoinIso

/-- info: 'TopComb.augChainsJoinIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.augChainsJoinIso

-- Connectivity of tensor products of chain complexes, from the Kunneth sequence
-- (Connectivity/TensorConn.lean).
#check TopComb.isZero_homology_tensorObj_succ

/-- info: 'TopComb.isZero_homology_tensorObj_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_homology_tensorObj_succ

-- The join of two nonempty complexes is path-connected (Connectivity/JoinLow.lean).
#check TopComb.isConnBelow_one_join

/-- info: 'TopComb.isConnBelow_one_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_one_join

-- Simple connectivity of `K ∗ R` for path-connected `K` (Connectivity/JoinLow.lean).
#check TopComb.isConnBelow_two_poly_join

/-- info: 'TopComb.isConnBelow_two_poly_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_two_poly_join

-- Simple connectivity of the join, left factor path-connected (Connectivity/JoinLow.lean).
#check TopComb.isConnBelow_two_join_of_left

/-- info: 'TopComb.isConnBelow_two_join_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_two_join_of_left

-- Connectivity of joins, Lemma 2.1 of arXiv:2005.05251 as an inequality
-- (Connectivity/Join.lean).
#check TopComb.isConnBelow_join

/-- info: 'TopComb.isConnBelow_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_join

-- The `IsNConnected` form (Connectivity/Join.lean).
#check TopComb.isNConnected_join

/-- info: 'TopComb.isNConnected_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNConnected_join

-- Connectivity of joins of polyhedra of precomplexes (Connectivity/Join.lean).
#check TopComb.isConnBelow_poly_join

/-- info: 'TopComb.isConnBelow_poly_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_join

-- A connected 1-skeleton gives a path-connected realization (Connectivity/Join.lean).
#check TopComb.isConnBelow_one_of_connected_graph

/-- info: 'TopComb.isConnBelow_one_of_connected_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_one_of_connected_graph

-- The join of discrete complexes is TauCeti's indexed join (Connectivity/IJoin.lean).
#check TopComb.iJoin_bot

/-- info: 'TopComb.iJoin_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iJoin_bot

-- Connectivity of joins of families (Connectivity/IJoin.lean).
#check TopComb.isConnBelow_iJoin

/-- info: 'TopComb.isConnBelow_iJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iJoin

-- The step of Lemma 4.1 of arXiv:2005.05251 (Connectivity/IJoin.lean).
#check TopComb.isConnBelow_iJoin_const

/-- info: 'TopComb.isConnBelow_iJoin_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iJoin_const

-- Gluing along a finite cover whose intersections are suitably connected
-- (Connectivity/GlueCover.lean).
#check TopComb.isConnBelow_poly_biSup

/-- info: 'TopComb.isConnBelow_poly_biSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_biSup

-- The stars of the squares of one row cover the board
-- (Combinatorics/Chessboard/Connectivity.lean).
#check TopComb.Chessboard.rookPre_eq_biSup_rookStar

/-- info: 'TopComb.Chessboard.rookPre_eq_biSup_rookStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.rookPre_eq_biSup_rookStar

-- Two or more stars of one row meet in a smaller chessboard complex.
#check TopComb.Chessboard.biInf_rookStar

/-- info: 'TopComb.Chessboard.biInf_rookStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.biInf_rookStar

-- Connectivity of chessboard complexes, for rook placements on given rows and columns.
#check TopComb.Chessboard.isConnBelow_poly_rookPre

/-- info: 'TopComb.Chessboard.isConnBelow_poly_rookPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Chessboard.isConnBelow_poly_rookPre

-- The chessboard complex sigmaCx r N 0 is the complex of rook placements.
#check TopComb.sigmaCx_zero_eq_rookPre

/-- info: 'TopComb.sigmaCx_zero_eq_rookPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCx_zero_eq_rookPre

-- Connectivity of chessboard complexes (Theorem 1.1 of arXiv:math/0409054).
#check TopComb.connGE_sigmaCx_zero

/-- info: 'TopComb.connGE_sigmaCx_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_sigmaCx_zero

-- General position: spheres in arrangement complements bound balls (Connectivity/ArrangementComplement.lean).
#check TopComb.Arrangement.nullhomotopic_of_arrangement

/-- info: 'TopComb.Arrangement.nullhomotopic_of_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Arrangement.nullhomotopic_of_arrangement

-- Connectivity of complements of affine arrangements (Connectivity/ArrangementComplement.lean).
#check TopComb.Arrangement.connGE_compl_arr

/-- info: 'TopComb.Arrangement.connGE_compl_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Arrangement.connGE_compl_arr

-- conn Conf_n(R^d) = d - 2 (Connectivity/Configuration.lean).
#check TopComb.Configuration.conn_conf

/-- info: 'TopComb.Configuration.conn_conf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Configuration.conn_conf

-- Deleted products of a simplex are (|V| - |C| - 1)-connected (Connectivity/DeletedProduct.lean).
#check TopComb.DeletedProduct.connGE_DP

/-- info: 'TopComb.DeletedProduct.connGE_DP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.connGE_DP

-- (Delta_N)^(xr)_Delta is (N - r)-connected (Connectivity/DeletedProduct.lean).
#check TopComb.DeletedProduct.connGE_X

/-- info: 'TopComb.DeletedProduct.connGE_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DeletedProduct.connGE_X

-- The gluing lemma for open covers in the ConnGE form (Connectivity/GlueConnGE.lean).
#check TopComb.connGE_of_isOpen_cover

/-- info: 'TopComb.connGE_of_isOpen_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_of_isOpen_cover

-- Straight-line deformation retractions are homotopy equivalences (Homotopy/LineRetract.lean).
#check TopComb.nonempty_homotopyEquiv_of_lineRetract

/-- info: 'TopComb.nonempty_homotopyEquiv_of_lineRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_of_lineRetract
