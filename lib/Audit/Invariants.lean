import TopComb.Index.Invariants
import TopComb.Index.Height
import TopComb.Index.Conn
import TopComb.Index.Relations
import TopComb.Index.GroupRelations
import TopComb.Index.Use
import TopComb.Index.Genus
import TopComb.Index.Spaces
import TopComb.Index.BierSphere
import TopComb.Index.EmbeddingTest
import TopComb.Index.JoinBounds
import TopComb.Index.BoxComplexJoin

/-! # Axiom audit of the library: the uniform ℤ/2-invariants

Prints the uniform API for the ℤ/2-index, coindex, Stiefel–Whitney height and connectivity, the
relations between these invariants and the lemmas that turn bounds into statements about maps,
zeros and covers, and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Invariants.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Index bounds are monotone in the dimension (Index/Invariants.lean).
#check TopComb.IndexLE.mono

/-- info: 'TopComb.IndexLE.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexLE.mono

-- Borsuk–Ulam for an involution: coindex at most index (Index/Invariants.lean).
#check TopComb.CoindexGE.le_of_indexLE

/-- info: 'TopComb.CoindexGE.le_of_indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoindexGE.le_of_indexLE

-- An involution as an action of `ℤˣ`, bridge for the index (Index/Invariants.lean).
#check TopComb.Z2.indexLE_ofInvolution_iff

/-- info: 'TopComb.Z2.indexLE_ofInvolution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_ofInvolution_iff

-- Bridge for the coindex (Index/Invariants.lean).
#check TopComb.Z2.coindexGE_ofInvolution_iff

/-- info: 'TopComb.Z2.coindexGE_ofInvolution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_ofInvolution_iff

-- `ind X ≤ d` iff `Z2.IndexLE X d` (Index/Invariants.lean).
#check TopComb.Z2.ind_le_iff

/-- info: 'TopComb.Z2.ind_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_le_iff

-- `d ≤ ind X` (Index/Invariants.lean).
#check TopComb.Z2.natCast_le_ind_iff

/-- info: 'TopComb.Z2.natCast_le_ind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.natCast_le_ind_iff

-- `d ≤ coind X` iff `Z2.CoindexGE X d` (Index/Invariants.lean).
#check TopComb.Z2.le_coind_iff

/-- info: 'TopComb.Z2.le_coind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.le_coind_iff

-- The orbit map of a free ℤ/2-space is a principal cover (Index/Height.lean).
#check TopComb.Z2.isQuotientCoveringMap_orbitMap

/-- info: 'TopComb.Z2.isQuotientCoveringMap_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.isQuotientCoveringMap_orbitMap

-- The height through any principal cover (Index/Height.lean).
#check TopComb.Z2.heightGE_iff_of_cover

/-- info: 'TopComb.Z2.heightGE_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_iff_of_cover

-- Upper height bounds through any principal cover (Index/Height.lean).
#check TopComb.Z2.heightLE_iff_of_cover

/-- info: 'TopComb.Z2.heightLE_iff_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_iff_of_cover

-- Index bounds height (Index/Height.lean).
#check TopComb.Z2.IndexLE.heightLE

/-- info: 'TopComb.Z2.IndexLE.heightLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.IndexLE.heightLE

-- `ht X ≤ d` is the negation of `ht X ≥ d + 1` (Index/Height.lean).
#check TopComb.Z2.heightLE_iff_not_heightGE

/-- info: 'TopComb.Z2.heightLE_iff_not_heightGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_iff_not_heightGE

-- `d ≤ ht X` iff `Z2.HeightGE X d` (Index/Height.lean).
#check TopComb.Z2.le_ht_iff

/-- info: 'TopComb.Z2.le_ht_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.le_ht_iff

-- `ht X ≤ d` iff `Z2.HeightLE X d` (Index/Height.lean).
#check TopComb.Z2.ht_le_iff

/-- info: 'TopComb.Z2.ht_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_le_iff

-- The height of a free involution through `OrbitCover.principal` (Index/Height.lean).
#check TopComb.Z2.heightGE_ofInvolution_iff

/-- info: 'TopComb.Z2.heightGE_ofInvolution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_ofInvolution_iff

-- `conn X ≥ n` is `IsNConnected n X` (Index/Conn.lean).
#check TopComb.connGE_natCast_iff

/-- info: 'TopComb.connGE_natCast_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_natCast_iff

-- `conn X ≥ n - 1` is `IsConnBelow n X` (Index/Conn.lean).
#check TopComb.connGE_sub_one_iff

/-- info: 'TopComb.connGE_sub_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_sub_one_iff

-- Bridge to `ConnectedCover.ConnectedBelow` (Index/Conn.lean).
#check TopComb.ConnGE.connectedBelow

/-- info: 'TopComb.ConnGE.connectedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnGE.connectedBelow

-- Connectivity below `d + 1` is `d`-connectedness (Index/Conn.lean).
#check TopComb.connectedBelow_succ_iff_isNConnected

/-- info: 'TopComb.connectedBelow_succ_iff_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedBelow_succ_iff_isNConnected

-- `k ≤ conn X` iff `ConnGE X k` (Index/Conn.lean).
#check TopComb.le_conn_iff

/-- info: 'TopComb.le_conn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_conn_iff

-- `conn X = -2` iff `X` is empty (Index/Conn.lean).
#check TopComb.conn_eq_neg_two_iff

/-- info: 'TopComb.conn_eq_neg_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conn_eq_neg_two_iff

-- Connectivity is a homotopy invariant (Index/Conn.lean).
#check TopComb.conn_congr

/-- info: 'TopComb.conn_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conn_congr

-- Borsuk–Ulam: `coind X ≤ ind X` (Index/Relations.lean).
#check TopComb.Z2.coind_le_ind

/-- info: 'TopComb.Z2.coind_le_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_le_ind

-- `ind S^d = d` (Index/Relations.lean).
#check TopComb.Z2.ind_sphere

/-- info: 'TopComb.Z2.ind_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_sphere

-- `coind S^d = d` (Index/Relations.lean).
#check TopComb.Z2.coind_sphere

/-- info: 'TopComb.Z2.coind_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_sphere

-- `ht S^d = d` (Index/Relations.lean).
#check TopComb.Z2.ht_sphere

/-- info: 'TopComb.Z2.ht_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_sphere

-- `coind ≤ ht` (Index/Relations.lean).
#check TopComb.Z2.CoindexGE.heightGE

/-- info: 'TopComb.Z2.CoindexGE.heightGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.CoindexGE.heightGE

-- `coind X ≤ ht X` (Index/Relations.lean).
#check TopComb.Z2.coind_le_ht

/-- info: 'TopComb.Z2.coind_le_ht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_le_ht

-- `ht X ≤ ind X` (Index/Relations.lean).
#check TopComb.Z2.ht_le_ind

/-- info: 'TopComb.Z2.ht_le_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_le_ind

-- `conn X ≥ d - 1` gives `coind X ≥ d` (Index/Relations.lean).
#check TopComb.ConnGE.coindexGE

/-- info: 'TopComb.ConnGE.coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnGE.coindexGE

-- Monotonicity of the index (Index/Relations.lean).
#check TopComb.Z2.ind_le_of_equivariantMap

/-- info: 'TopComb.Z2.ind_le_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_le_of_equivariantMap

-- Monotonicity of the coindex (Index/Relations.lean).
#check TopComb.Z2.coind_le_of_equivariantMap

/-- info: 'TopComb.Z2.coind_le_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_le_of_equivariantMap

-- Monotonicity of the height (Index/Relations.lean).
#check TopComb.Z2.ht_le_of_equivariantMap

/-- info: 'TopComb.Z2.ht_le_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_le_of_equivariantMap

-- The index is at most the dimension of a CW model of the orbit space (Index/Relations.lean).
#check TopComb.Z2.indexLE_of_cwModel

/-- info: 'TopComb.Z2.indexLE_of_cwModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_of_cwModel

-- The height is at most that dimension (Index/Relations.lean).
#check TopComb.Z2.heightLE_of_cwModel

/-- info: 'TopComb.Z2.heightLE_of_cwModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_of_cwModel

-- Invariant subspaces: index (Index/Relations.lean).
#check TopComb.Z2.ind_subMulAction_le

/-- info: 'TopComb.Z2.ind_subMulAction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_subMulAction_le

-- Invariant subspaces: coindex (Index/Relations.lean).
#check TopComb.Z2.coind_subMulAction_le

/-- info: 'TopComb.Z2.coind_subMulAction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_subMulAction_le

-- Invariant subspaces: height (Index/Relations.lean).
#check TopComb.Z2.ht_subMulAction_le

/-- info: 'TopComb.Z2.ht_subMulAction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_subMulAction_le

-- Products: `ind (X × Y) ≤ min (ind X) (ind Y)` (Index/Relations.lean).
#check TopComb.Z2.ind_prod_le

/-- info: 'TopComb.Z2.ind_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_prod_le

-- Products: `min (coind X) (coind Y) ≤ coind (X × Y)` (Index/Relations.lean).
#check TopComb.Z2.min_coind_le_coind_prod

/-- info: 'TopComb.Z2.min_coind_le_coind_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.min_coind_le_coind_prod

-- `S^a × S^b × [0,1] → S^(a+b+1)` is a quotient map (Index/JoinMaps.lean).
#check TopComb.SphereJoin.isQuotientMap_map

/-- info: 'TopComb.SphereJoin.isQuotientMap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereJoin.isQuotientMap_map

-- Coindex at least `a + b + 1` from maps on the sphere-join parameters (Index/JoinMaps.lean).
#check TopComb.coindexGE_of_sphereJoin

/-- info: 'TopComb.coindexGE_of_sphereJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindexGE_of_sphereJoin

-- `|K| × |L| × [0,1] → |K * L|` is a quotient map (Index/JoinRealization.lean).
#check TopComb.SimplicialJoin.isQuotientMap_point

/-- info: 'TopComb.SimplicialJoin.isQuotientMap_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialJoin.isQuotientMap_point

-- Index of a join quotient from index bounds of the factors (Index/JoinQuotient.lean).
#check TopComb.indexLE_of_joinQuotient

/-- info: 'TopComb.indexLE_of_joinQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_of_joinQuotient

-- Coindex of a join from coindex bounds of the factors (Index/JoinQuotient.lean).
#check TopComb.coindexGE_of_joinMap

/-- info: 'TopComb.coindexGE_of_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coindexGE_of_joinMap

-- Finite simplicial joins: `ind (K * L) ≤ a + b + 1` (Index/JoinBounds.lean).
#check TopComb.Z2.indexLE_join

/-- info: 'TopComb.Z2.indexLE_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_join

-- Finite simplicial joins: `coind (K * L) ≥ a + b + 1` (Index/JoinBounds.lean).
#check TopComb.Z2.coindexGE_join

/-- info: 'TopComb.Z2.coindexGE_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_join

-- Finite simplicial joins, numerical form of the index bound (Index/JoinBounds.lean).
#check TopComb.Z2.ind_join_succ_le

/-- info: 'TopComb.Z2.ind_join_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_join_succ_le

-- Finite simplicial joins, numerical form of the coindex bound (Index/JoinBounds.lean).
#check TopComb.Z2.le_coind_join_succ

/-- info: 'TopComb.Z2.le_coind_join_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.le_coind_join_succ

-- `B₀(G) × B₀(H) × [0,1] → B₀(G * H)` is a quotient map (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.isQuotientMap_joinPoint

/-- info: 'TopComb.BoxComplex.isQuotientMap_joinPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.isQuotientMap_joinPoint

-- Its fibers are those of the join (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.joinPoint_eq_iff

/-- info: 'TopComb.BoxComplex.joinPoint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.joinPoint_eq_iff

-- Index of the box complex of a join of graphs (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.indexLE_completeJoin

/-- info: 'TopComb.BoxComplex.indexLE_completeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.indexLE_completeJoin

-- Coindex of the box complex of a join of graphs (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.coindexGE_completeJoin

/-- info: 'TopComb.BoxComplex.coindexGE_completeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_completeJoin

-- `ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1` (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.ind_completeJoin_le

/-- info: 'TopComb.BoxComplex.ind_completeJoin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.ind_completeJoin_le

-- `coind B₀(G) + coind B₀(H) + 1 ≤ coind B₀(G * H)` (Index/BoxComplexJoin.lean).
#check TopComb.BoxComplex.le_coind_completeJoin

/-- info: 'TopComb.BoxComplex.le_coind_completeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.le_coind_completeJoin

-- Dold's theorem (Index/GroupRelations.lean).
#check TopComb.le_of_equivariantMap_freeCells

/-- info: 'TopComb.le_of_equivariantMap_freeCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_equivariantMap_freeCells

-- Dold's theorem, map form (Index/GroupRelations.lean).
#check TopComb.isEmpty_equivariantMap_of_connGE

/-- info: 'TopComb.isEmpty_equivariantMap_of_connGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_equivariantMap_of_connGE

-- Volovikov's theorem (Index/GroupRelations.lean).
#check TopComb.not_connGE_of_map_Wne

/-- info: 'TopComb.not_connGE_of_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_connGE_of_map_Wne

-- Volovikov's theorem for families of characters (Index/GroupRelations.lean).
#check TopComb.Volovikov.exists_common_zero_of_connGE

/-- info: 'TopComb.Volovikov.exists_common_zero_of_connGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Volovikov.exists_common_zero_of_connGE

-- Shellable complexes are highly connected (Index/GroupRelations.lean).
#check TopComb.connGE_of_isShellable

/-- info: 'TopComb.connGE_of_isShellable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_of_isShellable

-- No equivariant maps from coindex above index (Index/Use.lean).
#check TopComb.Z2.isEmpty_equivariantMap_of_lt

/-- info: 'TopComb.Z2.isEmpty_equivariantMap_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.isEmpty_equivariantMap_of_lt

-- No equivariant maps, numerical form (Index/Use.lean).
#check TopComb.Z2.isEmpty_equivariantMap_of_ind_lt_coind

/-- info: 'TopComb.Z2.isEmpty_equivariantMap_of_ind_lt_coind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.isEmpty_equivariantMap_of_ind_lt_coind

-- No equivariant maps from height above height (Index/Use.lean).
#check TopComb.Z2.isEmpty_equivariantMap_of_heightGE

/-- info: 'TopComb.Z2.isEmpty_equivariantMap_of_heightGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.isEmpty_equivariantMap_of_heightGE

-- Zeros of odd maps from coindex (Index/Use.lean).
#check TopComb.Z2.CoindexGE.exists_zero

/-- info: 'TopComb.Z2.CoindexGE.exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.CoindexGE.exists_zero

-- Zeros of odd maps from height (Index/Use.lean).
#check TopComb.Z2.HeightGE.exists_zero

/-- info: 'TopComb.Z2.HeightGE.exists_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.exists_zero

-- Coincidences `f x = f (-x)` (Index/Use.lean).
#check TopComb.Z2.CoindexGE.exists_eq_smul

/-- info: 'TopComb.Z2.CoindexGE.exists_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.CoindexGE.exists_eq_smul

-- Coincidences from height (Index/Use.lean).
#check TopComb.Z2.HeightGE.exists_eq_smul

/-- info: 'TopComb.Z2.HeightGE.exists_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.exists_eq_smul

-- Lyusternik–Shnirelman–Borsuk from coindex (Index/Use.lean).
#check TopComb.Z2.CoindexGE.exists_mem_smul_mem

/-- info: 'TopComb.Z2.CoindexGE.exists_mem_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.CoindexGE.exists_mem_smul_mem

-- Lyusternik–Shnirelman–Borsuk from height (Index/Use.lean).
#check TopComb.Z2.HeightGE.exists_mem_smul_mem

/-- info: 'TopComb.Z2.HeightGE.exists_mem_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.exists_mem_smul_mem

-- Zeros of `𝔖_r`-maps (Volovikov) (Index/Use.lean).
#check TopComb.exists_zero_of_connGE_of_map_W

/-- info: 'TopComb.exists_zero_of_connGE_of_map_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_zero_of_connGE_of_map_W

-- `χ(G) ≥ coind B₀(G) + 1` (Index/Use.lean).
#check TopComb.BoxComplex.coindexGE_succ_le_chromaticNumber

/-- info: 'TopComb.BoxComplex.coindexGE_succ_le_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_succ_le_chromaticNumber

-- `χ(G) ≥ ht B₀(G) + 1` (Index/Use.lean).
#check TopComb.BoxComplex.heightGE_succ_le_chromaticNumber

/-- info: 'TopComb.BoxComplex.heightGE_succ_le_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.heightGE_succ_le_chromaticNumber

-- The real-valued index and the predicate (Index/Invariants.lean).
#check TopComb.index_le_iff_indexLE

/-- info: 'TopComb.index_le_iff_indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.index_le_iff_indexLE

-- A coindex bound bounds the numerical coindex (Index/Invariants.lean).
#check TopComb.Z2.CoindexGE.le_coind

/-- info: 'TopComb.Z2.CoindexGE.le_coind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.CoindexGE.le_coind

-- A height bound bounds the numerical height (Index/Height.lean).
#check TopComb.Z2.HeightGE.le_ht

/-- info: 'TopComb.Z2.HeightGE.le_ht' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.le_ht

-- The involution of a flag complex is an involution (Index/Use.lean).
#check TopComb.FlagComplex.action_involutive

/-- info: 'TopComb.FlagComplex.action_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagComplex.action_involutive

-- The involution of a flag complex is continuous (Index/Use.lean).
#check TopComb.FlagComplex.continuous_action

/-- info: 'TopComb.FlagComplex.continuous_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagComplex.continuous_action

-- R11: a cover by n + 1 open sets with trivial double cover gives an odd map to S^n (Index/Genus.lean).
#check TopComb.Z2.GenusLE.indexLE

/-- info: 'TopComb.Z2.GenusLE.indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.GenusLE.indexLE

-- R11: an odd map to S^d gives a cover of genus at most d + 1 (Index/Genus.lean).
#check TopComb.Z2.IndexLE.genusLE

/-- info: 'TopComb.Z2.IndexLE.genusLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.IndexLE.genusLE

-- R11: the genus is the index plus one (Index/Genus.lean).
#check TopComb.Z2.genus_eq_succ_iff

/-- info: 'TopComb.Z2.genus_eq_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.genus_eq_succ_iff

-- The k-skeleton of the cross-polytope has index k (Index/Spaces.lean).
#check TopComb.Z2.ind_crossSkeleton

/-- info: 'TopComb.Z2.ind_crossSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_crossSkeleton

-- The k-skeleton of the cross-polytope has height k (Index/Spaces.lean).
#check TopComb.Z2.ht_crossSkeleton

/-- info: 'TopComb.Z2.ht_crossSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_crossSkeleton

-- The two-fold deleted join of a simplex has height N (Index/Spaces.lean).
#check TopComb.Z2.ht_simplexDeletedJoin

/-- info: 'TopComb.Z2.ht_simplexDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_simplexDeletedJoin

-- The deleted join of the n-skeleton of the (2n+2)-simplex has index at most 2n + 1 (Index/Spaces.lean).
#check TopComb.Z2.indexLE_skeletonDeletedJoin

/-- info: 'TopComb.Z2.indexLE_skeletonDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_skeletonDeletedJoin

-- The median of 2n + 3 numbers is odd (Index/BierSphere.lean).
#check TopComb.Z2.BierSphere.median_neg

/-- info: 'TopComb.Z2.BierSphere.median_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.BierSphere.median_neg

-- The deleted join of the n-skeleton of the (2n+2)-simplex has coindex at least 2n + 1 (Index/BierSphere.lean).
#check TopComb.Z2.coindexGE_skeletonDeletedJoin

/-- info: 'TopComb.Z2.coindexGE_skeletonDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_skeletonDeletedJoin

-- Its index is 2n + 1 (Index/BierSphere.lean).
#check TopComb.Z2.ind_skeletonDeletedJoin

/-- info: 'TopComb.Z2.ind_skeletonDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ind_skeletonDeletedJoin

-- Its coindex is 2n + 1 (Index/BierSphere.lean).
#check TopComb.Z2.coind_skeletonDeletedJoin

/-- info: 'TopComb.Z2.coind_skeletonDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_skeletonDeletedJoin

-- Its Stiefel-Whitney height is 2n + 1 (Index/BierSphere.lean).
#check TopComb.Z2.ht_skeletonDeletedJoin

/-- info: 'TopComb.Z2.ht_skeletonDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_skeletonDeletedJoin

-- Stiefel manifolds: coindex at least n - k (Index/Spaces.lean).
#check TopComb.Z2.coindexGE_stiefel

/-- info: 'TopComb.Z2.coindexGE_stiefel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_stiefel

-- Stiefel manifolds: index at most n - 1 (Index/Spaces.lean).
#check TopComb.Z2.indexLE_stiefel

/-- info: 'TopComb.Z2.indexLE_stiefel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_stiefel

-- Conf_2(R^(k+1)) has index at most k (Index/Spaces.lean).
#check TopComb.Z2.indexLE_confTwo

/-- info: 'TopComb.Z2.indexLE_confTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_confTwo

-- Conf_2(R^(k+1)) has coindex at least k (Index/Spaces.lean).
#check TopComb.Z2.coindexGE_confTwo

/-- info: 'TopComb.Z2.coindexGE_confTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coindexGE_confTwo

-- Boundaries of centrally symmetric convex bodies are antipodal spheres (Index/Spaces.lean).
#check TopComb.Z2.exists_equivariantMaps_symmFrontier

/-- info: 'TopComb.Z2.exists_equivariantMaps_symmFrontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.exists_equivariantMaps_symmFrontier

-- U7: an almost-embedding in R^d gives ind of the deleted join at most d (Index/EmbeddingTest.lean).
#check TopComb.Z2.indexLE_complexDeletedJoin_of_mem_aemb

/-- info: 'TopComb.Z2.indexLE_complexDeletedJoin_of_mem_aemb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.indexLE_complexDeletedJoin_of_mem_aemb

-- U7: index of the deleted join at least d + 1 rules out embeddings in R^d (Index/EmbeddingTest.lean).
#check TopComb.Z2.not_isEmbedding_of_not_indexLE

/-- info: 'TopComb.Z2.not_isEmbedding_of_not_indexLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_isEmbedding_of_not_indexLE

-- Further guards (2026-12-18).

#check TopComb.ConnGE.heightGE
/--
info: 'TopComb.ConnGE.heightGE' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnGE.heightGE
