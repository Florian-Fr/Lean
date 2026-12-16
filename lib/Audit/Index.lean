import TopComb.Index.BoxComplex
import TopComb.Index.Connectivity
import TopComb.Index.Sphere
import TopComb.Rips.Coindex
import TopComb.Rips.CoverIndex
import TopComb.Rips.CircleIndex
import TopComb.Rips.SphereConn
import TopComb.Connectivity.CompactSubsets
import TopComb.Rips.Critical.CircleUpper
import TopComb.Rips.Critical.SimplexThreshold
import TopComb.Index.GIndex
import TopComb.Index.CyclicSphere

/-! # Axiom audit of the library: the Z/2-index, box and Vietoris–Rips complexes

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Index.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

/-! ## From arXiv:2609.10402

General results of the formalization of arXiv:2609.10402 (`papers/2609.10402`), moved here
with their guards from that paper's `Audit.lean`. -/

-- Borsuk–Ulam: the antipodal d-sphere has index d ([2609.10402, §2]; Index/Sphere.lean).
#check TopComb.index_sphere

/-- info: 'TopComb.index_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.index_sphere

-- The upper bound: the inclusion `S^d ⊆ ℝᵈ⁺¹` (Index/Sphere.lean).
#check TopComb.indexLE_antipode

/-- info: 'TopComb.indexLE_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.indexLE_antipode

-- Borsuk–Ulam for a coindex bound: every map X → ℝ^d has f x = f (τ x) (Index/Sphere.lean).
#check TopComb.CoindexGE.exists_eq

/-- info: 'TopComb.CoindexGE.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.CoindexGE.exists_eq

-- Borsuk–Ulam for `d`-connected spaces with an involution (§4 of arXiv:2210.11316;
-- Index/Connectivity.lean).
#check TopComb.ConnectedCover.exists_eq_of_connectedBelow

/-- info: 'TopComb.ConnectedCover.exists_eq_of_connectedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ConnectedCover.exists_eq_of_connectedBelow

-- Box complexes of graphs: χ ≥ ind + 1 ≥ coind + 1 ≥ ω ([2609.10402, §5.4]; Index/BoxComplex.lean).
#check TopComb.BoxComplex.coloring_index
#check TopComb.BoxComplex.index_le_colors
#check TopComb.BoxComplex.clique_coindex
#check TopComb.BoxComplex.cliqueNum_coindex

/-- info: 'TopComb.BoxComplex.coloring_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.coloring_index

/-- info: 'TopComb.BoxComplex.index_le_colors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.index_le_colors

/-- info: 'TopComb.BoxComplex.clique_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.clique_coindex

/-- info: 'TopComb.BoxComplex.cliqueNum_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.cliqueNum_coindex

-- Vietoris–Rips complexes of spheres: the Adams–Bush–Frick bounds ([2609.10402, §5.6];
-- Rips/Coindex.lean, Rips/CoverIndex.lean).
#check TopComb.Rips.packing_coindex
#check TopComb.Rips.packing_covering_sandwich
#check TopComb.Rips.index_le_covering

/-- info: 'TopComb.Rips.packing_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packing_coindex

/-- info: 'TopComb.Rips.packing_covering_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packing_covering_sandwich

/-- info: 'TopComb.Rips.index_le_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.index_le_covering

-- An odd map VR(S^1; r) -> S^{2l+1} (Rips/CircleIndex.lean) and the connectivity of
-- VR(S^n; pi - delta), Adams-Bush-Virk (Rips/SphereConn.lean).
#check TopComb.Rips.indexLE_vr_circle
#check TopComb.Rips.isConnBelow_vr_sphere
#check TopComb.isConnBelow_of_isCompact_subset
#check TopComb.Rips.exists_pos_not_cover

/-- info: 'TopComb.Rips.indexLE_vr_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.indexLE_vr_circle

/-- info: 'TopComb.Rips.isConnBelow_vr_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.isConnBelow_vr_sphere

/-- info: 'TopComb.isConnBelow_of_isCompact_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnBelow_of_isCompact_subset

/-- info: 'TopComb.Rips.exists_pos_not_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.exists_pos_not_cover

-- The circle critical scales c_{1,2l} = c_{1,2l+1} = 2 pi l/(2l+1), Theorem 5.1 of arXiv:2301.00246 (Rips/Critical/CircleUpper.lean).
#check TopComb.Rips.cnk_circle

/-- info: 'TopComb.Rips.cnk_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.cnk_circle

-- The regular simplex thresholds c_{n,n+1} = c_{n,n+2}, Theorem 5.2 of arXiv:2301.00246 (Rips/Critical/SimplexThreshold.lean).
#check TopComb.Rips.cnk_simplex

/-- info: 'TopComb.Rips.cnk_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.cnk_simplex

-- The G-index of E_nG is n (Index/GIndex.lean).
#check TopComb.GIndex.gIndex_E

/-- info: 'TopComb.GIndex.gIndex_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.gIndex_E

-- Dold: a nonempty k-connected G-space has G-index > k (Index/GIndex.lean).
#check TopComb.GIndex.natCast_lt_gIndex_of_isConnBelow

/-- info: 'TopComb.GIndex.natCast_lt_gIndex_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.natCast_lt_gIndex_of_isConnBelow

-- Dold in the form ind_G X >= k + 1 (Index/GIndex.lean).
#check TopComb.GIndex.natCast_succ_le_gIndex_of_isConnBelow

/-- info: 'TopComb.GIndex.natCast_succ_le_gIndex_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GIndex.natCast_succ_le_gIndex_of_isConnBelow

-- The Z/p-index of S(C^(m+1)), scalar action, from the diagonal one (Index/CyclicSphere.lean).
#check TopComb.CyclicSphere.gIndex_sphere

/-- info: 'TopComb.CyclicSphere.gIndex_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSphere.gIndex_sphere

-- The Z/p-index of S(C^(m+1)), free diagonal actions (Index/CyclicSphere.lean).
#check TopComb.CyclicSphere.gIndex_sphereW

/-- info: 'TopComb.CyclicSphere.gIndex_sphereW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSphere.gIndex_sphereW
