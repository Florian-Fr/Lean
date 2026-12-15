import TopComb.Connectivity.NerveConn
import TopComb.Connectivity.CliqueConn
/-! # Axiom audit of the library: the nerve theorem for connectivity and clique complexes

Prints the case of Björner's nerve theorem for connectivity used in arXiv:2210.11316 (Theorem 13),
Meshulam's theorem, Kahle's Lemma 4.2 in the symmetric form of Lemma 12 of arXiv:2210.11316, the
connectivity of induced subcomplexes of the boundary of a cross-polytope (Claim 14), the removal
of a dominated vertex of a clique complex by collapses, and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/NerveConnectivity.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Nerve theorem for unions with an antipodal pairing (Connectivity/NerveConn.lean).
#check TopComb.isConnBelow_poly_biSup_of_antiRel

/-- info: 'TopComb.isConnBelow_poly_biSup_of_antiRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_biSup_of_antiRel

-- Intersections of closed stars in a clique complex (Connectivity/CliqueConn.lean).
#check TopComb.CliqueConn.biInf_star_cases

/-- info: 'TopComb.CliqueConn.biInf_star_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliqueConn.biInf_star_cases

-- Meshulam's theorem (Connectivity/CliqueConn.lean).
#check TopComb.isConnBelow_cliqueCx_meshulam

/-- info: 'TopComb.isConnBelow_cliqueCx_meshulam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_meshulam

-- Kahle's Lemma 4.2, symmetric form (Connectivity/CliqueConn.lean).
#check TopComb.isConnBelow_cliqueCx_of_commonNbhd

/-- info: 'TopComb.isConnBelow_cliqueCx_of_commonNbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_commonNbhd

-- Induced subcomplexes of the boundary of a cross-polytope (Connectivity/CliqueConn.lean).
#check TopComb.isConnBelow_cliqueCx_of_adj_iff

/-- info: 'TopComb.isConnBelow_cliqueCx_of_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_adj_iff

-- Connected graphs give path-connected clique complexes (Connectivity/CliqueConn.lean).
#check TopComb.isConnBelow_one_cliqueCx_of_connected

/-- info: 'TopComb.isConnBelow_one_cliqueCx_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_one_cliqueCx_of_connected

-- A dominated vertex is removed by collapses (Connectivity/CliqueConn.lean).
#check TopComb.CliqueConn.cliqueCx_collapsesTo_diff

/-- info: 'TopComb.CliqueConn.cliqueCx_collapsesTo_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliqueConn.cliqueCx_collapsesTo_diff
