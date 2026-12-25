import TopComb.Connectivity.CliqueHomology
import TopComb.Simplicial.Homology.ColorfulFace

/-! # Axiom audit of the library: homology of clique complexes and colorful faces

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CliqueHomology.lean`. -/

#check TopComb.SetChain.exists_face_image_eq_univ
/-- info: 'TopComb.SetChain.exists_face_image_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.exists_face_image_eq_univ

#check TopComb.SetChain.exists_colorful_clique
/-- info: 'TopComb.SetChain.exists_colorful_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.exists_colorful_clique

#check TopComb.CliqueConn.isConnBelow_cliqueComplex_of_commonNbr
/-- info: 'TopComb.CliqueConn.isConnBelow_cliqueComplex_of_commonNbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliqueConn.isConnBelow_cliqueComplex_of_commonNbr

#check TopComb.CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr
/-- info: 'TopComb.CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CliqueConn.isZero_singularHomology_cliqueComplex_of_commonNbr

#check TopComb.SetChain.hZero_cliqueFaces_of_commonNbr
/-- info: 'TopComb.SetChain.hZero_cliqueFaces_of_commonNbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_cliqueFaces_of_commonNbr
