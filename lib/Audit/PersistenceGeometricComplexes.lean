import TopComb.Persistence.GeometricComplexes
import TopComb.Rips.InfiniteHomology

/-! # Axiom audit: stability of Dowker, Čech, witness and Rips filtrations

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PersistenceGeometricComplexes.lean`. -/

#check TopComb.Persistence.multivaluedHomologyMap_eq
/-- info: 'TopComb.Persistence.multivaluedHomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.multivaluedHomologyMap_eq

#check TopComb.Persistence.multivaluedHomologyMap_mono
/-- info: 'TopComb.Persistence.multivaluedHomologyMap_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.multivaluedHomologyMap_mono

#check TopComb.Persistence.multivaluedHomologyMap_comp
/-- info: 'TopComb.Persistence.multivaluedHomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.multivaluedHomologyMap_comp

#check TopComb.Persistence.interleavingOfCorrespondence
/-- info: 'TopComb.Persistence.interleavingOfCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.interleavingOfCorrespondence

#check TopComb.Persistence.dowkerInterleaving
/-- info: 'TopComb.Persistence.dowkerInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.dowkerInterleaving

#check TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex
/-- info: 'TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.nonempty_homotopyEquiv_dowkerComplex

#check TopComb.Persistence.nonempty_interleaving_ambientCech
/-- info: 'TopComb.Persistence.nonempty_interleaving_ambientCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.nonempty_interleaving_ambientCech

#check TopComb.Persistence.witnessInterleaving
/-- info: 'TopComb.Persistence.witnessInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.witnessInterleaving

#check TopComb.Persistence.nonempty_interleaving_witness
/-- info: 'TopComb.Persistence.nonempty_interleaving_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.nonempty_interleaving_witness

#check TopComb.Persistence.ripsInterleaving
/-- info: 'TopComb.Persistence.ripsInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.ripsInterleaving

#check TopComb.Persistence.functionRipsInterleaving
/-- info: 'TopComb.Persistence.functionRipsInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.functionRipsInterleaving

#check TopComb.Persistence.functionRipsBifiltrationInterleaving
/-- info: 'TopComb.Persistence.functionRipsBifiltrationInterleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Persistence.functionRipsBifiltrationInterleaving

#check TopComb.card_le_rank_homology_one_of_isolatedEdges
/-- info: 'TopComb.card_le_rank_homology_one_of_isolatedEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_rank_homology_one_of_isolatedEdges

#check TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe
/-- info: 'TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_continuum_le_rank_homology_vietorisRipsLe

#check TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt
/-- info: 'TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_totallyBounded_aleph0_le_rank_homology_vietorisRipsLt
