import TopComb.Connectivity.CompactSubsets
import TopComb.Rips.Hausmann
/-! # Axiom audit of the library: Hausmann's theorem

Prints the criterion for contractibility from compact subsets with null-homotopic inclusions
(with Whitehead's theorem), the CW type of weak realizations, and Hausmann's theorem on
Vietoris–Rips complexes of crushable spaces, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Hausmann.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Contractibility from compact subsets (Connectivity/CompactSubsets.lean).
#check TopComb.contractibleSpace_of_isCompact_subset_nullhomotopic

/-- info: 'TopComb.contractibleSpace_of_isCompact_subset_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_isCompact_subset_nullhomotopic

-- Weak realizations have CW type (Rips/Hausmann.lean).
#check TopComb.cwType_realization

/-- info: 'TopComb.cwType_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cwType_realization

-- Contractible realizations from finite vertex restrictions (Rips/Hausmann.lean).
#check TopComb.contractibleSpace_realization_of_nullhomotopic

/-- info: 'TopComb.contractibleSpace_realization_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_realization_of_nullhomotopic

-- Hausmann's theorem: Rips complexes of crushable spaces (Rips/Hausmann.lean).
#check TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing

/-- info: 'TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing
