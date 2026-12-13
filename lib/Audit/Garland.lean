import TopComb.Simplicial.Homology.SetChains
import TopComb.Simplicial.Homology.Bridge
import TopComb.Simplicial.Garland
/-! # Axiom audit of the library: set-indexed simplicial chains and Garland's method

Prints the main results of `TopComb/Simplicial/Homology/` and `TopComb/Simplicial/Garland.lean`
(the vanishing of reduced homology of set-indexed chains, its comparison with TauCeti's ordered
chains and with singular homology, the change of coefficients, the Betti number inequality, and
Garland's method) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/Garland.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

#check @TopComb.SetChain.bd_bd
/-- info: 'TopComb.SetChain.bd_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd_bd

#check @TopComb.SetChain.hZero_rat_of_cocycle_real
/-- info: 'TopComb.SetChain.hZero_rat_of_cocycle_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_rat_of_cocycle_real

#check @TopComb.SetChain.hZero_rat_of_hZero_int
/-- info: 'TopComb.SetChain.hZero_rat_of_hZero_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.hZero_rat_of_hZero_int

#check @TopComb.SetChain.not_hZero_of_card_lt
/-- info: 'TopComb.SetChain.not_hZero_of_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.not_hZero_of_card_lt

#check @TopComb.SetChain.isZero_homology_iff_hZero
/-- info: 'TopComb.SetChain.isZero_homology_iff_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.isZero_homology_iff_hZero

#check @TopComb.SetChain.isZero_singularHomology_iff_hZero
/-- info: 'TopComb.SetChain.isZero_singularHomology_iff_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.isZero_singularHomology_iff_hZero

#check @TopComb.Spectral.hasGap_gap
/-- info: 'TopComb.Spectral.hasGap_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_gap

#check @TopComb.Spectral.hasGap_iff_le_gap
/-- info: 'TopComb.Spectral.hasGap_iff_le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Spectral.hasGap_iff_le_gap

#check @TopComb.SetChain.garland_cocycle
/-- info: 'TopComb.SetChain.garland_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.garland_cocycle

#check @TopComb.SetChain.garland
/-- info: 'TopComb.SetChain.garland' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.garland

#check @TopComb.SetChain.garland_gap
/-- info: 'TopComb.SetChain.garland_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.garland_gap
