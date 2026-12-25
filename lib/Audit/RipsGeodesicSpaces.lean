import TopComb.Rips.GeodesicSpaces

/-! # Axiom audit: Vietoris–Rips complexes of geodesic spaces

Prints the main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). -/

#check TopComb.Nerve.nonempty_homotopyEquiv_of_relation
/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_of_relation

#check TopComb.Nerve.nonempty_homotopyEquiv_realization_of_relation
/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_realization_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_realization_of_relation

#check TopComb.Rips.HasShortGeodesics.exists_isCrushing
/-- info: 'TopComb.Rips.HasShortGeodesics.exists_isCrushing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.HasShortGeodesics.exists_isCrushing

#check TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics
/-- info: 'TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics
