import TopComb.Nerve.StrongCoreUnique

/-! # Axiom audit of the library: uniqueness of the core of a simplicial complex

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/StrongCoreUnique.lean`. -/

#check TopComb.FacetNerve.dominates_iff_forall_facet
/-- info: 'TopComb.FacetNerve.dominates_iff_forall_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.dominates_iff_forall_facet

#check TopComb.FacetNerve.exists_iso_of_sameStrongHomotopyType
/-- info: 'TopComb.FacetNerve.exists_iso_of_sameStrongHomotopyType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.exists_iso_of_sameStrongHomotopyType

#check TopComb.FacetNerve.exists_iso_of_strongCollapse
/-- info: 'TopComb.FacetNerve.exists_iso_of_strongCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.exists_iso_of_strongCollapse

#check TopComb.FacetNerve.exists_isIrreducible_strongCollapse
/-- info: 'TopComb.FacetNerve.exists_isIrreducible_strongCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetNerve.exists_isIrreducible_strongCollapse
