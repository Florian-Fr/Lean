module

import TopComb.Rips.OpenSphere

/-! # Axiom audit of the library: open Vietoris–Rips complexes of spheres

Prints the principal statements of `TopComb.Rips.OpenSphere`
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). -/

#check @TopComb.Rips.exists_cover_iff_coveringRadius_le

/-- info: 'TopComb.Rips.exists_cover_iff_coveringRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_cover_iff_coveringRadius_le

#check @TopComb.Rips.exists_projective_cover_iff

/-- info: 'TopComb.Rips.exists_projective_cover_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_projective_cover_iff

#check @TopComb.Rips.le_conn_vietorisRips_geoSphere

/-- info: 'TopComb.Rips.le_conn_vietorisRips_geoSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.le_conn_vietorisRips_geoSphere

#check @TopComb.Rips.not_connGE_of_projective_cover

/-- info: 'TopComb.Rips.not_connGE_of_projective_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.not_connGE_of_projective_cover

#check @TopComb.Rips.conn_vietorisRips_geoSphere_lt

/-- info: 'TopComb.Rips.conn_vietorisRips_geoSphere_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.conn_vietorisRips_geoSphere_lt

#check @TopComb.Rips.coveringRadius_le_of_conn_eq

/-- info: 'TopComb.Rips.coveringRadius_le_of_conn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.coveringRadius_le_of_conn_eq

#check @TopComb.Rips.conn_vietorisRips_geoSphere_bounds

/-- info: 'TopComb.Rips.conn_vietorisRips_geoSphere_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.conn_vietorisRips_geoSphere_bounds

#check @TopComb.Rips.exists_conn_lt_conn_vietorisRips

/-- info: 'TopComb.Rips.exists_conn_lt_conn_vietorisRips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_conn_lt_conn_vietorisRips

#check @TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv

/-- info: 'TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv
