import SignRank.OrderTypes

/-! # Axiom audit: order types, labelled polytopes and set systems

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true AuditOrderTypes.lean`.

Sources: J. E. Goodman, R. Pollack, *Upper bounds for configurations and polytopes in ℝ^d*,
Discrete Comput. Geom. 1 (1986); N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set
systems and probabilistic communication complexity* (1985). -/

#check SignRank.ncard_chirotopes_le
#check SignRank.mem_faceSets_iff
#check SignRank.faceSets_eq_of_orderType_eq
#check SignRank.ncard_orderTypes_le_explicit
#check SignRank.ncard_orderTypes_le
#check SignRank.ncard_labelledPolytopes_le
#check SignRank.card_realizableMatrices_le_separations
#check SignRank.two_pow_le_entropy
#check SignRank.half_sub_lt_realizationDim

/-- info: 'SignRank.ncard_chirotopes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_chirotopes_le

/-- info: 'SignRank.mem_faceSets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.mem_faceSets_iff

/-- info: 'SignRank.faceSets_eq_of_orderType_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.faceSets_eq_of_orderType_eq

/-- info: 'SignRank.ncard_orderTypes_le_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_orderTypes_le_explicit

/-- info: 'SignRank.ncard_orderTypes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_orderTypes_le

/-- info: 'SignRank.ncard_labelledPolytopes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ncard_labelledPolytopes_le

/-- info: 'SignRank.card_realizableMatrices_le_separations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.card_realizableMatrices_le_separations

/-- info: 'SignRank.two_pow_le_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.two_pow_le_entropy

/-- info: 'SignRank.half_sub_lt_realizationDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.half_sub_lt_realizationDim
