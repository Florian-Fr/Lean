import TopComb.SphericalCodes.SpherePacking

/-! # Axiom audit: upper bounds for the density of sphere packings

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SpherePacking.lean`.

Sources: G. A. Kabatiansky, V. I. Levenshtein, *On bounds for packings on a sphere and in space*,
Problems of Information Transmission 14 (1978); H. Cohn, Y. Zhao, *Sphere packing bounds via
spherical codes*, arXiv:1212.5966. -/

#check TopComb.Rips.angle_ge_of_dist_ge_two
#check TopComb.Rips.card_packing_le
#check TopComb.Rips.packingDensity_le
#check TopComb.Rips.packingDensity_le_rate
#check TopComb.Rips.packingDensity_le_two_rpow

/-- info: 'TopComb.Rips.angle_ge_of_dist_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.angle_ge_of_dist_ge_two

/-- info: 'TopComb.Rips.card_packing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.card_packing_le

/-- info: 'TopComb.Rips.packingDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packingDensity_le

/-- info: 'TopComb.Rips.packingDensity_le_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packingDensity_le_rate

/-- info: 'TopComb.Rips.packingDensity_le_two_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packingDensity_le_two_rpow
