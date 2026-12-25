import TopComb.GromovHausdorff.MetricMeasure

/-! # Axiom audit: the Gromov–Wasserstein distance of metric measure spaces

Prints the main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). -/

#check TopComb.gromovWassersteinDist_comm
/-- info: 'TopComb.gromovWassersteinDist_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_comm

#check TopComb.gromovWassersteinDist_triangle
/-- info: 'TopComb.gromovWassersteinDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_triangle

#check TopComb.gromovWassersteinDist_ne_top
/-- info: 'TopComb.gromovWassersteinDist_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_ne_top

#check TopComb.gromovWassersteinDist_mono_exponent
/-- info: 'TopComb.gromovWassersteinDist_mono_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_mono_exponent

#check TopComb.gromovWassersteinDist_eq_zero_iff
/-- info: 'TopComb.gromovWassersteinDist_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_eq_zero_iff

#check TopComb.gromovWassersteinDist_le_transportationDist
/-- info: 'TopComb.gromovWassersteinDist_le_transportationDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_le_transportationDist

#check TopComb.gromovWassersteinDist_le_wassersteinEDist
/-- info: 'TopComb.gromovWassersteinDist_le_wassersteinEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gromovWassersteinDist_le_wassersteinEDist

#check TopComb.ghDist_le_gromovWassersteinDist_top
/-- info: 'TopComb.ghDist_le_gromovWassersteinDist_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ghDist_le_gromovWassersteinDist_top

#check TopComb.transportationDist_top_eq
/-- info: 'TopComb.transportationDist_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transportationDist_top_eq

#check TopComb.exists_transportationDist_lt
/-- info: 'TopComb.exists_transportationDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transportationDist_lt

#check TopComb.tendsto_gromovWassersteinDist_iff
/-- info: 'TopComb.tendsto_gromovWassersteinDist_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_gromovWassersteinDist_iff
