import TopComb.Volovikov.JoinRepresentationComposite
import TopComb.LensSpace.WeightSphere
import TopComb.Volovikov.GroupJoinMaps
import TopComb.Volovikov.CyclicRepresentation

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.not_hasBorsukUlamProperty_of_sylow_fixed
#check TopComb.not_hasBorsukUlamProperty_wsub
#check TopComb.hasBorsukUlamProperty_wsub_iff
#check TopComb.exists_ne_zero_of_not_isPrimePow_card
#check TopComb.WeightSphere.degree_eq_prod
#check TopComb.WeightSphere.exists_degree_eq
#check TopComb.exists_map_groupDeletedJoin
#check TopComb.exists_extension_groupDeletedJoin
#check TopComb.WeightSphere.prod_eq_zero_of_map
#check TopComb.WeightSphere.exists_map_of_prod_eq_zero
#check TopComb.WeightSphere.hasBorsukUlamProperty_rep_iff

/-- info: 'TopComb.not_hasBorsukUlamProperty_of_sylow_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_hasBorsukUlamProperty_of_sylow_fixed

/-- info: 'TopComb.not_hasBorsukUlamProperty_wsub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_hasBorsukUlamProperty_wsub

/-- info: 'TopComb.hasBorsukUlamProperty_wsub_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasBorsukUlamProperty_wsub_iff

/-- info: 'TopComb.exists_ne_zero_of_not_isPrimePow_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_ne_zero_of_not_isPrimePow_card

/-- info: 'TopComb.WeightSphere.degree_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WeightSphere.degree_eq_prod

/-- info: 'TopComb.WeightSphere.exists_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WeightSphere.exists_degree_eq

/-- info: 'TopComb.exists_map_groupDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_map_groupDeletedJoin

/-- info: 'TopComb.exists_extension_groupDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_extension_groupDeletedJoin

/-- info: 'TopComb.WeightSphere.prod_eq_zero_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WeightSphere.prod_eq_zero_of_map

/-- info: 'TopComb.WeightSphere.exists_map_of_prod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WeightSphere.exists_map_of_prod_eq_zero

/-- info: 'TopComb.WeightSphere.hasBorsukUlamProperty_rep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WeightSphere.hasBorsukUlamProperty_rep_iff
