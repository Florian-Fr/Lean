import TopComb.MultiNecklace.Connectivity
import TopComb.MultiNecklace.Main

/-! # Axiom audit of the library: Splitting multidimensional necklaces

Source: M. de Longueville, R. T. Živaljević, *Splitting multidimensional necklaces*,
arXiv:math/0610800. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/MultiNecklace.lean`. The file imports only the modules of the results
it checks, not the root `TopComb`. -/

-- The shelling of the space of divisions.
#check TopComb.MultiNecklace.exists_topologicalShelling

/-- info: 'TopComb.MultiNecklace.exists_topologicalShelling' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.exists_topologicalShelling

-- The connectivity of the space of divisions.
#check TopComb.MultiNecklace.isConnBelow_configurationSpace

/-- info: 'TopComb.MultiNecklace.isConnBelow_configurationSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.isConnBelow_configurationSpace

-- The action of the group of labels is free.
#check TopComb.MultiNecklace.ConfigurationSpace.eq_one_of_smul_eq

/-- info: 'TopComb.MultiNecklace.ConfigurationSpace.eq_one_of_smul_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.ConfigurationSpace.eq_one_of_smul_eq

-- The lemma on products.
#check TopComb.MultiNecklace.HasFairDivisions.mul

/-- info: 'TopComb.MultiNecklace.HasFairDivisions.mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.HasFairDivisions.mul

-- The higher-dimensional necklace theorem.
#check TopComb.MultiNecklace.exists_fair_division

/-- info: 'TopComb.MultiNecklace.exists_fair_division' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.exists_fair_division

-- The theorem for measures with densities.
#check TopComb.MultiNecklace.exists_fair_division_of_absolutelyContinuous

/-- info: 'TopComb.MultiNecklace.exists_fair_division_of_absolutelyContinuous' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.exists_fair_division_of_absolutelyContinuous

-- Two persons in the square.
#check TopComb.MultiNecklace.exists_fair_division_square

/-- info: 'TopComb.MultiNecklace.exists_fair_division_square' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.exists_fair_division_square

-- Signed measures.
#check TopComb.MultiNecklace.exists_fair_division_signedMeasure

/-- info: 'TopComb.MultiNecklace.exists_fair_division_signedMeasure' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiNecklace.exists_fair_division_signedMeasure
