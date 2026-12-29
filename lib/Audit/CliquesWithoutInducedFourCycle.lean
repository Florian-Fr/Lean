import TopComb.Combinatorics.CliquesWithoutInducedFourCycle
import TopComb.Combinatorics.CompleteMissingTuples
import TopComb.Leray.LargeFaces
import TopComb.Leray.FractionalHelly

/-! # Axiom audit of the library: large cliques without complete tuples of missing edges

Source: A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*,
arXiv:1903.00245. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/CliquesWithoutInducedFourCycle.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.le_cliqueNum_of_not_isIndContained

/-- info: 'TopComb.le_cliqueNum_of_not_isIndContained' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_cliqueNum_of_not_isIndContained

-- The theorem of Gyárfás, Hubenko and Solymosi.
#check TopComb.sq_div_four_mul_le_cliqueNum_of_not_isIndContained

/-- info: 'TopComb.sq_div_four_mul_le_cliqueNum_of_not_isIndContained' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_div_four_mul_le_cliqueNum_of_not_isIndContained

-- Theorem 1.2.
#check TopComb.exists_isUniformClique_card_ge_of_one_lt

/-- info: 'TopComb.exists_isUniformClique_card_ge_of_one_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isUniformClique_card_ge_of_one_lt

-- Section 4: large faces from the colorful Helly property.
#check TopComb.Leray.exists_large_face_of_colorful

/-- info: 'TopComb.Leray.exists_large_face_of_colorful' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_large_face_of_colorful

-- Section 4: the topological fractional Helly theorem.
#check TopComb.Leray.exists_large_face_of_isLeray

/-- info: 'TopComb.Leray.exists_large_face_of_isLeray' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_large_face_of_isLeray

-- Section 4: the fractional Helly theorem.
#check TopComb.Leray.fractional_helly_of_convex

/-- info: 'TopComb.Leray.fractional_helly_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.fractional_helly_of_convex
