import TopComb.Kneser.SmallIntersections
import TopComb.Kneser.UnequalMultiplicities

/-!
# Monochromatic sets with prescribed intersections: statement and axiom audit

The main results of N. Alon, P. Frankl and L. Lovász, *The chromatic number of Kneser hypergraphs*
(1986), on colorings of the `r`-subsets of a finite set, and the supersaturation theorems for Turán
systems used in the proofs.
-/

#check TopComb.IsTuranSystem
#check TopComb.turanSystemNumber
#check TopComb.NoSmallIntersections
#check TopComb.exists_monochromatic_disjoint
#check TopComb.exists_disjoint_of_color
#check TopComb.exists_card_free_ge
#check TopComb.exists_card_cliquesIn_ge
#check TopComb.exists_basis_of_noSmallIntersections
#check TopComb.exists_monochromatic_card_inter_lt
#check TopComb.exists_monochromatic_card_inter_lt_two
#check TopComb.exists_coloring_card_inter_ge
#check TopComb.exists_coloring_card_inter_two_iff

/-- info: 'TopComb.exists_monochromatic_disjoint' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_monochromatic_disjoint

/-- info: 'TopComb.exists_disjoint_of_color' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_of_color

/-- info: 'TopComb.exists_card_free_ge' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_free_ge

/-- info: 'TopComb.exists_card_cliquesIn_ge' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_cliquesIn_ge

/-- info: 'TopComb.exists_basis_of_noSmallIntersections' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_noSmallIntersections

/-- info: 'TopComb.exists_monochromatic_card_inter_lt' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_monochromatic_card_inter_lt

/-- info: 'TopComb.exists_monochromatic_card_inter_lt_two' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_monochromatic_card_inter_lt_two

/-- info: 'TopComb.exists_coloring_card_inter_ge' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloring_card_inter_ge

/-- info: 'TopComb.exists_coloring_card_inter_two_iff' depends on axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloring_card_inter_two_iff
