import TopComb.Index.AlternationCoindex
import TopComb.Kneser.StableTwoPowers

/-!
# Axiom checks for alternation numbers of Kneser hypergraphs

Lower bounds for chromatic numbers by the alternation number, chromatic numbers of multiple Kneser
hypergraphs, the zig-zag theorem for ordered colors, the coindex of the box complex of a Kneser
graph, and sets stable for a power of two that divides the uniformity.
-/

#check TopComb.IsAlternatingTuple
#check TopComb.orderAlternation
#check TopComb.alternationNumber
#check TopComb.multipleKSets
#check TopComb.multipleKneserBound

#check TopComb.IsColorfulTuple.isAlternatingTuple
#check TopComb.orderAlternation_le_card_sub_colorabilityDefect
#check TopComb.not_familyColorable_of_orderAlternation
#check TopComb.card_le_mul_familyChromatic_add_alternationNumber
#check TopComb.colorabilityDefect_le_card_sub_alternationNumber
#check TopComb.orderAlternation_almostStable_le
#check TopComb.familyColorable_multipleKSets
#check TopComb.orderAlternation_two_multipleKSets_lt
#check TopComb.familyChromatic_two_multipleKSets
#check TopComb.familyChromatic_multipleKSets_of_card_le
#check TopComb.chromaticNumber_multipleKSets_prod
#check TopComb.exists_alternating_colors_of_coindexGE
#check TopComb.card_le_of_weakly_alternating
#check TopComb.exists_alternating_signs
#check TopComb.BoxComplex.coindexGE_kneserGraph_of_orderAlternation
#check TopComb.exists_alternating_colors_kneserGraph
#check TopComb.circularChromaticNumber_kneserGraph_eq
#check TopComb.circularChromaticNumber_multipleKSets_eq
#check TopComb.familyChromatic_stable_two_pow_of_dvd
#check TopComb.stableKneserBound_mul
#check TopComb.familyChromatic_two_stable_kSets

/-- info: 'TopComb.IsColorfulTuple.isAlternatingTuple' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsColorfulTuple.isAlternatingTuple

/-- info: 'TopComb.orderAlternation_le_card_sub_colorabilityDefect' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderAlternation_le_card_sub_colorabilityDefect

/-- info: 'TopComb.not_familyColorable_of_orderAlternation' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_familyColorable_of_orderAlternation

/-- info: 'TopComb.card_le_mul_familyChromatic_add_alternationNumber' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_mul_familyChromatic_add_alternationNumber

/-- info: 'TopComb.colorabilityDefect_le_card_sub_alternationNumber' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_le_card_sub_alternationNumber

/-- info: 'TopComb.orderAlternation_almostStable_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderAlternation_almostStable_le

/-- info: 'TopComb.familyColorable_multipleKSets' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyColorable_multipleKSets

/-- info: 'TopComb.orderAlternation_two_multipleKSets_lt' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderAlternation_two_multipleKSets_lt

/-- info: 'TopComb.familyChromatic_two_multipleKSets' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_two_multipleKSets

/-- info: 'TopComb.familyChromatic_multipleKSets_of_card_le' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_multipleKSets_of_card_le

/-- info: 'TopComb.chromaticNumber_multipleKSets_prod' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_multipleKSets_prod

/-- info: 'TopComb.exists_alternating_colors_of_coindexGE' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_alternating_colors_of_coindexGE

/-- info: 'TopComb.card_le_of_weakly_alternating' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_weakly_alternating

/-- info: 'TopComb.exists_alternating_signs' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_alternating_signs

/-- info: 'TopComb.BoxComplex.coindexGE_kneserGraph_of_orderAlternation' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_kneserGraph_of_orderAlternation

/-- info: 'TopComb.exists_alternating_colors_kneserGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_alternating_colors_kneserGraph

/-- info: 'TopComb.circularChromaticNumber_kneserGraph_eq' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_kneserGraph_eq

/-- info: 'TopComb.circularChromaticNumber_multipleKSets_eq' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_multipleKSets_eq

/-- info: 'TopComb.familyChromatic_stable_two_pow_of_dvd' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_stable_two_pow_of_dvd

/-- info: 'TopComb.stableKneserBound_mul' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableKneserBound_mul

/-- info: 'TopComb.familyChromatic_two_stable_kSets' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_two_stable_kSets
