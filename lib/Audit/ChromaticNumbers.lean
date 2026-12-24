import TopComb.Combinatorics.FractionalChromatic
import TopComb.Combinatorics.CircularChromatic
import TopComb.Kneser.HypergraphChromatic
import TopComb.Kneser.VertexCritical
import TopComb.Hom.NeighborhoodInvolution

/-!
# Chromatic numbers: statement and axiom audit

Fractional and circular chromatic numbers, vertex-critical stable Kneser graphs, chromatic numbers
of Kneser hypergraphs, and the common-neighbour map of the neighbourhood complex.
-/

#check TopComb.homKneserEquiv
/--
info: 'TopComb.homKneserEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homKneserEquiv

#check TopComb.homKneserEquiv_apply
/--
info: 'TopComb.homKneserEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homKneserEquiv_apply

#check TopComb.nonempty_hom_kneserGraph_of_cover
/--
info: 'TopComb.nonempty_hom_kneserGraph_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_kneserGraph_of_cover

#check TopComb.nonempty_hom_kneserGraph_iff
/--
info: 'TopComb.nonempty_hom_kneserGraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_kneserGraph_iff

#check TopComb.two_mul_le_of_hom_kneserGraph
/--
info: 'TopComb.two_mul_le_of_hom_kneserGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_le_of_hom_kneserGraph

#check TopComb.nonempty_hom_kneserGraph_one_iff
/--
info: 'TopComb.nonempty_hom_kneserGraph_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_kneserGraph_one_iff

#check TopComb.kneserRatios
/--
info: 'TopComb.kneserRatios' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserRatios

#check TopComb.fractionalChromaticNumber
/--
info: 'TopComb.fractionalChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber

#check TopComb.bddBelow_kneserRatios
/--
info: 'TopComb.bddBelow_kneserRatios' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bddBelow_kneserRatios

#check TopComb.fractionalChromaticNumber_nonneg
/--
info: 'TopComb.fractionalChromaticNumber_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_nonneg

#check TopComb.fractionalChromaticNumber_le
/--
info: 'TopComb.fractionalChromaticNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_le

#check TopComb.fractionalChromaticNumber_le_of_colorable
/--
info: 'TopComb.fractionalChromaticNumber_le_of_colorable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_le_of_colorable

#check TopComb.kneserRatios_nonempty
/--
info: 'TopComb.kneserRatios_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserRatios_nonempty

#check TopComb.kneserRatios_nonempty_of_finite
/--
info: 'TopComb.kneserRatios_nonempty_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserRatios_nonempty_of_finite

#check TopComb.fractionalChromaticNumber_le_of_hom
/--
info: 'TopComb.fractionalChromaticNumber_le_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_le_of_hom

#check TopComb.fractionalChromaticNumber_congr
/--
info: 'TopComb.fractionalChromaticNumber_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_congr

#check TopComb.fractionalChromaticNumber_eq_sInf_two_mul_le
/--
info: 'TopComb.fractionalChromaticNumber_eq_sInf_two_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_eq_sInf_two_mul_le

#check TopComb.fractionalChromaticNumber_eq_sInf_cover
/--
info: 'TopComb.fractionalChromaticNumber_eq_sInf_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_eq_sInf_cover

#check TopComb.IndepSets
/--
info: 'TopComb.IndepSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndepSets

#check TopComb.IsFractionalColoring
/--
info: 'TopComb.IsFractionalColoring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFractionalColoring

#check TopComb.fractionalWeight
/--
info: 'TopComb.fractionalWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalWeight

#check TopComb.IsFractionalColoring.weight_nonneg
/--
info: 'TopComb.IsFractionalColoring.weight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFractionalColoring.weight_nonneg

#check TopComb.IsFractionalColoring.card_le_sum
/--
info: 'TopComb.IsFractionalColoring.card_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFractionalColoring.card_le_sum

#check TopComb.exists_isFractionalColoring_of_cover
/--
info: 'TopComb.exists_isFractionalColoring_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFractionalColoring_of_cover

#check TopComb.nonempty_hom_kneserGraph_of_multiplicity
/--
info: 'TopComb.nonempty_hom_kneserGraph_of_multiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_kneserGraph_of_multiplicity

#check TopComb.IsFractionalColoring.fractionalChromaticNumber_le
/--
info: 'TopComb.IsFractionalColoring.fractionalChromaticNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFractionalColoring.fractionalChromaticNumber_le

#check TopComb.fractionalChromaticNumber_eq_sInf_weight
/--
info: 'TopComb.fractionalChromaticNumber_eq_sInf_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_eq_sInf_weight

#check TopComb.le_fractionalChromaticNumber
/--
info: 'TopComb.le_fractionalChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_fractionalChromaticNumber

#check TopComb.card_le_indepNum_mul_fractionalChromaticNumber
/--
info: 'TopComb.card_le_indepNum_mul_fractionalChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_indepNum_mul_fractionalChromaticNumber

#check TopComb.card_le_fractionalChromaticNumber_of_isClique
/--
info: 'TopComb.card_le_fractionalChromaticNumber_of_isClique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_fractionalChromaticNumber_of_isClique

#check TopComb.cliqueNum_le_fractionalChromaticNumber
/--
info: 'TopComb.cliqueNum_le_fractionalChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cliqueNum_le_fractionalChromaticNumber

#check TopComb.fractionalChromaticNumber_top
/--
info: 'TopComb.fractionalChromaticNumber_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_top

#check TopComb.indepNum_mul_fractionalChromaticNumber_of_transitive
/--
info: 'TopComb.indepNum_mul_fractionalChromaticNumber_of_transitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepNum_mul_fractionalChromaticNumber_of_transitive

#check TopComb.exists_ratLinearMap_near
/--
info: 'TopComb.exists_ratLinearMap_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ratLinearMap_near

#check TopComb.exists_isFractionalColoring_weight_eq
/--
info: 'TopComb.exists_isFractionalColoring_weight_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFractionalColoring_weight_eq

#check TopComb.exists_rat_isFractionalColoring
/--
info: 'TopComb.exists_rat_isFractionalColoring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rat_isFractionalColoring

#check TopComb.exists_hom_kneserGraph_eq
/--
info: 'TopComb.exists_hom_kneserGraph_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hom_kneserGraph_eq

#check TopComb.fractionalChromaticNumber_kneserGraph
/--
info: 'TopComb.fractionalChromaticNumber_kneserGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_kneserGraph

#check TopComb.IsCircularColoring.comp
/--
info: 'TopComb.IsCircularColoring.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.comp

#check TopComb.IsCircularColoring.circularChromaticNumber_le
/--
info: 'TopComb.IsCircularColoring.circularChromaticNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.circularChromaticNumber_le

#check TopComb.circularChromaticNumber_nonneg
/--
info: 'TopComb.circularChromaticNumber_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_nonneg

#check TopComb.circularColorings_nonempty
/--
info: 'TopComb.circularColorings_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularColorings_nonempty

#check TopComb.circularChromaticNumber_le_of_hom
/--
info: 'TopComb.circularChromaticNumber_le_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_le_of_hom

#check TopComb.circleGraph
/--
info: 'TopComb.circleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleGraph

#check TopComb.circleGraph_adj_iff
/--
info: 'TopComb.circleGraph_adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleGraph_adj_iff

#check TopComb.angle_toCircle
/--
info: 'TopComb.angle_toCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.angle_toCircle

#check TopComb.isCircularColoring_iff_circleGraph
/--
info: 'TopComb.isCircularColoring_iff_circleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCircularColoring_iff_circleGraph

#check TopComb.nonempty_hom_circleGraph_iff
/--
info: 'TopComb.nonempty_hom_circleGraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_circleGraph_iff

#check TopComb.circularChromaticNumber_eq_sInf_circleGraph
/--
info: 'TopComb.circularChromaticNumber_eq_sInf_circleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_eq_sInf_circleGraph

#check TopComb.circularChromaticNumber_eq_sInf_two_le
/--
info: 'TopComb.circularChromaticNumber_eq_sInf_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_eq_sInf_two_le

#check TopComb.two_le_circularChromaticNumber
/--
info: 'TopComb.two_le_circularChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_circularChromaticNumber

#check TopComb.exists_mem_Ico_coe_eq
/--
info: 'TopComb.exists_mem_Ico_coe_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_Ico_coe_eq

#check TopComb.IsCircularColoring.exists_real
/--
info: 'TopComb.IsCircularColoring.exists_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.exists_real

#check TopComb.IsCircularColoring.colorable_ceil
/--
info: 'TopComb.IsCircularColoring.colorable_ceil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.colorable_ceil

#check TopComb.exists_isCircularColoring_eq
/--
info: 'TopComb.exists_isCircularColoring_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCircularColoring_eq

#check TopComb.chromaticNumber_eq_ceil
/--
info: 'TopComb.chromaticNumber_eq_ceil' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_eq_ceil

#check TopComb.sub_one_lt_circularChromaticNumber_and_le
/--
info: 'TopComb.sub_one_lt_circularChromaticNumber_and_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sub_one_lt_circularChromaticNumber_and_le

#check TopComb.circularCompleteGraph
/--
info: 'TopComb.circularCompleteGraph' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph

#check TopComb.circularCompleteGraph_adj
/--
info: 'TopComb.circularCompleteGraph_adj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph_adj

#check TopComb.circularCompleteGraph_adj_iff
/--
info: 'TopComb.circularCompleteGraph_adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph_adj_iff

#check TopComb.two_mul_le_of_circularCompleteGraph_adj
/--
info: 'TopComb.two_mul_le_of_circularCompleteGraph_adj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_le_of_circularCompleteGraph_adj

#check TopComb.isCircularColoring_of_hom
/--
info: 'TopComb.isCircularColoring_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCircularColoring_of_hom

#check TopComb.IsCircularColoring.nonempty_hom
/--
info: 'TopComb.IsCircularColoring.nonempty_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.nonempty_hom

#check TopComb.circularChromaticNumber_le_of_hom_circularCompleteGraph
/--
info: 'TopComb.circularChromaticNumber_le_of_hom_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_le_of_hom_circularCompleteGraph

#check TopComb.IsCircularColoring.exists_hom_circularCompleteGraph
/--
info: 'TopComb.IsCircularColoring.exists_hom_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCircularColoring.exists_hom_circularCompleteGraph

#check TopComb.circularChromaticNumber_eq_sInf_circularCompleteGraph
/--
info: 'TopComb.circularChromaticNumber_eq_sInf_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_eq_sInf_circularCompleteGraph

#check TopComb.circularChromaticNumber_eq_sInf_two_mul_le
/--
info: 'TopComb.circularChromaticNumber_eq_sInf_two_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_eq_sInf_two_mul_le

#check TopComb.circularToKneser
/--
info: 'TopComb.circularToKneser' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularToKneser

#check TopComb.fractionalChromaticNumber_le_circularChromaticNumber
/--
info: 'TopComb.fractionalChromaticNumber_le_circularChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_le_circularChromaticNumber

#check TopComb.indepNum_circularCompleteGraph_le
/--
info: 'TopComb.indepNum_circularCompleteGraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indepNum_circularCompleteGraph_le

#check TopComb.circularCompleteGraph_ne_bot
/--
info: 'TopComb.circularCompleteGraph_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph_ne_bot

#check TopComb.fractionalChromaticNumber_circularCompleteGraph
/--
info: 'TopComb.fractionalChromaticNumber_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fractionalChromaticNumber_circularCompleteGraph

#check TopComb.circularChromaticNumber_circularCompleteGraph
/--
info: 'TopComb.circularChromaticNumber_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_circularCompleteGraph

#check TopComb.div_le_div_of_hom_circularCompleteGraph
/--
info: 'TopComb.div_le_div_of_hom_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.div_le_div_of_hom_circularCompleteGraph

#check TopComb.isPerfectMatching_circularCompleteGraph
/--
info: 'TopComb.isPerfectMatching_circularCompleteGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPerfectMatching_circularCompleteGraph

#check TopComb.cycleGraph_adj_iff_natAbs
/--
info: 'TopComb.cycleGraph_adj_iff_natAbs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cycleGraph_adj_iff_natAbs

#check TopComb.circularCompleteGraphIsoCycle
/--
info: 'TopComb.circularCompleteGraphIsoCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraphIsoCycle

#check TopComb.circularCompleteGraph_one
/--
info: 'TopComb.circularCompleteGraph_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph_one

#check TopComb.circularCompleteGraph_two
/--
info: 'TopComb.circularCompleteGraph_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularCompleteGraph_two

#check TopComb.HypergraphVertexColorable
/--
info: 'TopComb.HypergraphVertexColorable' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphVertexColorable

#check TopComb.HypergraphVertexColorable.mono
/--
info: 'TopComb.HypergraphVertexColorable.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphVertexColorable.mono

#check TopComb.finsetHypergraph
/--
info: 'TopComb.finsetHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsetHypergraph

#check TopComb.hypergraphVertexColorable_finsetHypergraph_iff
/--
info: 'TopComb.hypergraphVertexColorable_finsetHypergraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphVertexColorable_finsetHypergraph_iff

#check TopComb.hypergraphChromaticNumber
/--
info: 'TopComb.hypergraphChromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber

#check TopComb.kneserHypergraph
/--
info: 'TopComb.kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kneserHypergraph

#check TopComb.mem_vertexSet_kneserHypergraph
/--
info: 'TopComb.mem_vertexSet_kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_vertexSet_kneserHypergraph

#check TopComb.mem_edgeSet_kneserHypergraph
/--
info: 'TopComb.mem_edgeSet_kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_edgeSet_kneserHypergraph

#check TopComb.hypergraphVertexColorable_kneserHypergraph_iff
/--
info: 'TopComb.hypergraphVertexColorable_kneserHypergraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphVertexColorable_kneserHypergraph_iff

#check TopComb.hypergraphChromaticNumber_kneserHypergraph
/--
info: 'TopComb.hypergraphChromaticNumber_kneserHypergraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hypergraphChromaticNumber_kneserHypergraph

#check TopComb.IsVertexCritical
/--
info: 'TopComb.IsVertexCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexCritical

#check TopComb.colorable_succ_of_induce_compl
/--
info: 'TopComb.colorable_succ_of_induce_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_succ_of_induce_compl

#check TopComb.chromaticNumber_le_induce_compl_add_one
/--
info: 'TopComb.chromaticNumber_le_induce_compl_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_le_induce_compl_add_one

#check TopComb.isStable_two_of_isCyclicallyStable
/--
info: 'TopComb.isStable_two_of_isCyclicallyStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStable_two_of_isCyclicallyStable

#check TopComb.isVertexCritical_schrijverGraph
/--
info: 'TopComb.isVertexCritical_schrijverGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexCritical_schrijverGraph

#check TopComb.commonNeighbors
/--
info: 'TopComb.commonNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighbors

#check TopComb.mem_commonNeighbors
/--
info: 'TopComb.mem_commonNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_commonNeighbors

#check TopComb.commonNeighbors_anti
/--
info: 'TopComb.commonNeighbors_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighbors_anti

#check TopComb.subset_commonNeighbors_commonNeighbors
/--
info: 'TopComb.subset_commonNeighbors_commonNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_commonNeighbors_commonNeighbors

#check TopComb.commonNeighbors_commonNeighbors_commonNeighbors
/--
info: 'TopComb.commonNeighbors_commonNeighbors_commonNeighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighbors_commonNeighbors_commonNeighbors

#check TopComb.commonNeighbors_mem
/--
info: 'TopComb.commonNeighbors_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighbors_mem

#check TopComb.commonNeighborsFace
/--
info: 'TopComb.commonNeighborsFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsFace

#check TopComb.coe_commonNeighborsFace
/--
info: 'TopComb.coe_commonNeighborsFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_commonNeighborsFace

#check TopComb.commonNeighborsFace_antitone
/--
info: 'TopComb.commonNeighborsFace_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsFace_antitone

#check TopComb.commonNeighborsFace_cube
/--
info: 'TopComb.commonNeighborsFace_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsFace_cube

#check TopComb.neighborhoodSubdivision
/--
info: 'TopComb.neighborhoodSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neighborhoodSubdivision

#check TopComb.commonNeighborsMap
/--
info: 'TopComb.commonNeighborsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsMap

#check TopComb.commonNeighborsMap_apply
/--
info: 'TopComb.commonNeighborsMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsMap_apply

#check TopComb.commonNeighborsMap_comp_comp
/--
info: 'TopComb.commonNeighborsMap_comp_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsMap_comp_comp

#check TopComb.realizationMap_commonNeighborsMap_cube
/--
info: 'TopComb.realizationMap_commonNeighborsMap_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationMap_commonNeighborsMap_cube

#check TopComb.commonNeighborsImage
/--
info: 'TopComb.commonNeighborsImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsImage

#check TopComb.commonNeighborsInvolution
/--
info: 'TopComb.commonNeighborsInvolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsInvolution

#check TopComb.commonNeighborsInvolution_involutive
/--
info: 'TopComb.commonNeighborsInvolution_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.commonNeighborsInvolution_involutive

#check TopComb.coe_neg_one_smul_commonNeighborsImage
/--
info: 'TopComb.coe_neg_one_smul_commonNeighborsImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_neg_one_smul_commonNeighborsImage

#check TopComb.exists_loop_of_realizationMap_eq
/--
info: 'TopComb.exists_loop_of_realizationMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_loop_of_realizationMap_eq

#check TopComb.exists_realizationMap_eq_of_loop
/--
info: 'TopComb.exists_realizationMap_eq_of_loop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_realizationMap_eq_of_loop

#check TopComb.isFreeAction_commonNeighborsImage_iff
/--
info: 'TopComb.isFreeAction_commonNeighborsImage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeAction_commonNeighborsImage_iff
