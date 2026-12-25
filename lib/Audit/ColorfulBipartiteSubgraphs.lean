import TopComb.Index.BorsukGraph
import TopComb.Index.ColorfulGraphFamilies
import TopComb.Index.LocalColoringGraph

/-!
# Colorful complete bipartite subgraphs: statement and axiom audit

Results of G. Simonyi and G. Tardos, *Colorful subgraphs in Kneser-like graphs*
(arXiv:math/0512019).
-/

#check TopComb.HasPrescribedBipartitions
#check TopComb.IsWideColoring
#check TopComb.wideColoringGraph
#check TopComb.localColoringGraph
#check TopComb.borsukGraph
#check TopComb.Median.median
#check TopComb.BoxComplex.exists_homogeneous_weights
#check TopComb.IsWideColoring.toHom

#check TopComb.hasPrescribedBipartitions_of_coindexGE
#check TopComb.HasPrescribedBipartitions.of_hom
#check TopComb.HasPrescribedBipartitions.exists_sides
#check TopComb.HasPrescribedBipartitions.exists_ground_bipartition
#check TopComb.hasPrescribedBipartitions_kneserGraph
#check TopComb.exists_ground_bipartition_kneserGraph
#check TopComb.hasPrescribedBipartitions_kneserGraph_fin
#check TopComb.hasPrescribedBipartitions_schrijverGraph
#check TopComb.exists_ground_bipartition_kneserGraph_fin
#check TopComb.exists_ground_bipartition_schrijverGraph
#check TopComb.colorabilityDefect_le_three
#check TopComb.BoxComplex.coindexGE_mycielskiGraph
#check TopComb.colorable_mycielskiGraph
#check TopComb.chromaticNumber_mycielskiGraph_eq
#check TopComb.IsWideColoring.mycielskiGraph
#check TopComb.isWideColoring_wideColoringGraph
#check TopComb.nonempty_hom_circularCompleteGraph
#check TopComb.colorable_localColoringGraph
#check TopComb.IsWideColoring.nonempty_hom_localColoringGraph
#check TopComb.exists_isWideColoring_coindexGE
#check TopComb.BoxComplex.coindexGE_wideColoringGraph
#check TopComb.BoxComplex.coindexGE_circularCompleteGraph
#check TopComb.chromaticNumber_wideColoringGraph
#check TopComb.hasPrescribedBipartitions_wideColoringGraph
#check TopComb.hasPrescribedBipartitions_circularCompleteGraph
#check TopComb.hasPrescribedBipartitions_mycielskiGraph
#check TopComb.not_hasPrescribedBipartitions_circularCompleteGraph
#check TopComb.BoxComplex.coindexGE_localColoringGraph
#check TopComb.chromaticNumber_localColoringGraph
#check TopComb.hasPrescribedBipartitions_localColoringGraph
#check TopComb.BoxComplex.exists_coindexGE_borsukGraph
#check TopComb.hasPrescribedBipartitions_borsukGraph
#check TopComb.exists_colorable_borsukGraph
#check TopComb.exists_chromaticNumber_borsukGraph_eq

/-- info: 'TopComb.hasPrescribedBipartitions_of_coindexGE' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_of_coindexGE

/-- info: 'TopComb.HasPrescribedBipartitions.of_hom' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPrescribedBipartitions.of_hom

/-- info: 'TopComb.HasPrescribedBipartitions.exists_sides' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPrescribedBipartitions.exists_sides

/-- info: 'TopComb.HasPrescribedBipartitions.exists_ground_bipartition' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasPrescribedBipartitions.exists_ground_bipartition

/-- info: 'TopComb.hasPrescribedBipartitions_kneserGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_kneserGraph

/-- info: 'TopComb.exists_ground_bipartition_kneserGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ground_bipartition_kneserGraph

/-- info: 'TopComb.hasPrescribedBipartitions_kneserGraph_fin' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_kneserGraph_fin

/-- info: 'TopComb.hasPrescribedBipartitions_schrijverGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_schrijverGraph

/-- info: 'TopComb.exists_ground_bipartition_kneserGraph_fin' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ground_bipartition_kneserGraph_fin

/-- info: 'TopComb.exists_ground_bipartition_schrijverGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ground_bipartition_schrijverGraph

/-- info: 'TopComb.colorabilityDefect_le_three' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorabilityDefect_le_three

/-- info: 'TopComb.BoxComplex.coindexGE_mycielskiGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_mycielskiGraph

/-- info: 'TopComb.colorable_mycielskiGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_mycielskiGraph

/-- info: 'TopComb.chromaticNumber_mycielskiGraph_eq' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_mycielskiGraph_eq

/-- info: 'TopComb.IsWideColoring.mycielskiGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWideColoring.mycielskiGraph

/-- info: 'TopComb.isWideColoring_wideColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isWideColoring_wideColoringGraph

/-- info: 'TopComb.nonempty_hom_circularCompleteGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_hom_circularCompleteGraph

/-- info: 'TopComb.colorable_localColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_localColoringGraph

/-- info: 'TopComb.IsWideColoring.nonempty_hom_localColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWideColoring.nonempty_hom_localColoringGraph

/-- info: 'TopComb.exists_isWideColoring_coindexGE' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isWideColoring_coindexGE

/-- info: 'TopComb.BoxComplex.coindexGE_wideColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_wideColoringGraph

/-- info: 'TopComb.BoxComplex.coindexGE_circularCompleteGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_circularCompleteGraph

/-- info: 'TopComb.chromaticNumber_wideColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_wideColoringGraph

/-- info: 'TopComb.hasPrescribedBipartitions_wideColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_wideColoringGraph

/-- info: 'TopComb.hasPrescribedBipartitions_circularCompleteGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_circularCompleteGraph

/-- info: 'TopComb.hasPrescribedBipartitions_mycielskiGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_mycielskiGraph

/-- info: 'TopComb.not_hasPrescribedBipartitions_circularCompleteGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_hasPrescribedBipartitions_circularCompleteGraph

/-- info: 'TopComb.BoxComplex.coindexGE_localColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_localColoringGraph

/-- info: 'TopComb.chromaticNumber_localColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_localColoringGraph

/-- info: 'TopComb.hasPrescribedBipartitions_localColoringGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_localColoringGraph

/-- info: 'TopComb.BoxComplex.exists_coindexGE_borsukGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.exists_coindexGE_borsukGraph

/-- info: 'TopComb.hasPrescribedBipartitions_borsukGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasPrescribedBipartitions_borsukGraph

/-- info: 'TopComb.exists_colorable_borsukGraph' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_colorable_borsukGraph

/-- info: 'TopComb.exists_chromaticNumber_borsukGraph_eq' depends on
axioms: [propext,
Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chromaticNumber_borsukGraph_eq
