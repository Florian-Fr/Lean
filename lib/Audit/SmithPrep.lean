module

import TopComb.Smith.QuotientTripleCohomology
import TopComb.Cech.SmithSequence

/-!
# Axiom audit for the simplicial and diagram inputs of the Smith theory of Section III.7

`Smith/SigmaNaturality.lean`, `Smith/QuotientTripleCohomology.lean` and `Cech/SmithSequence.lean`:
naturality of `σ C(K, L) ≅ C(K*, K^G ∪ L*)` and of (3.4) and (3.10), the cohomology sequence of
the bottom row of (3.5) with its naturality, and the maps of (3.9) as natural transformations over
the `G`-coverings with the exactness of their colimits (Bredon, *Introduction to Compact
Transformation Groups*, Sections III.3 and III.7). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.image_mem_fixedSupSubcomplex

/--
info: 'TopComb.Smith.image_mem_fixedSupSubcomplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_mem_fixedSupSubcomplex

#check @TopComb.Smith.quotientSimplicialMap_mapsTo_fixedSup

/--
info: 'TopComb.Smith.quotientSimplicialMap_mapsTo_fixedSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientSimplicialMap_mapsTo_fixedSup

#check @TopComb.Smith.quotientFixedSupChainMap

/--
info: 'TopComb.Smith.quotientFixedSupChainMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientFixedSupChainMap

#check @TopComb.Smith.quotientFixedChainMap_naturality

/--
info: 'TopComb.Smith.quotientFixedChainMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientFixedChainMap_naturality

#check @TopComb.Smith.sigmaChainIso_inv_naturality

/--
info: 'TopComb.Smith.sigmaChainIso_inv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sigmaChainIso_inv_naturality

#check @TopComb.Smith.sigmaChainIso_hom_naturality

/--
info: 'TopComb.Smith.sigmaChainIso_hom_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sigmaChainIso_hom_naturality

#check @TopComb.Smith.smithHomologySigmaIso_naturality

/--
info: 'TopComb.Smith.smithHomologySigmaIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithHomologySigmaIso_naturality

#check @TopComb.Smith.smithCohomologySigmaIso_naturality

/--
info: 'TopComb.Smith.smithCohomologySigmaIso_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologySigmaIso_naturality

#check @TopComb.Smith.isSplitMono_quotientTripleShortComplex_f

/--
info: 'TopComb.Smith.isSplitMono_quotientTripleShortComplex_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isSplitMono_quotientTripleShortComplex_f

#check @TopComb.Smith.quotientTripleCochainShortExact

/--
info: 'TopComb.Smith.quotientTripleCochainShortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleCochainShortExact

#check @TopComb.Smith.quotientTripleCohomologyConnecting

/--
info: 'TopComb.Smith.quotientTripleCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleCohomologyConnecting

#check @TopComb.Smith.exact_quotientTripleCohomology₁

/--
info: 'TopComb.Smith.exact_quotientTripleCohomology₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_quotientTripleCohomology₁

#check @TopComb.Smith.exact_quotientTripleCohomology₂

/--
info: 'TopComb.Smith.exact_quotientTripleCohomology₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_quotientTripleCohomology₂

#check @TopComb.Smith.exact_quotientTripleCohomology₃

/--
info: 'TopComb.Smith.exact_quotientTripleCohomology₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exact_quotientTripleCohomology₃

#check @TopComb.Smith.map_mem_fixedPoints_of_equivariant

/--
info: 'TopComb.Smith.map_mem_fixedPoints_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_mem_fixedPoints_of_equivariant

#check @TopComb.Smith.quotientChainComplexMap_naturality

/--
info: 'TopComb.Smith.quotientChainComplexMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainComplexMap_naturality

#check @TopComb.Smith.quotientTripleShortComplexMap

/--
info: 'TopComb.Smith.quotientTripleShortComplexMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleShortComplexMap

#check @TopComb.Smith.quotientTripleProjCohomology_naturality

/--
info: 'TopComb.Smith.quotientTripleProjCohomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleProjCohomology_naturality

#check @TopComb.Smith.quotientFixedInclusionCohomology_naturality

/--
info: 'TopComb.Smith.quotientFixedInclusionCohomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientFixedInclusionCohomology_naturality

#check @TopComb.Smith.quotientTripleCohomologyConnecting_naturality

/--
info: 'TopComb.Smith.quotientTripleCohomologyConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientTripleCohomologyConnecting_naturality

#check @TopComb.Cech.prodDiagram

/--
info: 'TopComb.Cech.prodDiagram' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagram

#check @TopComb.Cech.prodDiagramFst

/--
info: 'TopComb.Cech.prodDiagramFst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramFst

#check @TopComb.Cech.prodDiagramSnd

/--
info: 'TopComb.Cech.prodDiagramSnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramSnd

#check @TopComb.Cech.prodDiagramInl

/--
info: 'TopComb.Cech.prodDiagramInl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramInl

#check @TopComb.Cech.prodDiagramInr

/--
info: 'TopComb.Cech.prodDiagramInr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prodDiagramInr

#check @TopComb.Cech.colimMap_comp_colimMap

/--
info: 'TopComb.Cech.colimMap_comp_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_comp_colimMap

#check @TopComb.Cech.colimMap_add

/--
info: 'TopComb.Cech.colimMap_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_add

#check @TopComb.Cech.colimMap_zero

/--
info: 'TopComb.Cech.colimMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_zero

#check @TopComb.Cech.colimMap_id

/--
info: 'TopComb.Cech.colimMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimMap_id

#check @TopComb.Cech.colimitProdIso

/--
info: 'TopComb.Cech.colimitProdIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitProdIso

#check @TopComb.Cech.ι_colimitProdIso_hom

/--
info: 'TopComb.Cech.ι_colimitProdIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_colimitProdIso_hom

#check @TopComb.Cech.GCovering.smithHypotheses_nerve

/--
info: 'TopComb.Cech.GCovering.smithHypotheses_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smithHypotheses_nerve

#check @TopComb.Cech.smithProjectionDiagram

/--
info: 'TopComb.Cech.smithProjectionDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithProjectionDiagram

#check @TopComb.Cech.smithInclusionDiagram

/--
info: 'TopComb.Cech.smithInclusionDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithInclusionDiagram

#check @TopComb.Cech.smithCohomologyProjection

/--
info: 'TopComb.Cech.smithCohomologyProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyProjection

#check @TopComb.Cech.smithProdIso

/--
info: 'TopComb.Cech.smithProdIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithProdIso

#check @TopComb.Cech.smithCohomologyInclusion

/--
info: 'TopComb.Cech.smithCohomologyInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyInclusion

#check @TopComb.Cech.smithCohomologyProjection_toSmithCohomology

/--
info: 'TopComb.Cech.smithCohomologyProjection_toSmithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyProjection_toSmithCohomology

#check @TopComb.Cech.smithCohomologyInclusion_toCohomology

/--
info: 'TopComb.Cech.smithCohomologyInclusion_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyInclusion_toCohomology

#check @TopComb.Cech.smithConnectingDiagram

/--
info: 'TopComb.Cech.smithConnectingDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithConnectingDiagram

#check @TopComb.Cech.exact_colimMap_smithProjection_inclusion

/--
info: 'TopComb.Cech.exact_colimMap_smithProjection_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_smithProjection_inclusion

#check @TopComb.Cech.exact_colimMap_smithInclusion_connecting

/--
info: 'TopComb.Cech.exact_colimMap_smithInclusion_connecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_smithInclusion_connecting

#check @TopComb.Cech.exact_colimMap_smithConnecting_projection

/--
info: 'TopComb.Cech.exact_colimMap_smithConnecting_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap_smithConnecting_projection

#check @TopComb.Cech.smithCohomologyConnecting

/--
info: 'TopComb.Cech.smithCohomologyConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyConnecting

#check @TopComb.Cech.smithCohomologyConnecting_toSmithCohomology

/--
info: 'TopComb.Cech.smithCohomologyConnecting_toSmithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyConnecting_toSmithCohomology

#check @TopComb.Cech.exact_smithCohomologyProjection_inclusion

/--
info: 'TopComb.Cech.exact_smithCohomologyProjection_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyProjection_inclusion

#check @TopComb.Cech.exact_smithCohomologyInclusion_connecting

/--
info: 'TopComb.Cech.exact_smithCohomologyInclusion_connecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyInclusion_connecting

#check @TopComb.Cech.exact_smithCohomologyConnecting_projection

/--
info: 'TopComb.Cech.exact_smithCohomologyConnecting_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_smithCohomologyConnecting_projection
