module

import TopComb.Hocolim.ArrowColimit
import TopComb.Hocolim.ArrowPicture
import TopComb.Hocolim.BaseProjection
import TopComb.Hocolim.Borel
import TopComb.Hocolim.Diagram
import TopComb.Hocolim.GraphHocolim
import TopComb.Hocolim.HomotopyColimit
import TopComb.Hocolim.HomotopyLemma
import TopComb.Hocolim.LevelwiseEquivalence
import TopComb.Hocolim.MapDiagrams
import TopComb.Hocolim.PosetDiagrams
import TopComb.Hocolim.Skeleton
import TopComb.Hocolim.SpanDiagrams
import TopComb.Hocolim.SpanExamples
import TopComb.Hocolim.UniversalBundle

/-! # Axiom audit: homotopy colimits

The skeleta of fat realizations and levelwise homotopy equivalences (`Hocolim/Skeleton.lean`,
`Hocolim/LevelwiseEquivalence.lean`), diagrams over trisps, their colimits and homotopy colimits
(`Hocolim/Diagram.lean`, `Hocolim/HomotopyColimit.lean`), the homotopy lemma
(`Hocolim/HomotopyLemma.lean`), arrow pictures and their nerves (`Hocolim/ArrowPicture.lean`,
`Hocolim/ArrowColimit.lean`, `Hocolim/PosetDiagrams.lean`), mapping cylinders, mapping cones, unions
and joins (`Hocolim/GraphHocolim.lean`, `Hocolim/MapDiagrams.lean`, `Hocolim/SpanDiagrams.lean`,
`Hocolim/SpanExamples.lean`, `Hocolim/BaseProjection.lean`) and the Borel construction
(`Hocolim/UniversalBundle.lean`, `Hocolim/Borel.lean`). Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/HomotopyColimits.lean`. -/

#check TopComb.FatRealization.hasHomotopyExtensionProperty_simplexBoundary
/--
info: 'TopComb.FatRealization.hasHomotopyExtensionProperty_simplexBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.hasHomotopyExtensionProperty_simplexBoundary

#check TopComb.FatRealization.exists_isInterior_point
/--
info: 'TopComb.FatRealization.exists_isInterior_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.exists_isInterior_point

#check TopComb.FatRealization.eq_of_point_eq
/--
info: 'TopComb.FatRealization.eq_of_point_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.eq_of_point_eq

#check TopComb.FatRealization.skeletonLT
/--
info: 'TopComb.FatRealization.skeletonLT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.skeletonLT

#check TopComb.FatRealization.iUnion_skeletonLT
/--
info: 'TopComb.FatRealization.iUnion_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.iUnion_skeletonLT

#check TopComb.FatRealization.isCoherentWith_skeletonLT
/--
info: 'TopComb.FatRealization.isCoherentWith_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.isCoherentWith_skeletonLT

#check TopComb.FatRealization.isPushout_skeletonLT
/--
info: 'TopComb.FatRealization.isPushout_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.isPushout_skeletonLT

#check TopComb.FatRealization.hasHomotopyExtensionProperty_skeletonLT
/--
info: 'TopComb.FatRealization.hasHomotopyExtensionProperty_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.hasHomotopyExtensionProperty_skeletonLT

#check TopComb.FatRealization.exists_homotopyEquiv_skeletonLT
/--
info: 'TopComb.FatRealization.exists_homotopyEquiv_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.exists_homotopyEquiv_skeletonLT

#check TopComb.FatRealization.exists_homotopyEquiv_map
/--
info: 'TopComb.FatRealization.exists_homotopyEquiv_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.exists_homotopyEquiv_map

#check TopComb.TrispDiagram
/--
info: 'TopComb.TrispDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram

#check TopComb.TrispDiagram.map_edge_comp
/--
info: 'TopComb.TrispDiagram.map_edge_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.map_edge_comp

#check TopComb.TrispDiagram.along_comp
/--
info: 'TopComb.TrispDiagram.along_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.along_comp

#check TopComb.TrispDiagram.mapFunctor
/--
info: 'TopComb.TrispDiagram.mapFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.mapFunctor

#check TopComb.TrispDiagram.pullback
/--
info: 'TopComb.TrispDiagram.pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.pullback

#check TopComb.TrispDiagram.colim
/--
info: 'TopComb.TrispDiagram.colim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.colim

#check TopComb.TrispDiagram.colimι_eq_iff
/--
info: 'TopComb.TrispDiagram.colimι_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.colimι_eq_iff

#check TopComb.TrispDiagram.colimDesc
/--
info: 'TopComb.TrispDiagram.colimDesc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.colimDesc

#check TopComb.TrispDiagram.colimFunctor
/--
info: 'TopComb.TrispDiagram.colimFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.colimFunctor

#check TopComb.FatRealization.point_eq_point_iff
/--
info: 'TopComb.FatRealization.point_eq_point_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.point_eq_point_iff

#check TopComb.FatRealization.isQuotientMap_point
/--
info: 'TopComb.FatRealization.isQuotientMap_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FatRealization.isQuotientMap_point

#check TopComb.TrispDiagram.total
/--
info: 'TopComb.TrispDiagram.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.total

#check TopComb.TrispDiagram.hocolim
/--
info: 'TopComb.TrispDiagram.hocolim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.hocolim

#check TopComb.TrispDiagram.hocolimPoint
/--
info: 'TopComb.TrispDiagram.hocolimPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.hocolimPoint

#check TopComb.TrispDiagram.HocolimRel
/--
info: 'TopComb.TrispDiagram.HocolimRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.HocolimRel

#check TopComb.TrispDiagram.isQuotientMap_hocolimPoint
/--
info: 'TopComb.TrispDiagram.isQuotientMap_hocolimPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.isQuotientMap_hocolimPoint

#check TopComb.TrispDiagram.hocolimPoint_eq_iff
/--
info: 'TopComb.TrispDiagram.hocolimPoint_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.hocolimPoint_eq_iff

#check TopComb.TrispDiagram.hocolimDesc
/--
info: 'TopComb.TrispDiagram.hocolimDesc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.hocolimDesc

#check TopComb.TrispDiagram.hocolimFunctor
/--
info: 'TopComb.TrispDiagram.hocolimFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.hocolimFunctor

#check TopComb.TrispDiagram.baseProjection
/--
info: 'TopComb.TrispDiagram.baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.baseProjection

#check TopComb.TrispDiagram.fiberProjection
/--
info: 'TopComb.TrispDiagram.fiberProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.fiberProjection

#check TopComb.TrispDiagram.baseProjection_naturality
/--
info: 'TopComb.TrispDiagram.baseProjection_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.baseProjection_naturality

#check TopComb.TrispDiagram.fiberProjection_naturality
/--
info: 'TopComb.TrispDiagram.fiberProjection_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.fiberProjection_naturality

#check TopComb.TrispDiagram.pointHocolimHomeomorph
/--
info: 'TopComb.TrispDiagram.pointHocolimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.pointHocolimHomeomorph

#check TopComb.TrispDiagram.nonempty_unique_colim_pointDiagram
/--
info: 'TopComb.TrispDiagram.nonempty_unique_colim_pointDiagram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.nonempty_unique_colim_pointDiagram

#check TopComb.TrispDiagram.baseProjection_eq
/--
info: 'TopComb.TrispDiagram.baseProjection_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.baseProjection_eq

#check TopComb.TrispDiagram.exists_homotopyEquiv_hocolimMap
/--
info: 'TopComb.TrispDiagram.exists_homotopyEquiv_hocolimMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.exists_homotopyEquiv_hocolimMap

#check TopComb.TrispDiagram.exists_homotopyEquiv_baseProjection
/--
info: 'TopComb.TrispDiagram.exists_homotopyEquiv_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TrispDiagram.exists_homotopyEquiv_baseProjection

#check TopComb.ArrowPicture
/--
info: 'TopComb.ArrowPicture' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture

#check TopComb.ArrowPicture.nerve
/--
info: 'TopComb.ArrowPicture.nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.nerve

#check TopComb.ArrowPicture.chainEquiv
/--
info: 'TopComb.ArrowPicture.chainEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.chainEquiv

#check TopComb.ArrowPicture.vertexEquiv
/--
info: 'TopComb.ArrowPicture.vertexEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.vertexEquiv

#check TopComb.ArrowPicture.edgeEquiv
/--
info: 'TopComb.ArrowPicture.edgeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.edgeEquiv

#check TopComb.ArrowPicture.nerveOfCategoryIso
/--
info: 'TopComb.ArrowPicture.nerveOfCategoryIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.nerveOfCategoryIso

#check TopComb.ArrowPicture.nerveOfPosetIso
/--
info: 'TopComb.ArrowPicture.nerveOfPosetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.nerveOfPosetIso

#check TopComb.ArrowPicture.Diagram.toTrisp
/--
info: 'TopComb.ArrowPicture.Diagram.toTrisp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.Diagram.toTrisp

#check TopComb.ArrowPicture.functorEquiv
/--
info: 'TopComb.ArrowPicture.functorEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.functorEquiv

#check TopComb.ArrowPicture.Diagram.colimHomeomorph
/--
info: 'TopComb.ArrowPicture.Diagram.colimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.Diagram.colimHomeomorph

#check TopComb.ArrowPicture.isColimitCocone
/--
info: 'TopComb.ArrowPicture.isColimitCocone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.isColimitCocone

#check TopComb.ArrowPicture.colimActionHomeomorph
/--
info: 'TopComb.ArrowPicture.colimActionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.colimActionHomeomorph

#check TopComb.GluingData.spaceHomeomorph
/--
info: 'TopComb.GluingData.spaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.spaceHomeomorph

#check TopComb.ArrowPicture.posetSpaceHomeomorph
/--
info: 'TopComb.ArrowPicture.posetSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.posetSpaceHomeomorph

#check TopComb.ArrowPicture.Diagram.naturality_of_covBy
/--
info: 'TopComb.ArrowPicture.Diagram.naturality_of_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.Diagram.naturality_of_covBy

#check TopComb.ArrowPicture.Diagram.map_eq_of_covBy
/--
info: 'TopComb.ArrowPicture.Diagram.map_eq_of_covBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.Diagram.map_eq_of_covBy

#check TopComb.ArrowPicture.Diagram.graphDesc
/--
info: 'TopComb.ArrowPicture.Diagram.graphDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.Diagram.graphDesc

#check TopComb.ArrowPicture.loopHomeomorph
/--
info: 'TopComb.ArrowPicture.loopHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.loopHomeomorph

#check TopComb.ArrowPicture.loopColimHomeomorph
/--
info: 'TopComb.ArrowPicture.loopColimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.loopColimHomeomorph

#check TopComb.ArrowPicture.loopColimHomeomorph_fiberProjection
/--
info: 'TopComb.ArrowPicture.loopColimHomeomorph_fiberProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.loopColimHomeomorph_fiberProjection

#check TopComb.ArrowPicture.arrowHomeomorph
/--
info: 'TopComb.ArrowPicture.arrowHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.arrowHomeomorph

#check TopComb.ArrowPicture.arrowColimHomeomorph
/--
info: 'TopComb.ArrowPicture.arrowColimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.arrowColimHomeomorph

#check TopComb.ArrowPicture.arrowColimHomeomorph_fiberProjection
/--
info: 'TopComb.ArrowPicture.arrowColimHomeomorph_fiberProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.arrowColimHomeomorph_fiberProjection

#check TopComb.ArrowPicture.spanHomeomorph
/--
info: 'TopComb.ArrowPicture.spanHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.spanHomeomorph

#check TopComb.ArrowPicture.coneHomeomorph
/--
info: 'TopComb.ArrowPicture.coneHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.coneHomeomorph

#check TopComb.ArrowPicture.spanColimDesc
/--
info: 'TopComb.ArrowPicture.spanColimDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.spanColimDesc

#check TopComb.ArrowPicture.coneColimHomeomorph
/--
info: 'TopComb.ArrowPicture.coneColimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.coneColimHomeomorph

#check TopComb.ArrowPicture.unionColimHomeomorph
/--
info: 'TopComb.ArrowPicture.unionColimHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.unionColimHomeomorph

#check TopComb.ArrowPicture.joinHomeomorph
/--
info: 'TopComb.ArrowPicture.joinHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.joinHomeomorph

#check TopComb.ArrowPicture.uniqueJoinColim
/--
info: 'TopComb.ArrowPicture.uniqueJoinColim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.uniqueJoinColim

#check TopComb.ArrowPicture.arrowSpaceHomeomorph_baseProjection
/--
info: 'TopComb.ArrowPicture.arrowSpaceHomeomorph_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.arrowSpaceHomeomorph_baseProjection

#check TopComb.ArrowPicture.spanSpaceHomeomorph_baseProjection
/--
info: 'TopComb.ArrowPicture.spanSpaceHomeomorph_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.spanSpaceHomeomorph_baseProjection

#check TopComb.ArrowPicture.loopSpaceHomeomorph_baseProjection
/--
info: 'TopComb.ArrowPicture.loopSpaceHomeomorph_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArrowPicture.loopSpaceHomeomorph_baseProjection

#check TopComb.UniversalSpace
/--
info: 'TopComb.UniversalSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UniversalSpace

#check TopComb.contractibleSpace_universalSpace
/--
info: 'TopComb.contractibleSpace_universalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_universalSpace

#check TopComb.borelMap_eq_iff
/--
info: 'TopComb.borelMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelMap_eq_iff

#check TopComb.borelHomeomorph
/--
info: 'TopComb.borelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelHomeomorph

#check TopComb.baseProjection_borelMap
/--
info: 'TopComb.baseProjection_borelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseProjection_borelMap

#check TopComb.fiberProjection_borelMap
/--
info: 'TopComb.fiberProjection_borelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberProjection_borelMap

#check TopComb.orbitUniversalHomeomorph
/--
info: 'TopComb.orbitUniversalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitUniversalHomeomorph
