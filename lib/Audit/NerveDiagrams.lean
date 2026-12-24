module

import TopComb.Hocolim.GluingExample
import TopComb.Hocolim.NerveDiagram
import TopComb.Hocolim.NerveDiagramBase
import TopComb.Hocolim.Projection
import TopComb.Hocolim.ProjectionCW
import TopComb.Hocolim.ProjectionCofibration
import TopComb.Hocolim.ProjectionGluing
import TopComb.Hocolim.SubspaceDiagram

/-! # Axiom audit: nerve diagrams

Diagrams of subspaces over posets (`Hocolim/SubspaceDiagram.lean`), the nerve diagram of a covering
and its colimit (`Hocolim/NerveDiagram.lean`, `Hocolim/NerveDiagramBase.lean`), the projection lemma
for open coverings, for closed coverings by cofibrations and for coverings of CW complexes by
subcomplexes (`Hocolim/Projection.lean`, `Hocolim/ProjectionCofibration.lean`,
`Hocolim/ProjectionCW.lean`), and the gluing lemma (`Hocolim/ProjectionGluing.lean`,
`Hocolim/GluingExample.lean`). Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/NerveDiagrams.lean`. -/

#check TopComb.subspaceDiagram
/--
info: 'TopComb.subspaceDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagram

#check TopComb.subspaceDiagram_eqToHom
/--
info: 'TopComb.subspaceDiagram_eqToHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagram_eqToHom

#check TopComb.subspaceDiagramVal
/--
info: 'TopComb.subspaceDiagramVal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagramVal

#check TopComb.subspaceDiagramVal_mem
/--
info: 'TopComb.subspaceDiagramVal_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagramVal_mem

#check TopComb.subspaceDiagramVal_injective
/--
info: 'TopComb.subspaceDiagramVal_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagramVal_injective

#check TopComb.continuous_subspaceDiagramVal
/--
info: 'TopComb.continuous_subspaceDiagramVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subspaceDiagramVal

#check TopComb.subspaceDiagram_map_val
/--
info: 'TopComb.subspaceDiagram_map_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagram_map_val

#check TopComb.subspaceDiagramInclusion
/--
info: 'TopComb.subspaceDiagramInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceDiagramInclusion

#check TopComb.subspaceColimMap
/--
info: 'TopComb.subspaceColimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceColimMap

#check TopComb.subspaceColimMap_colimι
/--
info: 'TopComb.subspaceColimMap_colimι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceColimMap_colimι

#check TopComb.colimι_eq_of_le
/--
info: 'TopComb.colimι_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colimι_eq_of_le

#check TopComb.range_subspaceColimMap
/--
info: 'TopComb.range_subspaceColimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_subspaceColimMap

#check TopComb.injective_subspaceColimMap
/--
info: 'TopComb.injective_subspaceColimMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_subspaceColimMap

#check TopComb.isHomeomorph_subspaceColimMap_iff
/--
info: 'TopComb.isHomeomorph_subspaceColimMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_subspaceColimMap_iff

#check TopComb.chainObj
/--
info: 'TopComb.chainObj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainObj

#check TopComb.chainPoint
/--
info: 'TopComb.chainPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainPoint

#check TopComb.chainPoint_val
/--
info: 'TopComb.chainPoint_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainPoint_val

#check TopComb.chainObj_injective
/--
info: 'TopComb.chainObj_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainObj_injective

#check TopComb.chainPoint_val_obj
/--
info: 'TopComb.chainPoint_val_obj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainPoint_val_obj

#check TopComb.continuous_chainPoint
/--
info: 'TopComb.continuous_chainPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_chainPoint

#check TopComb.chainPoint_map
/--
info: 'TopComb.chainPoint_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainPoint_map

#check TopComb.chainPoint_coface
/--
info: 'TopComb.chainPoint_coface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainPoint_coface

#check TopComb.subspaceBase
/--
info: 'TopComb.subspaceBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceBase

#check TopComb.subspaceProj
/--
info: 'TopComb.subspaceProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceProj

#check TopComb.subspaceBase_hocolimPoint
/--
info: 'TopComb.subspaceBase_hocolimPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceBase_hocolimPoint

#check TopComb.subspaceProj_hocolimPoint
/--
info: 'TopComb.subspaceProj_hocolimPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceProj_hocolimPoint

#check TopComb.exists_isInterior_hocolimPoint
/--
info: 'TopComb.exists_isInterior_hocolimPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInterior_hocolimPoint

#check TopComb.support_chainPoint
/--
info: 'TopComb.support_chainPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_chainPoint

#check TopComb.subspaceProj_mem
/--
info: 'TopComb.subspaceProj_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceProj_mem

#check TopComb.subspaceHocolim_ext
/--
info: 'TopComb.subspaceHocolim_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceHocolim_ext

#check TopComb.exists_range_chainObj
/--
info: 'TopComb.exists_range_chainObj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_range_chainObj

#check TopComb.exists_chainPoint_eq
/--
info: 'TopComb.exists_chainPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chainPoint_eq

#check TopComb.subspacePoint
/--
info: 'TopComb.subspacePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspacePoint

#check TopComb.subspaceBase_subspacePoint
/--
info: 'TopComb.subspaceBase_subspacePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceBase_subspacePoint

#check TopComb.subspaceProj_subspacePoint
/--
info: 'TopComb.subspaceProj_subspacePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceProj_subspacePoint

#check TopComb.continuous_subspacePoint
/--
info: 'TopComb.continuous_subspacePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subspacePoint

#check TopComb.exists_subspaceHocolim
/--
info: 'TopComb.exists_subspaceHocolim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subspaceHocolim

#check TopComb.continuous_subspaceHocolim
/--
info: 'TopComb.continuous_subspaceHocolim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_subspaceHocolim

#check TopComb.isCoherentWith_range_of_isOpen
/--
info: 'TopComb.isCoherentWith_range_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoherentWith_range_of_isOpen

#check TopComb.isCoherentWith_range_of_isClosed
/--
info: 'TopComb.isCoherentWith_range_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoherentWith_range_of_isClosed

#check TopComb.faceInter
/--
info: 'TopComb.faceInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceInter

#check TopComb.mem_faceInter
/--
info: 'TopComb.mem_faceInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_faceInter

#check TopComb.antitone_faceInter
/--
info: 'TopComb.antitone_faceInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antitone_faceInter

#check TopComb.nerveDiagram
/--
info: 'TopComb.nerveDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveDiagram

#check TopComb.nerveColimMap
/--
info: 'TopComb.nerveColimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveColimMap

#check TopComb.bijective_nerveColimMap
/--
info: 'TopComb.bijective_nerveColimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_nerveColimMap

#check TopComb.isHomeomorph_nerveColimMap_iff
/--
info: 'TopComb.isHomeomorph_nerveColimMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_nerveColimMap_iff

#check TopComb.isHomeomorph_nerveColimMap_of_isOpen
/--
info: 'TopComb.isHomeomorph_nerveColimMap_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_nerveColimMap_of_isOpen

#check TopComb.isHomeomorph_nerveColimMap_of_isClosed
/--
info: 'TopComb.isHomeomorph_nerveColimMap_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_nerveColimMap_of_isClosed

#check TopComb.faceSubdivision
/--
info: 'TopComb.faceSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faceSubdivision

#check TopComb.mem_support_faceSubdivision
/--
info: 'TopComb.mem_support_faceSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_support_faceSubdivision

#check TopComb.nerveBase
/--
info: 'TopComb.nerveBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase

#check TopComb.nerveProj
/--
info: 'TopComb.nerveProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj

#check TopComb.nerveProj_eq
/--
info: 'TopComb.nerveProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_eq

#check TopComb.exists_homotopyEquiv_fiberProjection
/--
info: 'TopComb.exists_homotopyEquiv_fiberProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_fiberProjection

#check TopComb.nerveProj_mem
/--
info: 'TopComb.nerveProj_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_mem

#check TopComb.nerveHocolim_ext
/--
info: 'TopComb.nerveHocolim_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveHocolim_ext

#check TopComb.exists_nerveHocolim
/--
info: 'TopComb.exists_nerveHocolim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nerveHocolim

#check TopComb.nerveMk
/--
info: 'TopComb.nerveMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveMk

#check TopComb.nerveBase_nerveMk
/--
info: 'TopComb.nerveBase_nerveMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_nerveMk

#check TopComb.nerveProj_nerveMk
/--
info: 'TopComb.nerveProj_nerveMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_nerveMk

#check TopComb.continuous_nerveHocolim
/--
info: 'TopComb.continuous_nerveHocolim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_nerveHocolim

#check TopComb.posetNerveRealizationHomeomorph_point
/--
info: 'TopComb.posetNerveRealizationHomeomorph_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveRealizationHomeomorph_point

#check TopComb.posetSpaceHomeomorph_point
/--
info: 'TopComb.posetSpaceHomeomorph_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetSpaceHomeomorph_point

#check TopComb.posetSpaceHomeomorph_baseProjection
/--
info: 'TopComb.posetSpaceHomeomorph_baseProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetSpaceHomeomorph_baseProjection

#check TopComb.subdivisionSpaceHomeomorph
/--
info: 'TopComb.subdivisionSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subdivisionSpaceHomeomorph

#check TopComb.nerveBase_eq
/--
info: 'TopComb.nerveBase_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_eq

#check TopComb.continuous_prod_hocolim
/--
info: 'TopComb.continuous_prod_hocolim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_prod_hocolim

#check TopComb.partitionPoint
/--
info: 'TopComb.partitionPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionPoint

#check TopComb.partitionPoint_apply
/--
info: 'TopComb.partitionPoint_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionPoint_apply

#check TopComb.ne_zero_of_mem_support_partitionPoint
/--
info: 'TopComb.ne_zero_of_mem_support_partitionPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_zero_of_mem_support_partitionPoint

#check TopComb.finsupport_mem
/--
info: 'TopComb.finsupport_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsupport_mem

#check TopComb.mem_of_mem_support_partitionPoint
/--
info: 'TopComb.mem_of_mem_support_partitionPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_mem_support_partitionPoint

#check TopComb.segalMap
/--
info: 'TopComb.segalMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segalMap

#check TopComb.nerveProj_segalMap
/--
info: 'TopComb.nerveProj_segalMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_segalMap

#check TopComb.nerveBase_segalMap
/--
info: 'TopComb.nerveBase_segalMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_segalMap

#check TopComb.nerveBase_segalMap_apply
/--
info: 'TopComb.nerveBase_segalMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_segalMap_apply

#check TopComb.nerveBase_hocolimPoint
/--
info: 'TopComb.nerveBase_hocolimPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_hocolimPoint

#check TopComb.support_nerveBase_hocolimPoint
/--
info: 'TopComb.support_nerveBase_hocolimPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_nerveBase_hocolimPoint

#check TopComb.nerveProj_hocolimPoint_mem
/--
info: 'TopComb.nerveProj_hocolimPoint_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_hocolimPoint_mem

#check TopComb.nerveHomotopy
/--
info: 'TopComb.nerveHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveHomotopy

#check TopComb.nerveBase_nerveHomotopy
/--
info: 'TopComb.nerveBase_nerveHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_nerveHomotopy

#check TopComb.nerveProj_nerveHomotopy
/--
info: 'TopComb.nerveProj_nerveHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_nerveHomotopy

#check TopComb.continuous_nerveBase_apply
/--
info: 'TopComb.continuous_nerveBase_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_nerveBase_apply

#check TopComb.exists_homotopic_nerveShift
/--
info: 'TopComb.exists_homotopic_nerveShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_nerveShift

#check TopComb.homotopic_segalMap_comp
/--
info: 'TopComb.homotopic_segalMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_segalMap_comp

#check TopComb.exists_homotopyEquiv_nerveProj_of_homotopy
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_homotopy

#check TopComb.exists_homotopyEquiv_nerveProj_of_partitionOfUnity
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_partitionOfUnity

#check TopComb.exists_homotopyEquiv_nerveProj_of_isOpen
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_isOpen

#check TopComb.exists_homotopyEquiv_nerveProj_of_locallyFinite
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_locallyFinite

#check TopComb.coverPairs
/--
info: 'TopComb.coverPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coverPairs

#check TopComb.coverPairs_eq_iUnion
/--
info: 'TopComb.coverPairs_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coverPairs_eq_iUnion

#check TopComb.isClosed_setOf_support_subset
/--
info: 'TopComb.isClosed_setOf_support_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_support_subset

#check TopComb.isClosed_setOf_forall_mem
/--
info: 'TopComb.isClosed_setOf_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_forall_mem

#check TopComb.hasHomotopyExtensionProperty_prod
/--
info: 'TopComb.hasHomotopyExtensionProperty_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_prod

#check TopComb.coverPairs_inter
/--
info: 'TopComb.coverPairs_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coverPairs_inter

#check TopComb.toCoverPairs
/--
info: 'TopComb.toCoverPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toCoverPairs

#check TopComb.isClosed_coverPairs
/--
info: 'TopComb.isClosed_coverPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_coverPairs

#check TopComb.hasHomotopyExtensionProperty_coverPairs
/--
info: 'TopComb.hasHomotopyExtensionProperty_coverPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasHomotopyExtensionProperty_coverPairs

#check TopComb.nerveHocolimHomeomorph
/--
info: 'TopComb.nerveHocolimHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveHocolimHomeomorph

#check TopComb.nerveHocolimHomeomorph_apply
/--
info: 'TopComb.nerveHocolimHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveHocolimHomeomorph_apply

#check TopComb.isHomotopyEquivOn_coverPairs
/--
info: 'TopComb.isHomotopyEquivOn_coverPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomotopyEquivOn_coverPairs

#check TopComb.exists_homotopyEquiv_nerveProj_of_cofibration
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_cofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_cofibration

#check TopComb.continuous_nerveHocolim_of_isClosed
/--
info: 'TopComb.continuous_nerveHocolim_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_nerveHocolim_of_isClosed

#check TopComb.ballExpansion
/--
info: 'TopComb.ballExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpansion

#check TopComb.ballExpansion_val
/--
info: 'TopComb.ballExpansion_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpansion_val

#check TopComb.continuous_ballExpansion
/--
info: 'TopComb.continuous_ballExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballExpansion

#check TopComb.norm_ballExpansion
/--
info: 'TopComb.norm_ballExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_ballExpansion

#check TopComb.ballExpansion_of_norm_eq_one
/--
info: 'TopComb.ballExpansion_of_norm_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpansion_of_norm_eq_one

#check TopComb.exists_extension_ball_of_carrier
/--
info: 'TopComb.exists_extension_ball_of_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_ball_of_carrier

#check TopComb.IsCarrierHomotopy
/--
info: 'TopComb.IsCarrierHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCarrierHomotopy

#check TopComb.IsCarrierHomotopy.exists_succ
/--
info: 'TopComb.IsCarrierHomotopy.exists_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCarrierHomotopy.exists_succ

#check TopComb.exists_homotopy_forall_mem_subcomplex
/--
info: 'TopComb.exists_homotopy_forall_mem_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_forall_mem_subcomplex

#check TopComb.continuous_prod_nerveDiagram_obj
/--
info: 'TopComb.continuous_prod_nerveDiagram_obj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_prod_nerveDiagram_obj

#check TopComb.continuous_prod_hocolim_of_comp
/--
info: 'TopComb.continuous_prod_hocolim_of_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_prod_hocolim_of_comp

#check TopComb.carrierSection
/--
info: 'TopComb.carrierSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.carrierSection

#check TopComb.nerveBase_carrierSection
/--
info: 'TopComb.nerveBase_carrierSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_carrierSection

#check TopComb.nerveProj_carrierSection
/--
info: 'TopComb.nerveProj_carrierSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_carrierSection

#check TopComb.exists_mem_support_subset_carrier
/--
info: 'TopComb.exists_mem_support_subset_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_support_subset_carrier

#check TopComb.carrierSegment
/--
info: 'TopComb.carrierSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.carrierSegment

#check TopComb.mem_of_mem_support_carrierSegment
/--
info: 'TopComb.mem_of_mem_support_carrierSegment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_mem_support_carrierSegment

#check TopComb.carrierLine
/--
info: 'TopComb.carrierLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.carrierLine

#check TopComb.nerveBase_carrierLine
/--
info: 'TopComb.nerveBase_carrierLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveBase_carrierLine

#check TopComb.nerveProj_carrierLine
/--
info: 'TopComb.nerveProj_carrierLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_carrierLine

#check TopComb.exists_homotopyEquiv_nerveProj_of_carrier
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_carrier

#check TopComb.continuous_carrierSection_comp
/--
info: 'TopComb.continuous_carrierSection_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_carrierSection_comp

#check TopComb.continuous_carrierLine_comp
/--
info: 'TopComb.continuous_carrierLine_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_carrierLine_comp

#check TopComb.exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex
/--
info: 'TopComb.exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex

#check TopComb.nerveDiagramMap
/--
info: 'TopComb.nerveDiagramMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveDiagramMap

#check TopComb.nerveProj_hocolimMap
/--
info: 'TopComb.nerveProj_hocolimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_hocolimMap

#check TopComb.exists_homotopyEquiv_hocolimMap_nerveDiagramMap
/--
info: 'TopComb.exists_homotopyEquiv_hocolimMap_nerveDiagramMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_hocolimMap_nerveDiagramMap

#check TopComb.exists_homotopyEquiv_of_nerveProj
/--
info: 'TopComb.exists_homotopyEquiv_of_nerveProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_nerveProj

#check TopComb.nerveProj_hocolimMap_segalMap
/--
info: 'TopComb.nerveProj_hocolimMap_segalMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nerveProj_hocolimMap_segalMap

#check TopComb.exists_homotopyEquiv_of_isOpen_iUnion
/--
info: 'TopComb.exists_homotopyEquiv_of_isOpen_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_isOpen_iUnion

#check TopComb.exists_homotopyEquiv_of_locallyFinite_iUnion
/--
info: 'TopComb.exists_homotopyEquiv_of_locallyFinite_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_locallyFinite_iUnion

#check TopComb.exists_homotopyEquiv_of_iUnion_subcomplex
/--
info: 'TopComb.exists_homotopyEquiv_of_iUnion_subcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_iUnion_subcomplex

#check TopComb.apply_eq_apply_of_finite_range
/--
info: 'TopComb.apply_eq_apply_of_finite_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_apply_of_finite_range

#check TopComb.circleToFour
/--
info: 'TopComb.circleToFour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToFour

#check TopComb.circleToFour_eq_zero
/--
info: 'TopComb.circleToFour_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToFour_eq_zero

#check TopComb.circleToFour_eq_one
/--
info: 'TopComb.circleToFour_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToFour_eq_one

#check TopComb.circleToFour_eq_two
/--
info: 'TopComb.circleToFour_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToFour_eq_two

#check TopComb.circleToFour_eq_three
/--
info: 'TopComb.circleToFour_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleToFour_eq_three

#check TopComb.contractibleSpace_circle_compl
/--
info: 'TopComb.contractibleSpace_circle_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_circle_compl

#check TopComb.exists_im_pos_im_neg
/--
info: 'TopComb.exists_im_pos_im_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_im_pos_im_neg

#check TopComb.exists_isOpen_union_isEmpty_homotopyEquiv
/--
info: 'TopComb.exists_isOpen_union_isEmpty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_union_isEmpty_homotopyEquiv
