module

import TopComb.GCW.AttachCells
import TopComb.GCW.CellAttachmentHomotopy
import TopComb.GCW.Discrete
import TopComb.GCW.Quotient
import TopComb.GCW.Topology
import TopComb.GCW.InducedPushout
import TopComb.GCW.Weyl
import TopComb.GCW.WhiteheadSets
import TopComb.GCW.Obstruction
import TopComb.GCW.ObstructionExtension
import TopComb.GCW.Suspension

/-! # Axiom audit of equivariant CW complexes

Prints the main results of `GCW/` (relative `G`-CW complexes after T. tom Dieck, *Transformation
Groups*, Sections II.1 and II.2) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/GCW.lean`.
-/

-- Adjunction spaces of G-spaces: J is a closed embedding (tom Dieck II(1.1)).
#check @TopComb.AdjunctionSpace.isClosedEmbedding_inr

/--
info: 'TopComb.AdjunctionSpace.isClosedEmbedding_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.isClosedEmbedding_inr

-- F is an open embedding off A (tom Dieck II(1.1)).
#check @TopComb.AdjunctionSpace.isOpenEmbedding_inl_compl

/--
info: 'TopComb.AdjunctionSpace.isOpenEmbedding_inl_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.isOpenEmbedding_inl_compl

-- The action on an adjunction space is continuous for locally compact G.
#check @TopComb.AdjunctionSpace.continuousSMul

/--
info: 'TopComb.AdjunctionSpace.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.continuousSMul

-- Cobase change of G-cofibrations (tom Dieck II(1.2)).
#check @TopComb.AdjunctionSpace.IsGCofibration.range_inr

/--
info: 'TopComb.AdjunctionSpace.IsGCofibration.range_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.IsGCofibration.range_inr

-- Pushout topology of a cell attachment.
#check @TopComb.GCellAttachment.isQuotientMap_total

/--
info: 'TopComb.GCellAttachment.isQuotientMap_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.isQuotientMap_total

-- Existence of cell attachments (tom Dieck II(1.3)).
#check @TopComb.exists_gCellAttachment_adjunction

/--
info: 'TopComb.exists_gCellAttachment_adjunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gCellAttachment_adjunction

-- Attaching cells preserves the Hausdorff property (tom Dieck II(1.4)).
#check @TopComb.GCellAttachment.t2Space

/--
info: 'TopComb.GCellAttachment.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.t2Space

-- Extension over attached cells.
#check @TopComb.GCellAttachment.exists_extend_prod

/--
info: 'TopComb.GCellAttachment.exists_extend_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_extend_prod

-- Cellwise homotopies extend (tom Dieck II(1.5)).
#check @TopComb.GCellAttachment.exists_homotopy_rel

/--
info: 'TopComb.GCellAttachment.exists_homotopy_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_homotopy_rel

-- Relative G-complexes with Hausdorff base are Hausdorff (tom Dieck II(1.6)(i)).
#check @TopComb.RelGCWComplex.t2Space

/--
info: 'TopComb.RelGCWComplex.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.t2Space

-- Closedness is tested on closed cells (tom Dieck II(1.6)(iii)).
#check @TopComb.RelGCWComplex.isClosed_iff_closedCell

/--
info: 'TopComb.RelGCWComplex.isClosed_iff_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isClosed_iff_closedCell

-- Compact subsets meet finitely many cells (tom Dieck II(1.6)(iv)).
#check @TopComb.RelGCWComplex.exists_finset_of_isCompact

/--
info: 'TopComb.RelGCWComplex.exists_finset_of_isCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_finset_of_isCompact

-- Subcomplexes are relative G-complexes (tom Dieck II(1.7)).
#check @TopComb.RelGCWComplex.IsSubcomplex.toRelGCWComplex

/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.toRelGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.toRelGCWComplex

-- Subcomplexes are closed (tom Dieck II(1.7)).
#check @TopComb.RelGCWComplex.IsSubcomplex.isClosed

/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.isClosed

-- Skeleta are subcomplexes (tom Dieck II(1.8)).
#check @TopComb.RelGCWComplex.isSubcomplex_skeletonLT

/--
info: 'TopComb.RelGCWComplex.isSubcomplex_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isSubcomplex_skeletonLT

-- The pair (X, X_n) (tom Dieck II(1.8)).
#check @TopComb.RelGCWComplex.relSkeletonLT

/--
info: 'TopComb.RelGCWComplex.relSkeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.relSkeletonLT

-- Intersections of subcomplexes (tom Dieck II(1.9)).
#check @TopComb.RelGCWComplex.IsSubcomplex.iInter

/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.iInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.iInter

-- Unions of subcomplexes (tom Dieck II(1.9)).
#check @TopComb.RelGCWComplex.IsSubcomplex.iUnion

/--
info: 'TopComb.RelGCWComplex.IsSubcomplex.iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.IsSubcomplex.iUnion

-- Attaching cells to a relative G-complex (tom Dieck II(1.10)).
#check @TopComb.RelGCWComplex.attachCells

/--
info: 'TopComb.RelGCWComplex.attachCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.attachCells

-- A fixed base point as a 0-cell.
#check @TopComb.RelGCWComplex.ofPoint

/--
info: 'TopComb.RelGCWComplex.ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.ofPoint

-- Quotients by subcomplexes (tom Dieck II(1.11)).
#check @TopComb.RelGCWComplex.quotient

/--
info: 'TopComb.RelGCWComplex.quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.quotient

-- Points with isotropy in a closed family (tom Dieck II(1.12)).
#check @TopComb.RelGCWComplex.isSubcomplex_isotropyIn

/--
info: 'TopComb.RelGCWComplex.isSubcomplex_isotropyIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isSubcomplex_isotropyIn

-- Cellular actions of discrete groups (tom Dieck II(1.15)).
#check @TopComb.IsCellularAction.toGCWComplex

/--
info: 'TopComb.IsCellularAction.toGCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.toGCWComplex

-- Restriction to subgroups of discrete groups (tom Dieck II(1.16)).
#check @TopComb.RelGCWComplex.restrict

/--
info: 'TopComb.RelGCWComplex.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.restrict

-- Induced complexes G ×_H Y (tom Dieck II(1.13)).
#check @TopComb.RelGCWComplex.induce

/--
info: 'TopComb.RelGCWComplex.induce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.induce

-- Induction preserves attaching spaces (tom Dieck, Exercise II.1.17.6).
#check @TopComb.TwistedProduct.exists_adjunctionHomeomorph

/--
info: 'TopComb.TwistedProduct.exists_adjunctionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.exists_adjunctionHomeomorph

-- Fixed points of attaching spaces (tom Dieck, Exercise II.1.17.5).
#check @TopComb.AdjunctionSpace.isClosedEmbedding_fixedMap

/--
info: 'TopComb.AdjunctionSpace.isClosedEmbedding_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.isClosedEmbedding_fixedMap

-- The range of the map of fixed point attaching spaces (Exercise II.1.17.5).
#check @TopComb.AdjunctionSpace.range_fixedMap

/--
info: 'TopComb.AdjunctionSpace.range_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdjunctionSpace.range_fixedMap

-- Fixed point sets as NH-complexes (tom Dieck II(1.14)).
#check @TopComb.RelGCWComplex.fixedPoints

/--
info: 'TopComb.RelGCWComplex.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedPoints

-- Fixed point sets for compact Lie groups (tom Dieck II(1.14)).
#check @TopComb.RelGCWComplex.fixedPointsOfLieGroup

/--
info: 'TopComb.RelGCWComplex.fixedPointsOfLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.fixedPointsOfLieGroup

-- NH-complexes in X^H as WH-complexes (tom Dieck II(1.14)).
#check @TopComb.RelGCWComplex.toWeyl

/--
info: 'TopComb.RelGCWComplex.toWeyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.toWeyl

-- Pushing a map of a disk off an open cell.
#check @TopComb.GCellAttachment.exists_homotopy_pushOff

/--
info: 'TopComb.GCellAttachment.exists_homotopy_pushOff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_homotopy_pushOff

-- Compressing a map of a disk one skeleton down.
#check @TopComb.RelGCWComplex.exists_homotopy_skeletonLT

/--
info: 'TopComb.RelGCWComplex.exists_homotopy_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_skeletonLT

-- The pairs (Y^H, Y_n^H) are n-connected (tom Dieck II(2.4)).
#check @TopComb.RelGCWComplex.isNConnectedPair_fixedPoints

/--
info: 'TopComb.RelGCWComplex.isNConnectedPair_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isNConnectedPair_fixedPoints

-- n-connected maps have the disk lifting property (Exercise II.2.11.1).
#check @ContinuousMap.IsNConnected.hasDiskLifting

/--
info: 'ContinuousMap.IsNConnected.hasDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMap.IsNConnected.hasDiskLifting

-- The relative lifting problem for one disk.
#check @TopComb.HasDiskLifting.exists_lift

/--
info: 'TopComb.HasDiskLifting.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasDiskLifting.exists_lift

-- Extending homotopies and lifts over relative G-complexes.
#check @TopComb.RelGCWComplex.exists_extend_lift

/--
info: 'TopComb.RelGCWComplex.exists_extend_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_lift

-- Relative lifting through nu-equivalences (tom Dieck II(2.5)).
#check @TopComb.RelGCWComplex.exists_extend_lift_of_isNuEquivalence

/--
info: 'TopComb.RelGCWComplex.exists_extend_lift_of_isNuEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_lift_of_isNuEquivalence

-- Equivariant cellular approximation (tom Dieck II(2.1)).
#check @TopComb.RelGCWComplex.exists_cellular_homotopy

/--
info: 'TopComb.RelGCWComplex.exists_cellular_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cellular_homotopy

-- The cylinder on a relative G-complex.
#check @TopComb.RelGCWComplex.cylinder

/--
info: 'TopComb.RelGCWComplex.cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cylinder

-- f_* on G-homotopy sets is surjective for Dim X ≤ ν (tom Dieck II(2.6)).
#check @TopComb.RelGCWComplex.surjective_mapRight

/--
info: 'TopComb.RelGCWComplex.surjective_mapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.surjective_mapRight

-- f_* on G-homotopy sets is bijective for Dim X < ν (tom Dieck II(2.6)).
#check @TopComb.RelGCWComplex.bijective_mapRight

/--
info: 'TopComb.RelGCWComplex.bijective_mapRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.bijective_mapRight

-- The equivariant Whitehead theorem (tom Dieck II(2.7)).
#check @TopComb.RelGCWComplex.exists_gHomotopyEquiv

/--
info: 'TopComb.RelGCWComplex.exists_gHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_gHomotopyEquiv

-- For a discrete group, a relative G-complex is a classical relative CW complex with the same
-- skeleta.
#check @TopComb.RelGCWComplex.coe_skeletonLT_toRelCWComplex

/--
info: 'TopComb.RelGCWComplex.coe_skeletonLT_toRelCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.coe_skeletonLT_toRelCWComplex

-- Translations permute the cellular basis (tom Dieck, p. 113).
#check @TopComb.RelGCWComplex.cellularChains_basis

/--
info: 'TopComb.RelGCWComplex.cellularChains_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularChains_basis

-- Free complexes have free cellular chains (tom Dieck, p. 113).
#check @TopComb.RelGCWComplex.cellularChainsIsoFree

/--
info: 'TopComb.RelGCWComplex.cellularChainsIsoFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularChainsIsoFree

-- Equivariant cellular cohomology vanishes without cells (tom Dieck, p. 113).
#check @TopComb.RelGCWComplex.isZero_cellularCohomology_of_isEmpty

/--
info: 'TopComb.RelGCWComplex.isZero_cellularCohomology_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_cellularCohomology_of_isEmpty

-- Functoriality of equivariant cellular cohomology (tom Dieck II(3.5)).
#check @TopComb.RelGCWComplex.cellularCohomologyMap

/--
info: 'TopComb.RelGCWComplex.cellularCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularCohomologyMap

-- The obstruction cochain is a cocycle (tom Dieck II(3.12)).
#check @TopComb.RelGCWComplex.obstructionCochain_isCocycle

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_isCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_isCocycle

-- The obstruction cochain vanishes for extendable maps (tom Dieck II(3.11)).
#check @TopComb.RelGCWComplex.obstructionCochain_eq_zero_of_extends

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_eq_zero_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_eq_zero_of_extends

-- Cellular description of the obstruction cochain (tom Dieck II(3.11)).
#check @TopComb.RelGCWComplex.obstructionCochain_basis

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_basis

-- Naturality of the obstruction cochain in the complex (tom Dieck II(3.11)).
#check @TopComb.RelGCWComplex.obstructionCochain_precomp

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_precomp

-- A vanishing obstruction cochain gives an extension (tom Dieck II(3.11)).
#check @TopComb.RelGCWComplex.exists_extend_of_obstructionCochain_eq_zero

/--
info: 'TopComb.RelGCWComplex.exists_extend_of_obstructionCochain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_of_obstructionCochain_eq_zero

-- Exactness of the obstruction sequence (tom Dieck II(3.11)).
#check @TopComb.RelGCWComplex.obstructionCochain_eq_zero_iff_exists_extend

/--
info: 'TopComb.RelGCWComplex.obstructionCochain_eq_zero_iff_exists_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionCochain_eq_zero_iff_exists_extend

-- The suspension of cellular chains anticommutes with the differentials (tom Dieck II(3.8)).
#check @TopComb.RelGCWComplex.cellularSuspension_d

/--
info: 'TopComb.RelGCWComplex.cellularSuspension_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularSuspension_d
