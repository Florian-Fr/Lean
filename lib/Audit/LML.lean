module

-- A `module`, so that only the public part of each imported module is mapped: as a plain file it
-- comes within about 4% of the default memory-map limit (`vm.max_map_count` 65530).
-- `#print axioms` still sees every proof.

import TopComb.MW.LML.AssemblyClutching
import TopComb.MW.LML.AssemblyDiskClassification
import TopComb.MW.LML.BlockFacet
import TopComb.MW.LML.BlockFacetDescent
import TopComb.MW.LML.BlockFacetGauge
import TopComb.MW.LML.BlockHorn
import TopComb.MW.LML.BlockHornFace
import TopComb.MW.LML.BlockPrismInduction
import TopComb.MW.LML.BlockStability
import TopComb.MW.LML.BlockStabilityZero
import TopComb.MW.LML.CoreSimplexCut
import TopComb.MW.LML.CupPair
import TopComb.MW.LML.FixedCollar
import TopComb.MW.LML.FixedFaceModel
import TopComb.MW.LML.FixedHandleFace
import TopComb.MW.LML.FixedRechartBlock
import TopComb.MW.LML.FixedRechartZero
import TopComb.MW.LML.FixedSheet
import TopComb.MW.LML.FixedSplitDisk
import TopComb.MW.LML.FixedSplitRibbon
import TopComb.MW.LML.FixedSplitTube
import TopComb.MW.LML.GeneralPosition
import TopComb.MW.LML.GeneralPositionContinuation
import TopComb.MW.LML.GeneralPositionCut
import TopComb.MW.LML.GeneralPositionMovingExpansion
import TopComb.MW.LML.GeneralPositionSheet
import TopComb.MW.LML.GeneralPositionSpine
import TopComb.MW.LML.MovingWall
import TopComb.MW.LML.SliceChart
import TopComb.MW.LML.Statement
import TopComb.MW.LML.TubeCube
import TopComb.MW.LML.TubeEquatorBoundedRay
import TopComb.MW.LML.TubeEquatorCancellation
import TopComb.MW.LML.TubeEquatorGermFilling
import TopComb.MW.LML.TubeEquatorMarkedFilling
import TopComb.MW.LML.TubeEquatorSide
import TopComb.MW.LML.TubeShortLocal
import TopComb.MW.LML.TubeZero
import TopComb.MW.LML.UpperBalls
import TopComb.MW.LML.UpperSpineNeighborhood
import TopComb.MW.Main.LMLAll
import TopComb.MW.Main.LMLAngularFixedChart
import TopComb.MW.Main.LMLAngularTower
import TopComb.MW.Main.LMLAssembly
import TopComb.MW.Main.LMLBlockNeighborhood
import TopComb.MW.Main.LMLBoundaryRibbons
import TopComb.MW.Main.LMLDiskProduct
import TopComb.MW.Main.LMLDisks
import TopComb.MW.Main.LMLFinal
import TopComb.MW.Main.LMLFixedChart
import TopComb.MW.Main.LMLFromTube
import TopComb.MW.Main.LMLHudsonCuts
import TopComb.MW.Main.LMLInitialFixedChart
import TopComb.MW.Main.LMLMarkedFaceModel
import TopComb.MW.Main.LMLShrunkFraming
import TopComb.MW.Main.LMLSplitMarkedPair
import TopComb.MW.Main.LMLTubeAngularOverlap
import TopComb.MW.Main.LMLTubeCoboundary
import TopComb.MW.Main.LMLTubeHemisphere
import TopComb.MW.Main.LMLTubeOverlap
import TopComb.MW.Main.LMLTubeStableResult
import TopComb.MW.Main.LMLTubeStableSphere
import TopComb.MW.Main.LMLZero
import TopComb.MW.Main.LMLZeroFraming
import TopComb.Unknot.LMLHudson
import TopComb.Unknot.LMLHudsonSphereCut
import TopComb.Unknot.LMLHudsonSublevel

/-! # Axiom audit: LML

Axiom audit of the relative local model LML(k) (`TopComb.MW.LMLInput`), proved for every `k`
(`TopComb.MW.lmlInput`, `TopComb/MW/Main/LMLAll.lean`), and of Skopenkov's theorem for `w > 0`
in all multiplicities and dimensions, `TopComb.mwPosInput : ∀ r d, MWPosInput r d`
(`TopComb/MW/Main/LMLFinal.lean`), from the MWPos program. The development is
in `TopComb/MW/LML/`, `TopComb/MW/Main/LML*.lean` and `TopComb/Unknot/LML*.lean`. It imports only
the modules it checks. The `rfl` check below asserts that `LMLInput` is the statement of LML as
fixed before its proof. For each main result (71 here), a `#guard_msgs` check that its axioms are
only `propext`, `Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as
`lake env lean -DwarningAsError=true Audit/LML.lean`. -/

-- Relative local model for surgery. The pointwise witness and the conditional assembly have different types.

namespace TopComb.MW
open LinearFrame
private def lmlStatementAtIntegration (k : ℕ) : Prop :=
  ∀ {d ni nr : ℕ} (D : SurgeryData d ni nr k),
    2 * k + 3 ≤ ni + nr - d → d - nr ≤ D.q' →
  ∀ A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ,
    TauCeti.IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) →
    Set.InjOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) →
    (∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x) →
    Set.MapsTo A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) (D.M ∩ Metric.ball 0 1) →
    (∀ p ∈ CubeBd (k + 1) ×ˢ Set.Ioc (0 : ℝ) 1, (A p, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ) →
    ∃ Θ ΘQ ψ ρ, LMLFConclusion D Θ ΘQ ψ ρ ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        (∀ x : CubeBd (k + 1), ∀ t ∈ Set.Icc (0 : ℝ) 2,
          ΘQ ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ)), 0) =
            A ((ρ.toHomeomorph x : Fin (k + 1) → ℝ), 1 - ε * t)) ∧
        Disjoint (Θ '' modelBox k D.q' D.ca D.β)
          ((fun p => (A p, (0 : Fin (d - nr) → ℝ))) '' (CubeBd (k + 1) ×ˢ Set.Ico 0 (1 - 2 * ε)))

example (k : ℕ) : LMLInput k = lmlStatementAtIntegration k := rfl
end TopComb.MW

/-- info: 'TopComb.MW.LML.exists_fixedSheetDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_fixedSheetDisk

/-- info: 'TopComb.MW.LML.exists_raisedMovingDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_raisedMovingDisk

/-- info: 'TopComb.MW.LML.exists_spanningBall_atCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_spanningBall_atCut

/-- info: 'TopComb.MW.LinearFrame.SurgeryData.exists_stableSliceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.SurgeryData.exists_stableSliceChart

/-- info: 'TopComb.MW.LinearFrame.LML.exists_rayCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_rayCoordinates

/-- info: 'TopComb.MW.LinearFrame.LML.exists_fixedChart_of_collaredTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_fixedChart_of_collaredTube

/-- info: 'TopComb.MW.LinearFrame.LML.FixedChart.exists_reparametrize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.FixedChart.exists_reparametrize

/-- info: 'TopComb.MW.LinearFrame.LML.upperOutsideEquiv_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.upperOutsideEquiv_proper

/-- info: 'TopComb.MW.LML.BallWithFace.extend_of_fixedBoundaryProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.BallWithFace.extend_of_fixedBoundaryProduct

/-- info: 'TopComb.MW.LinearFrame.LML.lmlInput_of_relative_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.lmlInput_of_relative_charts

-- Construction of the prescribed annulus and compatible neighborhoods.

/-- info: 'TopComb.MW.LML.exists_annulusContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_annulusContinuation

/-- info: 'TopComb.MW.LinearFrame.LML.nonempty_extendedTube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.nonempty_extendedTube_zero

/-- info: 'TopComb.MW.LinearFrame.LML.ExtendedTube.exists_collaredTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.ExtendedTube.exists_collaredTube

/-- info: 'TopComb.MW.LML.exists_upperSpine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_upperSpine

/-- info: 'TopComb.MW.LML.UpperSpine.exists_ballNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.UpperSpine.exists_ballNeighborhood

/-- info: 'TopComb.MW.LinearFrame.LML.CutCoordinates.exists_movingWallChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.CutCoordinates.exists_movingWallChart

/-- info: 'TopComb.MW.LinearFrame.LML.extends_diskProduct_of_concordance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.extends_diskProduct_of_concordance

/-- info: 'TopComb.MW.LinearFrame.LML.lmlInput_of_extendedTubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.lmlInput_of_extendedTubes

/-- info: 'TopComb.MW.LinearFrame.LML.exists_splitCollaredTube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_splitCollaredTube_zero

/-- info: 'TopComb.MW.LinearFrame.LML.CollaredTube.exists_proper_halfMeridian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.CollaredTube.exists_proper_halfMeridian

/-- info: 'TopComb.MW.LML.UpperSpine.exists_movingExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.UpperSpine.exists_movingExpansion

/-- info: 'TopComb.MW.LML.exists_proper_upper_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_proper_upper_neighborhood

/-- info: 'TopComb.MW.LML.UpperSpine.exists_initialDiskProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.UpperSpine.exists_initialDiskProduct

/-- info: 'TopComb.MW.LML.fixedBoundaryProduct_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.fixedBoundaryProduct_one

/-- info: 'TopComb.MW.LinearFrame.LML.diskConcordant_or_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.diskConcordant_or_reflection

/-- info: 'TopComb.MW.LinearFrame.LML.exists_dividedRibbon_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_dividedRibbon_zero

/-- info: 'TopComb.MW.LML.exists_upper_ribbon_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.exists_upper_ribbon_comparisons

/-- info: 'TopComb.MW.LinearFrame.LML.exists_modelHalf_faceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_modelHalf_faceMap

/-- info: 'TopComb.MW.LinearFrame.LML.FixedChart.canRechart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.FixedChart.canRechart_zero

/-- info: 'TopComb.MW.LinearFrame.LML.blockRimStability_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.blockRimStability_zero

/-- info: 'TopComb.MW.LinearFrame.LML.exists_shrunk_upper_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_shrunk_upper_disk

/-- info: 'TopComb.MW.LinearFrame.LML.exists_shrunk_unframed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_shrunk_unframed_zero

/-- info: 'TopComb.MW.LinearFrame.LML.rimExtends_of_fixes_last_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.rimExtends_of_fixes_last_facet

/-- info: 'TopComb.MW.LML.eventually_tongueCutGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.eventually_tongueCutGeometry

/-- info: 'TopComb.MW.LML.sphereCut_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.sphereCut_balls

/-- info: 'TopComb.MW.LinearFrame.LML.lmlInput_zero_of_fixedCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.lmlInput_zero_of_fixedCharts

/-- info: 'TopComb.MW.LML.MarkedFace.compare_model_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.MarkedFace.compare_model_faces

/-- info: 'TopComb.MW.LinearFrame.LML.RelativeProblem.exists_fixedChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RelativeProblem.exists_fixedChart_zero

/-- info: 'TopComb.MW.LML.productCutConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.productCutConstruction

/-- info: 'TopComb.MW.LML.fixedBoundaryProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.fixedBoundaryProduct

/-- info: 'TopComb.MW.LML.BallWithFace.extend_complementaryProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.BallWithFace.extend_complementaryProduct

/-- info: 'TopComb.MW.lmlInput_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.lmlInput_zero

example : TopComb.MW.LMLInput 0 := TopComb.MW.lmlInput_zero

/-- info: 'TopComb.MW.LinearFrame.LML.exists_extend_boundaryFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_extend_boundaryFace

/-- info: 'TopComb.MW.LML.BlockHorn.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LML.BlockHorn.extend

/-- info: 'TopComb.MW.LinearFrame.LML.eventually_align_pole_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.eventually_align_pole_caps

/-- info: 'TopComb.MW.LinearFrame.LML.exists_coreSimplexCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_coreSimplexCut

/-- info: 'TopComb.MW.LinearFrame.LML.exists_shrunk_unframed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_shrunk_unframed

/-- info: 'TopComb.MW.LinearFrame.LML.exists_fixedHandleFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_fixedHandleFace

/-- info: 'TopComb.MW.LinearFrame.LML.CollaredTube.fixedChart_of_angularWall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.CollaredTube.fixedChart_of_angularWall

/-- info: 'TopComb.MW.LinearFrame.LML.exists_north_block_correction_of_fixed_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_north_block_correction_of_fixed_pole

/-- info: 'TopComb.MW.LinearFrame.LML.exists_face_sectionMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_face_sectionMotion

/-- info: 'TopComb.MW.LinearFrame.LML.blockRimStability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.blockRimStability

/-- info: 'TopComb.MW.LinearFrame.LML.FixedChart.rechart_transverseBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.FixedChart.rechart_transverseBlock

/-- info: 'TopComb.MW.LinearFrame.LML.ExtendedTube.exists_fixedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.ExtendedTube.exists_fixedChart

/-- info: 'TopComb.MW.LinearFrame.LML.RelativeProblem.hasRelativeLocalModel_of_initialChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RelativeProblem.hasRelativeLocalModel_of_initialChart

/-- info: 'TopComb.MW.LinearFrame.LML.lmlInput_of_annularTubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.lmlInput_of_annularTubes

/-- info: 'TopComb.MW.LinearFrame.LML.RibbonBaseCut.exists_normal_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RibbonBaseCut.exists_normal_patches

/-- info: 'TopComb.MW.LinearFrame.LML.RibbonBaseCut.exists_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RibbonBaseCut.exists_transition

/-- info: 'TopComb.MW.LinearFrame.LML.nonempty_extendedTube_of_locallyInjectiveStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.nonempty_extendedTube_of_locallyInjectiveStrip

/-- info: 'TopComb.MW.LinearFrame.LML.TubeEquator.exists_fixed_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.TubeEquator.exists_fixed_side

/-- info: 'TopComb.MW.LinearFrame.LML.stabilized_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.stabilized_coboundary

/-- info: 'TopComb.MW.LinearFrame.LML.RibbonBaseCut.eventually_angularTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RibbonBaseCut.eventually_angularTransition

/-- info: 'TopComb.MW.LinearFrame.LML.RimExtends.of_stabilizeMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RimExtends.of_stabilizeMany

/-- info: 'TopComb.MW.LinearFrame.LML.exists_markedFilling_of_stableGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.exists_markedFilling_of_stableGerm

/-- info: 'TopComb.MW.LinearFrame.LML.TubeEquator.exists_markedFilling_of_diskGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.TubeEquator.exists_markedFilling_of_diskGerm

/-- info: 'TopComb.MW.LinearFrame.LML.TubeEquator.exists_bounded_northRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.TubeEquator.exists_bounded_northRay

example : ∀ k, TopComb.MW.LMLInput k := TopComb.MW.lmlInput
example : ∀ r d, TopComb.MWPosInput r d := TopComb.mwPosInput

/-- info: 'TopComb.MW.LinearFrame.LML.PhysicalWall.exists_stable_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.PhysicalWall.exists_stable_sphere

/-- info: 'TopComb.MW.LinearFrame.LML.PhysicalWall.extendedTube_of_stableSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.PhysicalWall.extendedTube_of_stableSphere

/-- info: 'TopComb.MW.LinearFrame.LML.RelativeProblem.exists_extendedTube_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.LinearFrame.LML.RelativeProblem.exists_extendedTube_succ

/-- info: 'TopComb.MW.lmlInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MW.lmlInput

/-- info: 'TopComb.mwPosInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mwPosInput
