import TopComb.MW.GenPos.Main
import TopComb.MW.GenPos.PushOff
import TopComb.MW.GenPos.PushOffAll
import TopComb.MW.GenPos.PushOffK.ConeEmbed
import TopComb.MW.GenPos.PushOffK.Links
import TopComb.MW.GenPos.PushOneMain
import TopComb.MW.Global.Ball.Interface
import TopComb.MW.Global.Ball.Lemma
import TopComb.MW.Global.Ball.LocInj
import TopComb.MW.Global.Ball.Stmt
import TopComb.MW.Global.Induction
import TopComb.MW.Global.Interfaces
import TopComb.MW.Global.LowConnProd
import TopComb.MW.L4.AgreeConf
import TopComb.MW.L4.FrOntoLin
import TopComb.MW.L4.PDrInj
import TopComb.MW.LinearFrame.Approx
import TopComb.MW.LinearFrame.Bridge.Assemble
import TopComb.MW.LinearFrame.Bridge.DimTools
import TopComb.MW.LinearFrame.Bridge.Final
import TopComb.MW.LinearFrame.Bridge.KillDisc
import TopComb.MW.LinearFrame.Bridge.LevelShift
import TopComb.MW.LinearFrame.Bridge.NewSheet
import TopComb.MW.LinearFrame.Bridge.SwapModel
import TopComb.MW.LinearFrame.Bridge.Transport
import TopComb.MW.LinearFrame.ConeBall
import TopComb.MW.LinearFrame.Extension
import TopComb.MW.LinearFrame.GLStab
import TopComb.MW.LinearFrame.Model
import TopComb.MW.LinearFrame.Ordering
import TopComb.MW.LinearFrame.RelApproxBridge
import TopComb.MW.LinearFrame.SurgeryData
import TopComb.MW.Main.Final
import TopComb.MW.Main.Global
import TopComb.MW.Main.Lemma23
import TopComb.MW.Main.R2
import TopComb.MW.Main.R2Inputs
import TopComb.MW.Main.R3LML
import TopComb.MW.Main.R3Open
import TopComb.MW.Main.Target
import TopComb.MW.Main.Unknotting
import TopComb.MW.PLB.Concentrate
import TopComb.MW.PLB.ConeImage
import TopComb.MW.PLB.ConeLoop
import TopComb.MW.PLB.ConeNumerics
import TopComb.MW.PLB.Core
import TopComb.MW.PLB.CutDown.Bridge
import TopComb.MW.PLB.CutDown.Core
import TopComb.MW.PLB.CutDown.Dim
import TopComb.MW.PLB.CutDown.Discharge
import TopComb.MW.PLB.CutDown.OffDiag
import TopComb.MW.PLB.CutDown.Stmt
import TopComb.MW.PLB.CutDownLemmaX
import TopComb.MW.PLB.Endpoint
import TopComb.MW.PLB.Fan
import TopComb.MW.PLB.Finger.Stmt
import TopComb.MW.PLB.Realization
import TopComb.MW.PLB.SliceManifold
import TopComb.MW.PLB.SlicingCE
import TopComb.MW.PLB.SlicingChart
import TopComb.MW.PLB.SlicingProof
import TopComb.MW.PLB.Statements
import TopComb.MW.R2.Disjunction
import TopComb.MW.R2.Freudenthal
import TopComb.MW.R2.Interface
import TopComb.MW.R2.Realization
import TopComb.MW.R2.Unknot
import TopComb.Unknot.PairNbhdCollar
import TopComb.Unknot.UnknotInduction
import TopComb.MW.LinearFrame.GLPath

/-! # Axiom audit: MW

Axiom audit of the Mabillard–Wagner/Skopenkov intersection-removal program (`TopComb/MW/`): general
position and push-offs, the `r = 2` removal, the PL route for `r ≥ 3` (`MW/PLB`, `MW/L4`), the
linear frame, the globalization, and the endpoints `mwPosInput_two` (unconditional) and
`mwPosInput_all_of_lml` (from `∀ k, LMLInput k`), from the MWPos program. LML itself (`lmlInput`)
and the unconditional `TopComb.mwPosInput` are audited in `Audit/LML.lean`. It imports only the
modules it checks. For each main result (128 here), a `#guard_msgs` check that its axioms are only
`propext`, `Classical.choice` and `Quot.sound`. Run by `scripts/verify.sh` as
`lake env lean -DwarningAsError=true Audit/MW.lean`. -/

-- The target statement (`MWPosInput`, from papers/2612.02152).
#check TopComb.MW.Target

/-- info: 'TopComb.MW.target_of_mwInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.target_of_mwInput

-- The Ball package: BallLemma♭ with Annulus♭, and Completion♭ (the interface between the local and global steps).

#check TopComb.MW.exists_ballLemma

/-- info: 'TopComb.MW.exists_ballLemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.exists_ballLemma

-- The globalization: Skopenkov Thm 4.1 against the interfaces of Global/Interfaces.lean; MWPosInput; MWInput for r = 2, under MWCodim3, or with C1; the r = 2 P-fix assembly.

#check TopComb.MW.mwPosInput_of_local

/-- info: 'TopComb.MW.mwPosInput_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_of_local

#check TopComb.MW.mwPosInput_two_of_local

/-- info: 'TopComb.MW.mwPosInput_two_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_local

#check TopComb.MW.mwPosInput_two_pfix

/-- info: 'TopComb.MW.mwPosInput_two_pfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_pfix

#check TopComb.MW.mwInput_two_pfix

/-- info: 'TopComb.MW.mwInput_two_pfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_pfix

#check TopComb.MW.mwInput_two_of_local

/-- info: 'TopComb.MW.mwInput_two_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_local

#check TopComb.MW.mwInput_of_local

/-- info: 'TopComb.MW.mwInput_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_of_local

#check TopComb.MW.mwCodim3_two

/-- info: 'TopComb.MW.mwCodim3_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwCodim3_two

#check TopComb.MW.FamilyClass.hasPL_pfix

/-- info: 'TopComb.MW.FamilyClass.hasPL_pfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.FamilyClass.hasPL_pfix

#check TopComb.MW.target_of_local

/-- info: 'TopComb.MW.target_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.target_of_local

#check TopComb.MW.exists_noCoincidence_of_local

/-- info: 'TopComb.MW.exists_noCoincidence_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.exists_noCoincidence_of_local

#check TopComb.MW.exists_fr_mem_Ydel

/-- info: 'TopComb.MW.exists_fr_mem_Ydel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.exists_fr_mem_Ydel

#check TopComb.MW.lowConnProd

/-- info: 'TopComb.MW.lowConnProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.lowConnProd

-- Ball package: injectivity of f on the disks under local injectivity; generic interpolations.

#check TopComb.MW.exists_ballLemma_injOn

/-- info: 'TopComb.MW.exists_ballLemma_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.exists_ballLemma_injOn

#check TopComb.MW.exists_ballLemma_interp

/-- info: 'TopComb.MW.exists_ballLemma_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.exists_ballLemma_interp

-- The r = 2 local theorems, against Prop hypotheses ZeemanU1Stmt and FrInjProdStmt / FrOntoProdStmt.

#check TopComb.MW.R2.localDisjunction2

/-- info: 'TopComb.MW.R2.localDisjunction2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.R2.localDisjunction2

#check TopComb.MW.R2.localRealization2

/-- info: 'TopComb.MW.R2.localRealization2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.R2.localRealization2

-- The Ball Lemma interface, proved (local injectivity via generic interpolations).

#check TopComb.MW.ballLemmaStmt

/-- info: 'TopComb.MW.ballLemmaStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.ballLemmaStmt

#check TopComb.MW.nonempty_ballData

/-- info: 'TopComb.MW.nonempty_ballData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.nonempty_ballData

#check TopComb.MW.plApprox_li

/-- info: 'TopComb.MW.plApprox_li' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.plApprox_li

-- Status of r = 2: MWPosInput 2 d follows from the two r = 2 local statements alone (the Ball Lemma is proved).

example {d : ℕ} (ld : TopComb.MW.LocalDisjunctionStmt 2 d (TopComb.MW.FamilyClass.pfix 2 d))
    (lr : TopComb.MW.LocalRealizationStmt 2 d (TopComb.MW.FamilyClass.pfix 2 d)) :
    TopComb.MWPosInput 2 d :=
  TopComb.MW.mwPosInput_two_pfix ld lr (fun k => TopComb.MW.ballLemmaStmt 2 d k)

-- The r = 2 theorem: MWPosInput 2 d and MWInput 2 d from unknotting (ZeemanU1Stmt) and Freudenthal in product form (FrInjProdStmt, FrOntoProdStmt); these three are library statements, not citations.

#check TopComb.MW.localDisjunctionStmt_pfix

/-- info: 'TopComb.MW.localDisjunctionStmt_pfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.localDisjunctionStmt_pfix

#check TopComb.MW.localRealizationStmt_pfix

/-- info: 'TopComb.MW.localRealizationStmt_pfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.localRealizationStmt_pfix

#check TopComb.MW.mwPosInput_two_of_U1

/-- info: 'TopComb.MW.mwPosInput_two_of_U1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_U1

#check TopComb.MW.mwInput_two_of_U1

/-- info: 'TopComb.MW.mwInput_two_of_U1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_U1

#check TopComb.MW.mwPosInput_two_of_zeeman_freudenthal

/-- info: 'TopComb.MW.mwPosInput_two_of_zeeman_freudenthal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_zeeman_freudenthal

#check TopComb.MW.mwInput_two_of_zeeman_freudenthal

/-- info: 'TopComb.MW.mwInput_two_of_zeeman_freudenthal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_zeeman_freudenthal

-- Freudenthal in product form: FrInjProdStmt and FrOntoProdStmt, proved.

#check TopComb.MW.R2.frInjProdStmt

/-- info: 'TopComb.MW.R2.frInjProdStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.R2.frInjProdStmt

#check TopComb.MW.R2.frOntoProdStmt

/-- info: 'TopComb.MW.R2.frOntoProdStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.R2.frOntoProdStmt

-- The r = 2 theorem from Zeeman unknotting alone (the Ball Lemma and Freudenthal in product form are proved).

#check TopComb.MW.mwPosInput_two_of_zeeman

/-- info: 'TopComb.MW.mwPosInput_two_of_zeeman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_zeeman

#check TopComb.MW.mwInput_two_of_zeeman

/-- info: 'TopComb.MW.mwInput_two_of_zeeman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_zeeman

#check TopComb.MW.R2.zeemanU1Stmt_of_unknotBall

/-- info: 'TopComb.MW.R2.zeemanU1Stmt_of_unknotBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.R2.zeemanU1Stmt_of_unknotBall

-- The r = 2 theorem from Zeeman's unknotting theorem for proper ball pairs (∀ p, UnknotBallStmt p), the target of the unknotting induction.

#check TopComb.MW.mwPosInput_two_of_unknotBall

/-- info: 'TopComb.MW.mwPosInput_two_of_unknotBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_unknotBall

#check TopComb.MW.mwInput_two_of_unknotBall

/-- info: 'TopComb.MW.mwInput_two_of_unknotBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_unknotBall

-- Linear frames for LML-F: ordering lemma, the Stiefel extension LF1 and the stabilization LF3 (continuous), absolute PL approximation.

#check TopComb.MW.LinearFrame.LMLFStmt

#check TopComb.MW.LinearFrame.ambient_max_rank

/-- info: 'TopComb.MW.LinearFrame.ambient_max_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.ambient_max_rank

#check TopComb.MW.LinearFrame.exists_stief_extension

/-- info: 'TopComb.MW.LinearFrame.exists_stief_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.exists_stief_extension

#check TopComb.MW.LinearFrame.exists_glPos_extension_of_stab

/-- info: 'TopComb.MW.LinearFrame.exists_glPos_extension_of_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.exists_glPos_extension_of_stab

#check TopComb.MW.LinearFrame.exists_pl_approx_mapsTo

/-- info: 'TopComb.MW.LinearFrame.exists_pl_approx_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.exists_pl_approx_mapsTo

#check TopComb.MW.LinearFrame.Model.mem_Pstar_iff

/-- info: 'TopComb.MW.LinearFrame.Model.mem_Pstar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.Model.mem_Pstar_iff

-- Linear frames: column compression from GL⁺₃ to all n.

-- The r ≥ 3 endpoint against the PL-B component statements: MWInput r d for 3 ≤ r, 2r ≤ d, from the parts.

#check TopComb.MW.L4.mwCodim3_of_le

/-- info: 'TopComb.MW.L4.mwCodim3_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwCodim3_of_le

#check TopComb.MW.L4.mwInput_of_parts

/-- info: 'TopComb.MW.L4.mwInput_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwInput_of_parts

#check TopComb.MW.L4.mwPosInput_of_parts

/-- info: 'TopComb.MW.L4.mwPosInput_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwPosInput_of_parts

#check TopComb.MW.FamilyClass.hasPL_pl

/-- info: 'TopComb.MW.FamilyClass.hasPL_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.FamilyClass.hasPL_pl

-- Product desuspension for r ≥ 3 (PDrInjStmt) and Freudenthal surjectivity in the linear model (FrOntoLinStmt), unconditional.

#check TopComb.MW.L4.pdrInjStmt

/-- info: 'TopComb.MW.L4.pdrInjStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.pdrInjStmt

#check TopComb.MW.L4.frOntoLinStmt

/-- info: 'TopComb.MW.L4.frOntoLinStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.frOntoLinStmt

#check TopComb.MW.L4.agreeAlong_of_diff

/-- info: 'TopComb.MW.L4.agreeAlong_of_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.agreeAlong_of_diff

#check TopComb.MW.L4.zeemanU1PLStmt_of_unknotBall

/-- info: 'TopComb.MW.L4.zeemanU1PLStmt_of_unknotBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.zeemanU1PLStmt_of_unknotBall

#check TopComb.MW.L4.relPLApproxStmt

/-- info: 'TopComb.MW.L4.relPLApproxStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.relPLApproxStmt

-- Fingers into the linear model (FingerStmt).

#check TopComb.MW.L4.fingerStmt

/-- info: 'TopComb.MW.L4.fingerStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.fingerStmt

#check TopComb.MW.L4.fingerStmt'

/-- info: 'TopComb.MW.L4.fingerStmt'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.fingerStmt'

-- The r ≥ 3 local disjunction from its parts (fan step, induction from the r = 2 base, PL output).

#check TopComb.MW.L4.localDisjunction_of_parts

/-- info: 'TopComb.MW.L4.localDisjunction_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.localDisjunction_of_parts

#check TopComb.MW.L4.ldSharp

/-- info: 'TopComb.MW.L4.ldSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.ldSharp

#check TopComb.MW.L4.fanStep

/-- info: 'TopComb.MW.L4.fanStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.fanStep

#check TopComb.MW.L4.ldSol_core

/-- info: 'TopComb.MW.L4.ldSol_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.ldSol_core

-- Linear frames: the multi-parameter disp over simplices and over a finite complex.

-- SlicingStmt is a theorem (Lemma CE by chain representations, slice charts, the global χ).

#check (TopComb.MW.L4.Slicing.slicingStmt : TopComb.MW.L4.SlicingStmt)

#check TopComb.MW.L4.Slicing.slicingStmt

/-- info: 'TopComb.MW.L4.Slicing.slicingStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.Slicing.slicingStmt

#check TopComb.MW.L4.Slicing.exists_sliceChart

/-- info: 'TopComb.MW.L4.Slicing.exists_sliceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.Slicing.exists_sliceChart

#check TopComb.MW.L4.Slicing.isPiecewiseAffineOn_ceMap

/-- info: 'TopComb.MW.L4.Slicing.isPiecewiseAffineOn_ceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.Slicing.isPiecewiseAffineOn_ceMap

#check TopComb.MW.L4.Slicing.eq_of_isChainRep

/-- info: 'TopComb.MW.L4.Slicing.eq_of_isChainRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.Slicing.eq_of_isChainRep

-- Linear frames: chart injectivity by frame scaling.

-- CutDownStmt (with 0 < q) from Lemma X and CollapsibleSublevelBallStmt.

#check TopComb.MW.L4.cutDownStmt_of'

/-- info: 'TopComb.MW.L4.cutDownStmt_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt_of'

#check TopComb.MW.L4.sliceBallStmt_of

/-- info: 'TopComb.MW.L4.sliceBallStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.sliceBallStmt_of

#check TopComb.MW.L4.cutDownStmt_of

/-- info: 'TopComb.MW.L4.cutDownStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt_of

#check TopComb.MW.L4.CutDown.exists_cutDown_core

/-- info: 'TopComb.MW.L4.CutDown.exists_cutDown_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.CutDown.exists_cutDown_core

#check TopComb.MW.L4.CutDown.tup_mapsTo_offDiag

/-- info: 'TopComb.MW.L4.CutDown.tup_mapsTo_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.CutDown.tup_mapsTo_offDiag

#check TopComb.MW.L4.SlicedConfig.dimLE_M

/-- info: 'TopComb.MW.L4.SlicedConfig.dimLE_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.SlicedConfig.dimLE_M

#check TopComb.PolyCollapsible.nonempty

/-- info: 'TopComb.PolyCollapsible.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PolyCollapsible.nonempty

-- Linear frames: the wall instance, and the first two steps of the disc frame.

-- Lemma X (SliceManifoldStmt, with interior clause), links in products; the bridge to cut-down.

#check TopComb.MW.L4.sliceManifoldStmt

/-- info: 'TopComb.MW.L4.sliceManifoldStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.sliceManifoldStmt

#check TopComb.MW.L4.sliceManifoldNewStmt

/-- info: 'TopComb.MW.L4.sliceManifoldNewStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.sliceManifoldNewStmt

/-- info: 'TopComb.unknotBallStmt_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.unknotBallStmt_all

#check TopComb.MW.mwPosInput_two_of_unknotInputs

/-- info: 'TopComb.MW.mwPosInput_two_of_unknotInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_unknotInputs

#check TopComb.MW.mwInput_two_of_unknotInputs

/-- info: 'TopComb.MW.mwInput_two_of_unknotInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwInput_two_of_unknotInputs

-- Local realization for r ≥ 3 (unconditional), the r ≥ 3 endpoint from the remaining inputs; the bridge with slicing and the unknotting inputs.

#check TopComb.MW.L4.localRealization_of_parts

/-- info: 'TopComb.MW.L4.localRealization_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.localRealization_of_parts

#check TopComb.MW.L4.localRealization

/-- info: 'TopComb.MW.L4.localRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.localRealization

#check TopComb.MW.L4.LR.lr_of_fing

/-- info: 'TopComb.MW.L4.LR.lr_of_fing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.LR.lr_of_fing

#check TopComb.MW.L4.LR.exists_concentrate

/-- info: 'TopComb.MW.L4.LR.exists_concentrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.LR.exists_concentrate

#check TopComb.MW.L4.mwInput_of_open

/-- info: 'TopComb.MW.L4.mwInput_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwInput_of_open

#check TopComb.MW.L4.mwPosInput_of_open

/-- info: 'TopComb.MW.L4.mwPosInput_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwPosInput_of_open

#check TopComb.MW.L4.mwPosInput_of_unknotInputs

/-- info: 'TopComb.MW.L4.mwPosInput_of_unknotInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwPosInput_of_unknotInputs

-- Linear frames: secant transversality htrG on pieces and walls, globalized; one common frame scale. Cut-down from RS 3.27 alone; r >= 3 endpoint with it.

#check TopComb.MW.L4.cutDownStmt_of_csb

/-- info: 'TopComb.MW.L4.cutDownStmt_of_csb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt_of_csb

#check TopComb.MW.L4.mwPosInput_of_unknotInputs_surg

/-- info: 'TopComb.MW.L4.mwPosInput_of_unknotInputs_surg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwPosInput_of_unknotInputs_surg

-- The target: MWPosInput r d for all r, d from the surgery steps; vacuity for d < 2r.

#check TopComb.MW.mwPosInput_of_lt

/-- info: 'TopComb.MW.mwPosInput_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_of_lt

#check TopComb.MW.mwPosInput_all_of_open

/-- info: 'TopComb.MW.mwPosInput_all_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_all_of_open

/-- The top-level statement: `MWPosInput r d` for all `r`, `d`, from exactly the open statements. -/
example : (∀ k, TopComb.MW.L4.SurgStepStmt k) →
    ∀ r d, TopComb.MWPosInput r d :=
  TopComb.MW.mwPosInput_all_of_open

-- Linear frames, disc frame step 3 and frame pinning: GL⁺ path-connected, the Q₁ relation, frames pinned at junction points.

#check TopComb.MW.LinearFrame.glPos_joinedIn_one

/-- info: 'TopComb.MW.LinearFrame.glPos_joinedIn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.glPos_joinedIn_one

#check TopComb.MW.L4.wp8_numerics

/-- info: 'TopComb.MW.L4.wp8_numerics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.wp8_numerics

-- Linear frames, D̄ geometry: the cone map over the sup-norm sphere, generic cones over PL spheres are PL balls (any dimension).

#check TopComb.MW.LinearFrame.isPiecewiseAffineOn_coneMap

/-- info: 'TopComb.MW.LinearFrame.isPiecewiseAffineOn_coneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.isPiecewiseAffineOn_coneMap

#check TopComb.MW.LinearFrame.injOn_coneMap

/-- info: 'TopComb.MW.LinearFrame.injOn_coneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.injOn_coneMap

#check TopComb.MW.LinearFrame.isPLBallIn_coneOver_of_sphere

/-- info: 'TopComb.MW.LinearFrame.isPLBallIn_coneOver_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.isPLBallIn_coneOver_of_sphere

#check TopComb.MW.LinearFrame.eventually_generic_isPLBallIn_coneOver_sphere

/--
info: 'TopComb.MW.LinearFrame.eventually_generic_isPLBallIn_coneOver_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.eventually_generic_isPLBallIn_coneOver_sphere

#check TopComb.MW.L4.collapsibleSublevelBallStmt_of

/-- info: 'TopComb.MW.L4.collapsibleSublevelBallStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.collapsibleSublevelBallStmt_of

#check TopComb.MW.L4.cutDownStmt_of''

/-- info: 'TopComb.MW.L4.cutDownStmt_of''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt_of''

-- Linear frames, D̄ geometry continued: gauge cones, the pillow, the generic apex for D̄^up.

-- The surgery-step bridge, auxiliary results: the level shift of the cube, DimLE under PL maps, slices.

#check TopComb.MW.LinearFrame.levelUp_levelDown

/-- info: 'TopComb.MW.LinearFrame.levelUp_levelDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.levelUp_levelDown

#check TopComb.MW.LinearFrame.levelDown_levelUp

/-- info: 'TopComb.MW.LinearFrame.levelDown_levelUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.levelDown_levelUp

#check TopComb.MW.LinearFrame.isPiecewiseAffineOn_levelDown

/-- info: 'TopComb.MW.LinearFrame.isPiecewiseAffineOn_levelDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.isPiecewiseAffineOn_levelDown

#check TopComb.MW.LinearFrame.norm_levelDown_eq_one_iff

/-- info: 'TopComb.MW.LinearFrame.norm_levelDown_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.norm_levelDown_eq_one_iff

#check TopComb.MW.LinearFrame.DimLE.image_of_pl

/-- info: 'TopComb.MW.LinearFrame.DimLE.image_of_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.DimLE.image_of_pl

#check TopComb.MW.LinearFrame.dimLE_slice

/-- info: 'TopComb.MW.LinearFrame.dimLE_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.dimLE_slice

#check TopComb.MW.L4.collapsibleSublevelBallStmt

/-- info: 'TopComb.MW.L4.collapsibleSublevelBallStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.collapsibleSublevelBallStmt

#check TopComb.MW.L4.cutDownStmt_of'''

/-- info: 'TopComb.MW.L4.cutDownStmt_of'''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt_of'''

#check TopComb.MW.L4.cutDownStmt

/-- info: 'TopComb.MW.L4.cutDownStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.cutDownStmt

-- Cone-building from the surgery steps.

#check TopComb.MW.L4.coneBuildStmt_of

/-- info: 'TopComb.MW.L4.coneBuildStmt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.coneBuildStmt_of

#check TopComb.MW.L4.mwPosInput_of_open_surg

/-- info: 'TopComb.MW.L4.mwPosInput_of_open_surg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.mwPosInput_of_open_surg

-- The surgery-step bridge: the SurgeryData of one surgery step in the global sliced chart.

#check TopComb.MW.LinearFrame.exists_surgeryData

/-- info: 'TopComb.MW.LinearFrame.exists_surgeryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.exists_surgeryData

#check TopComb.MW.LinearFrame.norm_T_eq_one_iff

/-- info: 'TopComb.MW.LinearFrame.norm_T_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.norm_T_eq_one_iff

-- General position of proper PL families rel ∂, no citation.

#check TopComb.MW.L4.genPosFamStmt

/-- info: 'TopComb.MW.L4.genPosFamStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.genPosFamStmt

#check TopComb.MW.GenPosFam.genPosFam

/-- info: 'TopComb.MW.GenPosFam.genPosFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.GenPosFam.genPosFam

-- The surgery-step bridge, core: the new sheet against SwapStmt.

#check TopComb.MW.LinearFrame.isPiecewiseAffineOn_newSheet

/-- info: 'TopComb.MW.LinearFrame.isPiecewiseAffineOn_newSheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.isPiecewiseAffineOn_newSheet

#check TopComb.MW.LinearFrame.injOn_newSheet

/-- info: 'TopComb.MW.LinearFrame.injOn_newSheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.injOn_newSheet

#check TopComb.MW.LinearFrame.newSheet_proper

/-- info: 'TopComb.MW.LinearFrame.newSheet_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.newSheet_proper

-- PushOffStmt 0 and the generic segment step.

#check TopComb.MW.LinearFrame.pushOffStmt_zero

/-- info: 'TopComb.MW.LinearFrame.pushOffStmt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.pushOffStmt_zero

#check TopComb.MW.GenPosFam.exists_generic_segment

/-- info: 'TopComb.MW.GenPosFam.exists_generic_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.GenPosFam.exists_generic_segment

#check TopComb.MW.GenPosFam.not_dimLE_of_mem_nhdsWithin

/-- info: 'TopComb.MW.GenPosFam.not_dimLE_of_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.GenPosFam.not_dimLE_of_mem_nhdsWithin

#check TopComb.MW.L4.coneImageCollapsesStmt

/-- info: 'TopComb.MW.L4.coneImageCollapsesStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.L4.coneImageCollapsesStmt

-- Zeeman's Lemma 23 (blisters, stage, start lemma).

#check TopComb.MW.lemma23Stmt

/-- info: 'TopComb.MW.lemma23Stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.lemma23Stmt

-- junction_cap against CapStmt: the cap perturbation, the ambient step, the induction over junctions.

#check TopComb.MW.baseStepColumnStmt

/-- info: 'TopComb.MW.baseStepColumnStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.baseStepColumnStmt

#check TopComb.MW.unknotBallStmt_all_of_collar

/-- info: 'TopComb.MW.unknotBallStmt_all_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.unknotBallStmt_all_of_collar

#check TopComb.MW.mwPosInput_two_of_collar

/-- info: 'TopComb.MW.mwPosInput_two_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two_of_collar

/-- `MWPosInput 2 d` for all `d`, from the pair collar alone (superseded by `mwPosInput_two`). -/
example : (∀ q n, TopComb.PairCollarStmt q n) → ∀ d, TopComb.MWPosInput 2 d :=
  TopComb.MW.mwPosInput_two_of_collar

-- The model swap P₀′ ≅ P*: explicit cup parametrisations and a cone extension.

#check TopComb.MW.LinearFrame.swapStmt

/-- info: 'TopComb.MW.LinearFrame.swapStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.swapStmt

-- junction_cap with the orientation clause; the prescribed-frame htrG variant; the last column.

-- Linear frames: the frozen-columns frame field.

-- The surgery-step bridge: the surgery step from LML, the push-off and the two-ended annulus.

#check TopComb.MW.LMLInput

#check TopComb.MW.LinearFrame.Final.killAnnulus_of_clauses

/-- info: 'TopComb.MW.LinearFrame.Final.killAnnulus_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.Final.killAnnulus_of_clauses

#check TopComb.MW.LinearFrame.surgStepStmt_of_lml_clauses

/-- info: 'TopComb.MW.LinearFrame.surgStepStmt_of_lml_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.surgStepStmt_of_lml_clauses

#check TopComb.MW.LinearFrame.KillDisc.exists_killDisc

/-- info: 'TopComb.MW.LinearFrame.KillDisc.exists_killDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.KillDisc.exists_killDisc

#check TopComb.MW.surgStepStmt_all

/-- info: 'TopComb.MW.surgStepStmt_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.surgStepStmt_all

#check TopComb.MW.mwPosInput_all_of_lml

/-- info: 'TopComb.MW.mwPosInput_all_of_lml' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_all_of_lml

/-- The target from its one cited statement: LML(k) with the tube clauses (all `k`). -/
example : (∀ k, TopComb.MW.LMLInput k) →
    ∀ r d, TopComb.MWPosInput r d :=
  TopComb.MW.mwPosInput_all_of_lml

-- The junction cap: the counterexample to CapStmtRev1, the cap under no-coplanar-bend.

#check TopComb.MW.unknotBallStmt_all'

/-- info: 'TopComb.MW.unknotBallStmt_all'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.unknotBallStmt_all'

#check TopComb.MW.mwPosInput_two

/-- info: 'TopComb.MW.mwPosInput_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.mwPosInput_two

/-- **Skopenkov's Theorem 4.1 for `r = 2`, `w > 0`, unconditionally.** -/
example : ∀ d, TopComb.MWPosInput 2 d := TopComb.MW.mwPosInput_two

-- PushOffStmt 1.

#check TopComb.MW.LinearFrame.pushOffStmt_one

/-- info: 'TopComb.MW.LinearFrame.pushOffStmt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.pushOffStmt_one

-- PushOffStmt k for every k, no citation.

#check TopComb.MW.LinearFrame.pushOffStmt

/-- info: 'TopComb.MW.LinearFrame.pushOffStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.pushOffStmt

#check TopComb.MW.LinearFrame.pushOffStmt_of_two_le

/-- info: 'TopComb.MW.LinearFrame.pushOffStmt_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.LinearFrame.pushOffStmt_of_two_le

#check TopComb.MW.PushOffK.exists_cone_embedding

/-- info: 'TopComb.MW.PushOffK.exists_cone_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.PushOffK.exists_cone_embedding

#check TopComb.MW.PushOffK.isPLSphere_faceLink_of_interior

/-- info: 'TopComb.MW.PushOffK.isPLSphere_faceLink_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MW.PushOffK.isPLSphere_faceLink_of_interior
