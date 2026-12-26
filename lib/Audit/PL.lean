import TopComb.CoreLemma.Main
import TopComb.PL.Coboundary
import TopComb.PL.Cochain
import TopComb.PL.Intersection
import TopComb.PL.Moves
import TopComb.PL.StrongGP
import TopComb.PLApprox.Approx
import TopComb.PLApprox.Strong2
import TopComb.PLApprox.StrongM
import TopComb.PLApprox.Unconditional
import TopComb.PLGen.C4
import TopComb.PLGen.C5
import TopComb.PLGen.FixedBlockGen
import TopComb.PLTop.Codim
import TopComb.PLTop.DisjProof
import TopComb.PLTop.DisjSurgery
import TopComb.PLTop.Disjunction
import TopComb.PLTop.Extend
import TopComb.PLTop.Finger
import TopComb.PLTop.FingerMove
import TopComb.PLTop.Homotopy
import TopComb.PLTop.Surgery.SAsm
import TopComb.PLTop.Transfer
import TopComb.PLTop.Whitney.Cells
import TopComb.PLTop.Whitney.FBox
import TopComb.PLTop.Whitney.FBoxEnds
import TopComb.PLTop.Whitney.Slab
import TopComb.PLTop.Whitney.RailTube
import TopComb.PLTop.Whitney.RailCore
import TopComb.PLTop.Whitney.RailLift
import TopComb.PLTop.Whitney.RailMid
import TopComb.PLTop.Whitney.FrameGeneric
import TopComb.PLTop.Whitney.TubeAvoid
import TopComb.PLTop.Whitney.PlanarAvoid
import TopComb.PLTop.Whitney.MoveCont
import TopComb.PLTop.Whitney.RailPieces
import TopComb.PLTop.Whitney.CoreRails
import TopComb.PLTop.Whitney.CoreInj
import TopComb.PLTop.Whitney.RigidCore
import TopComb.PLTop.Whitney.SlabArc
import TopComb.PLTop.Whitney.CoreBad
import TopComb.PLTop.Whitney.CoreAvoid
import TopComb.PLTop.Whitney.CoreEnds
import TopComb.PLTop.Whitney.InjPoint
import TopComb.PLTop.Whitney.InjSweep
import TopComb.PLTop.Whitney.InjParamsExist
import TopComb.PLTop.Whitney.InjProof
import TopComb.PLTop.Whitney.SweepMove
import TopComb.PLTop.Whitney.MidIndep
import TopComb.PLTop.Whitney.MidCols
import TopComb.PLTop.Whitney.MidGeneric
import TopComb.PLTop.Whitney.GenericCore
import TopComb.PLTop.Whitney.InjGeneric
import TopComb.PLTop.Whitney.InjStatement
import TopComb.PLTop.Whitney.Proof
import TopComb.PLTop.Whitney.SheetApprox
import TopComb.PLTop.Whitney.GlobalMove
import TopComb.PLTop.Whitney.ImmersionMove
import TopComb.PLTop.Whitney.Sweep
import TopComb.PLTop.Whitney.ThinTube
import TopComb.PLTop.Whitney.LocalMove
import TopComb.RegNbhd.ArcBall
import TopComb.RegNbhd.ConeNbhd
import TopComb.RegNbhd.Input
import TopComb.RelCore.Deduction
import TopComb.RelCore.Main

/-! # Axiom audit of the library: PL topology

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PL.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- the action sign `blockSign` matches the paper's generator formula.
#check TopComb.blockSign_swap

/-- info: 'TopComb.blockSign_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.blockSign_swap

-- `blockSign` is a cocycle, so the twisted action on cells is an action.
#check TopComb.blockSign_mul

/-- info: 'TopComb.blockSign_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.blockSign_mul

-- the orbit cochains `c_μ` are equivariant.
#check TopComb.isEquivariant_orbitCochain

/-- info: 'TopComb.isEquivariant_orbitCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isEquivariant_orbitCochain

-- inductive step of Cor. 5.2.
#check TopComb.exists_cnorm_sub_orbitCochain_lt

/-- info: 'TopComb.exists_cnorm_sub_orbitCochain_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cnorm_sub_orbitCochain_lt

-- the coboundary preserves equivariant cochains.
#check TopComb.IsEquivariant.cobdry

/-- info: 'TopComb.IsEquivariant.cobdry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsEquivariant.cobdry

-- `δ ∘ δ = 0`.
#check TopComb.cobdry_cobdry

/-- info: 'TopComb.cobdry_cobdry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.cobdry_cobdry

-- orientation change of the local intersection sign under permuting factors.
#check TopComb.localSign_tupAct

/-- info: 'TopComb.localSign_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.localSign_tupAct

-- `φ_f` is an equivariant cochain.
#check TopComb.isEquivariant_phi

/-- info: 'TopComb.isEquivariant_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isEquivariant_phi

-- vanishing intersection number gives two coincidences of opposite signs.
#check TopComb.IsGP.exists_opposite

/-- info: 'TopComb.IsGP.exists_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsGP.exists_opposite

-- Cor. 5.2 from Lemma 5.1 (FingerMove).
#check TopComb.corollary_5_2

/-- info: 'TopComb.corollary_5_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.corollary_5_2

-- Last step of Thm. 7.1 (<=): remove coincidences in pairs with Thm. 6.1 (GlobalDisjunction).
#check TopComb.exists_noCoincidence_of_phi_eq_zero

/-- info: 'TopComb.exists_noCoincidence_of_phi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_noCoincidence_of_phi_eq_zero

-- Remark after Thm. 7.1: d_i + d_j >= d + 2r - 4.
#check TopComb.add_le_add_of_sum_eq

/-- info: 'TopComb.add_le_add_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.add_le_add_of_sum_eq

-- Remark after Thm. 7.1: d >= 5 iff d_r >= 3.
#check TopComb.five_le_iff_exists_three_le

/-- info: 'TopComb.five_le_iff_exists_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.five_le_iff_exists_three_le

-- Remark after Thm. 7.1: no common superface.
#check TopComb.not_subset_of_isExactCell

/-- info: 'TopComb.not_subset_of_isExactCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_subset_of_isExactCell

-- Lemma 5.1, Step 3: FingerMove from tom Dieck's difference cochain and the finger construction.
#check TopComb.fingerMove_of_inputs

/-- info: 'TopComb.fingerMove_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerMove_of_inputs

-- Lemma 5.1, Steps 1-2: the finger construction (one transverse crossing of prescribed sign), from PLApproxStatement.
#check TopComb.fingerConstruction

/-- info: 'TopComb.fingerConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerConstruction

-- Lemma 5.1 (FingerMove) from DifferenceCochainStatement and PLApproxStatement.
#check TopComb.fingerMove_of_dc_pl

/-- info: 'TopComb.fingerMove_of_dc_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerMove_of_dc_pl

-- Thm. 6.1, counting form: GlobalDisjunction from the point-set statement.
#check TopComb.globalDisjunction_of_stmt

/-- info: 'TopComb.globalDisjunction_of_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.globalDisjunction_of_stmt

-- Thm. 6.1 (point form) from the PL inputs C1♭ (surgery of intersection), C4′ (extension) and
-- C5 (relative approximation in general position), all proved: `surgeryCone`,
-- `exists_pl_extension_into_ball`, `exists_gpOn_approx_rel`. The Whitney trick C2♭ and regular
-- neighbourhoods C3(b) enter as theorems.
#check TopComb.globalDisjunctionStmt_of_inputs

/-- info: 'TopComb.globalDisjunctionStmt_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.globalDisjunctionStmt_of_inputs

-- Thm. 6.1 (counting form, GlobalDisjunction) from the same PL inputs.
#check TopComb.globalDisjunction_of_inputs

/-- info: 'TopComb.globalDisjunction_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.globalDisjunction_of_inputs

-- Strong general position (the paper's notion; needed for Thm. 6.1): no third sheet through a
-- top coincidence, and injective maps are strongly in general position.
#check TopComb.IsStrongGP.eq_of_mem_interPts
#check TopComb.isStrongGP_of_injOn

/-- info: 'TopComb.IsStrongGP.eq_of_mem_interPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStrongGP.eq_of_mem_interPts

/-- info: 'TopComb.isStrongGP_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isStrongGP_of_injOn

-- Lemma 5.1, Step 3: delta c_mu = +-1 at an extension of mu.
#check TopComb.cobdry_orbitCochain_extCell

/-- info: 'TopComb.cobdry_orbitCochain_extCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.cobdry_orbitCochain_extCell

-- Lemma 5.1, Step 3: an equivariant cochain supported on the orbit of mu is a multiple of c_mu.
#check TopComb.eq_smul_orbitCochain

/-- info: 'TopComb.eq_smul_orbitCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.eq_smul_orbitCochain

-- Lemma 5.1, Step 3: extendable indices of a codimension-one cell have equal dimensions.
#check TopComb.dims_eq_of_isExtendable

/-- info: 'TopComb.dims_eq_of_isExtendable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.dims_eq_of_isExtendable

-- Lemma 5.1, Step 2 (b)-(c): the homotopy misses the diagonal off the orbit of mu.
#check TopComb.homInterPts_eq_empty_of_support

/-- info: 'TopComb.homInterPts_eq_empty_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.homInterPts_eq_empty_of_support

-- Lemma 5.1, Step 2 (b): disjoint cones for a codimension-one cell, without floor(d/2) <= d_1.
#check TopComb.IsCell.disjoint_upCone_of_codim_one

/-- info: 'TopComb.IsCell.disjoint_upCone_of_codim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsCell.disjoint_upCone_of_codim_one

-- Remark after Thm. 6.1: disjoint cones for a top cell, without floor(d/2) <= d_1.
#check TopComb.IsExactCell.disjoint_upCone

/-- info: 'TopComb.IsExactCell.disjoint_upCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsExactCell.disjoint_upCone

-- Thm. 6.1: modifications supported over an open set keep general position and the outside coincidences.
#check TopComb.isGP_of_localized

/-- info: 'TopComb.isGP_of_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isGP_of_localized

-- Thm. 6.1, Step 1, property (b): no coincidence over U(D) in the intermediate steps.
#check TopComb.no_interPts_step

/-- info: 'TopComb.no_interPts_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.no_interPts_step

-- Thm. 6.1, Step 2, property (b'): no coincidence over U(D) after the last step (d >= 5).
#check TopComb.no_interPts_final

/-- info: 'TopComb.no_interPts_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.no_interPts_final

-- Thm. 6.1, Step 1: SI(f) ∩ σ has codimension at least 2 in σ (strong general position).
#check TopComb.IsStrongGP.dimLE_selfInt

/-- info: 'TopComb.IsStrongGP.dimLE_selfInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStrongGP.dimLE_selfInt

-- generic two-segment paths avoiding a codimension-2 set except at the endpoints.
#check TopComb.exists_two_segment_avoiding

/-- info: 'TopComb.exists_two_segment_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_two_segment_avoiding

-- Thm. 6.1, Step 1: the paths θ₊ in relint σ avoiding SI(f) except at the endpoints.
#check TopComb.IsStrongGP.exists_path_selfInt

/-- info: 'TopComb.IsStrongGP.exists_path_selfInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.IsStrongGP.exists_path_selfInt

-- PLApproxStatement without IsStrongGP: approximation by PL maps in general position (IsGP).
#check TopComb.plApprox_isGP

/-- info: 'TopComb.plApprox_isGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plApprox_isGP

-- PLApproxStatement with IsStrongGP weakened to its m = 2 clause (pairwise strong general
-- position).
#check TopComb.plApprox_isGP_strongGP2

/-- info: 'TopComb.plApprox_isGP_strongGP2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plApprox_isGP_strongGP2

-- Core Lemma: transversality of open simplices on generic points, i.e. `TransverseStatement d`
-- with `TransverseAt` unfolded. Proved (Dilworth truncation, witness matrix, semicontinuity).
#check TopComb.CoreLemma.coreLemma_dense

/-- info: 'TopComb.CoreLemma.coreLemma_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.CoreLemma.coreLemma_dense

-- Theorem 6.1 in codimension ≥ 3 is a case of `GlobalDisjunctionStmt`, and gives
-- Theorem 1.4 (b) for `dᵢ ≤ d - 3`.
#check TopComb.GlobalDisjunctionStmt.codim3

/-- info: 'TopComb.GlobalDisjunctionStmt.codim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.GlobalDisjunctionStmt.codim3

-- Lemma 5.1 from `PLApproxStatement` alone; `Codim2Inputs` without `DifferenceCochainStatement`.
#check TopComb.fingerMove_of_pl

/-- info: 'TopComb.fingerMove_of_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerMove_of_pl

-- `PLApproxStatement` from the Core Lemma `TransverseStatement` (proved below:
-- `dense_transverseAt`); Lemma 5.1, Theorems 7.1 and 1.6 (b) from it (and the PL inputs of Thm.
-- 6.1).
#check TopComb.plApprox_of_transverse
#check TopComb.PLApprox.isStrongGP_interp
#check TopComb.fingerMove_of_transverse

/-- info: 'TopComb.plApprox_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.plApprox_of_transverse

/-- info: 'TopComb.PLApprox.isStrongGP_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLApprox.isStrongGP_interp

/-- info: 'TopComb.fingerMove_of_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerMove_of_transverse

-- The Core Lemma; `PLApproxStatement` is a theorem; Lemma 5.1 unconditional; `Codim2Inputs`,
-- Theorems 7.1 and 1.6 (b) from the PL inputs of Thm. 6.1 only.
#check TopComb.dense_transverseAt
#check TopComb.exists_isGP_isStrongGP_approx
#check TopComb.fingerMove_unconditional

/-- info: 'TopComb.dense_transverseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.dense_transverseAt

/-- info: 'TopComb.exists_isGP_isStrongGP_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_isGP_isStrongGP_approx

/-- info: 'TopComb.fingerMove_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.fingerMove_unconditional

-- C3(b) (regular neighbourhoods) for the cone disks of Thm. 6.1, proved.
#check TopComb.exists_regNbhd_of_isConeDisk

/-- info: 'TopComb.exists_regNbhd_of_isConeDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_regNbhd_of_isConeDisk

/-- info: 'TopComb.RegNbhd.sublevelBalls_of_isPLBallIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.RegNbhd.sublevelBalls_of_isPLBallIn

/-- info: 'TopComb.RegNbhd.exists_coneDisk_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.RegNbhd.exists_coneDisk_fn

-- The relative Core Lemma, PL-free. Theorem 1 (relative bound R-BGM≤, via
-- Dilworth truncation, Rado's theorem for subspaces and a generic witness) and Theorem 2 (RCL:
-- transversality of carriers with fixed heads and generic tails, from (Disj) and (GP-fix)).
#check TopComb.RelCore.relBound
#check TopComb.RelCore.relCore

/-- info: 'TopComb.RelCore.relBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.RelCore.relBound

/-- info: 'TopComb.RelCore.relCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.RelCore.relCore

-- C5 (`GPApproxRelStatement`) proved from the relative Core Lemma (`PLGen/`):
-- triangulation of the cells along `A` and the pieces of `h`, two centroid subdivisions, generic
-- vertex values outside `A`.
#check TopComb.exists_gpOn_approx_rel

/-- info: 'TopComb.exists_gpOn_approx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_gpOn_approx_rel

-- C4′ (`GPExtendStatement`) proved from the relative Core Lemma (`PLGen/C4.lean`):
-- interpolation in the cube coordinates of the ball chart, the RCL at minimal points of the
-- deduplicated carrier family (fixed carriers may repeat and degenerate; (GP-fix) from
-- `fixed_block_bound_gen`).
#check TopComb.exists_pl_extension_into_ball

/-- info: 'TopComb.RelCore.relCore_at_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.RelCore.relCore_at_gen

/-- info: 'TopComb.PLGen.fixed_block_bound_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLGen.fixed_block_bound_gen

/-- info: 'TopComb.exists_pl_extension_into_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pl_extension_into_ball

-- The same two results in namespace `TopComb.PLGen`, where they are proved.
/-- info: 'TopComb.PLGen.exists_pl_extension_into_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLGen.exists_pl_extension_into_ball

/-- info: 'TopComb.PLGen.exists_gpOn_approx_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.PLGen.exists_gpOn_approx_rel

-- C2♭ (the Whitney trick in the form the last step of Thm. 6.1 uses), proved.
#check TopComb.whitneyCone

/-- info: 'TopComb.whitneyCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.whitneyCone

-- The injective Whitney move (statement) and the general facts on sweeps it uses.
#check TopComb.WhitneyConeInj

/-- info: 'TopComb.injOn_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.injOn_sweep

/--
info: 'TopComb.exists_isOpen_injOn_of_locally' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_isOpen_injOn_of_locally

/-- info: 'TopComb.injOn_add_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.injOn_add_of_le

/--
info: 'TopComb.exists_injOn_thin_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_injOn_thin_tube

-- Building blocks of the injective Whitney move (track S3, milestones C1-C2): generic parameters
-- by a dimension count, the box of `F` with wall-parallel linear slices.
/--
info: 'TopComb.exists_mem_forall_notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_mem_forall_notMem_image

/--
info: 'TopComb.WallBox.exists_wall_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.WallBox.exists_wall_box

/--
info: 'TopComb.WallBox.exists_straight_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.WallBox.exists_straight_path

/-- info: 'TopComb.WallBox.exists_fbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.WallBox.exists_fbox

-- Track S3, milestone C3: the end frames, the box of `F` with its affine ends, and the slab along
-- `G` with a frame linear in the normal directions.
/--
info: 'TopComb.exists_end_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_end_frame

/--
info: 'TopComb.InjMove.exists_fbox_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_fbox_ends

/--
info: 'TopComb.InjMove.exists_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_slab

-- Track S3, milestone C4a: thin tubes over rail surfaces (exact secants, uniform margins).
/--
info: 'TopComb.InjMove.injOn_railTube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.injOn_railTube

-- Track S3, milestone C4b: the rails at the planar ends and on the slab band.
/--
info: 'TopComb.InjMove.planar_frameMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.planar_frameMap_eq_zero

/--
info: 'TopComb.InjMove.injOn_planarCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.injOn_planarCore

/--
info: 'TopComb.InjMove.slab_frameMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.slab_frameMap_eq_zero

/--
info: 'TopComb.InjMove.exists_secant_of_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_secant_of_mix

/--
info: 'TopComb.InjMove.margin_of_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.margin_of_mix

-- Track S3, milestone C4c (first part): transversality of the core arc (in `exists_fbox`,
-- `exists_fbox_ends`), generic injectivity of the core family, the `c`-rail leaving the plane.
/--
info: 'TopComb.InjMove.exists_bad_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_injOn

/--
info: 'TopComb.InjMove.injOn_liftCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.injOn_liftCore

/--
info: 'TopComb.InjMove.lift_frameMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.lift_frameMap_eq_zero

/--
info: 'TopComb.InjMove.slab_rail_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.slab_rail_piece

-- Track S3, milestone C4c (rest): the generic segment rail in the middle (the edges `σ = 0` and
-- `σ = 2`, junctions with the lifted planar rail), common breakpoints of the rails.
/--
info: 'TopComb.InjMove.frameMap_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.frameMap_eq_zero_of_notMem

/--
info: 'TopComb.InjMove.frameMap_mix_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.frameMap_mix_eq_zero

/--
info: 'TopComb.InjMove.mix_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.mix_transverse

/--
info: 'TopComb.InjMove.dimH_image_lin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.dimH_image_lin_le

/--
info: 'TopComb.InjMove.exists_bad_rail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_rail

/--
info: 'TopComb.InjMove.junction_frameMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.junction_frameMap_eq_zero

/--
info: 'TopComb.InjMove.exists_bad_junction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_junction

/--
info: 'TopComb.InjMove.exists_common_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_common_pieces

/--
info: 'TopComb.InjMove.slope_eq_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.slope_eq_of_local

-- Track S3, milestone C5: generic frames over the core (column by column), independence of the
-- two directions of the core for generic segment parameters.
/--
info: 'TopComb.InjMove.frameMap_eq_zero_of_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.frameMap_eq_zero_of_cols

/--
info: 'TopComb.InjMove.dimH_image_inv_lin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.dimH_image_inv_lin_le

/--
info: 'TopComb.InjMove.dimH_bad_col_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.dimH_bad_col_le

/--
info: 'TopComb.InjMove.exists_generic_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_generic_cols

/--
info: 'TopComb.InjMove.exists_bad_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_indep

-- Track S3, milestone C6 (general part): avoidance by the thin tube over the core, generic
-- segment points off a Lipschitz family.
/--
info: 'TopComb.InjMove.exists_tube_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_tube_avoid

/--
info: 'TopComb.InjMove.exists_tube_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_tube_neg

/--
info: 'TopComb.InjMove.tube_eq_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.tube_eq_of_injOn

/--
info: 'TopComb.InjMove.dimH_bad_point_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.dimH_bad_point_le

-- Track S3, milestone C6 (concrete part): the core near the planar ends meets the sheets only
-- on the edge of `F` and on the `g`-line of the plane.
/--
info: 'TopComb.InjMove.planeTube_eq_fsheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.planeTube_eq_fsheet

/--
info: 'TopComb.InjMove.planeTube_eq_gsheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.planeTube_eq_gsheet

/--
info: 'TopComb.InjMove.planeLift_eq_gsheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.planeLift_eq_gsheet

/--
info: 'TopComb.InjMove.liftCore_eq_fsheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.liftCore_eq_fsheet

/--
info: 'TopComb.InjMove.liftCore_eq_gsheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.liftCore_eq_gsheet

-- Track S3, milestone D: continuity of the moved sheet (invariance of domain).
/--
info: 'TopComb.InjMove.continuousOn_invFunOn_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.continuousOn_invFunOn_image

/--
info: 'TopComb.InjMove.continuousOn_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.continuousOn_moved

-- Track S3, milestone D: the concrete rails of the core with common breakpoints.
/--
info: 'TopComb.InjMove.exists_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_partition

/--
info: 'TopComb.InjMove.affOff_of_pl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.affOff_of_pl

/--
info: 'TopComb.InjMove.exists_core_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_core_pieces

-- Track S3, milestone D: generic independence of the two directions of the core in the middle.
/--
info: 'TopComb.InjMove.exists_bad_mid_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_mid_indep

-- Track S3, milestone D: generic columns on the strata of the core, generic points in a ball,
-- the junction at the far end of the segment rail.
/--
info: 'TopComb.InjMove.exists_strata_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_strata_cols
/--
info: 'TopComb.InjMove.exists_mem_ball_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_mem_ball_notMem
/--
info: 'TopComb.InjMove.exists_bad_junction_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_junction_shift

-- Track S3, milestone D: the pointwise condition in the middle of the core, for generic segment
-- parameters and frame columns.
/--
info: 'TopComb.InjMove.exists_generic_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_generic_mid

-- Track S3, milestone D: injectivity of the core for a generic segment rail.
/--
info: 'TopComb.InjMove.exists_bad_core_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_core_inj

-- Track S3, milestone D: the rigid part of the core (global coordinates, slab and arc).
/--
info: 'TopComb.InjMove.injOn_globCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.injOn_globCore

/--
info: 'TopComb.InjMove.exists_bad_core_inj_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_core_inj_slab

-- Track S3, milestone D: the thin slab, the arc of `F`, bad parameters for the avoidance.
/--
info: 'TopComb.InjMove.exists_thin_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_thin_slab

/--
info: 'TopComb.InjMove.exists_sheet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_sheet

/--
info: 'TopComb.InjMove.slab_eq_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.slab_eq_arc

/--
info: 'TopComb.InjMove.exists_bad_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_lift

/--
info: 'TopComb.InjMove.exists_bad_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_band

-- Track S3, milestone D: the sweep (the moved sheet is continuous and injective).
/--
info: 'TopComb.InjMove.exists_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_sweep

-- Track S3, milestone D: avoidance by the concrete core (generic segment rail, rigid part,
-- thin tube off the points of `G`, the core near the cone).
/--
info: 'TopComb.InjMove.exists_bad_core_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_bad_core_avoid

/--
info: 'TopComb.InjMove.railW_near_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.railW_near_cone

/--
info: 'TopComb.InjMove.slab_mem_fset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.slab_mem_fset

/--
info: 'TopComb.InjMove.exists_tube_avoid_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_tube_avoid_slab

/--
info: 'TopComb.InjMove.rigid_eq_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.rigid_eq_slab

-- Track S3, milestone D: the pointwise condition of the thin tube over the whole core.
/--
info: 'TopComb.InjMove.end_frameMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.end_frameMap_eq_zero

/--
info: 'TopComb.InjMove.exists_lip_rails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.exists_lip_rails

/--
info: 'TopComb.InjMove.InjParams.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjParams.pointwise

-- Track S3, milestone D: the generic core with its injective thin tube, and the injective move
-- from the data of the injective Whitney move.
/--
info: 'TopComb.InjMove.InjParams.exists_tube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjParams.exists_tube

/--
info: 'TopComb.InjMove.InjParams.near_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjParams.near_cone

/--
info: 'TopComb.InjMove.InjParams.exists_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjParams.exists_move

/--
info: 'TopComb.InjMove.InjSetup.exists_params' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjSetup.exists_params

/--
info: 'TopComb.InjMove.InjSetup.exists_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.InjMove.InjSetup.exists_move

-- The Whitney move for two embedded cells (item 2 of 2107.09816 Thm 1.7(b), track S3), from the
-- injective Whitney move; PL sublevel neighbourhoods.
#check TopComb.WhitneyMoveCells

/--
info: 'TopComb.whitneyMoveCells_of_whitneyConeInj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.whitneyMoveCells_of_whitneyConeInj

/--
info: 'TopComb.exists_pl_sublevel_nbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.exists_pl_sublevel_nbhd

-- The injective Whitney move and the Whitney move for two embedded cells, proved.
/-- info: 'TopComb.whitneyConeInj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.whitneyConeInj

/-- info: 'TopComb.whitneyMoveCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.whitneyMoveCells

-- The surgery of a middle step of Thm. 6.1 from C1♭, and the use-site adapter (C5).
#check TopComb.DisjData.StepPre.exists_surg
#check TopComb.DisjData.StepPre.exists_adapt

/-- info: 'TopComb.DisjData.StepPre.exists_surg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.DisjData.StepPre.exists_surg

/-- info: 'TopComb.DisjData.StepPre.exists_adapt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.DisjData.StepPre.exists_adapt

-- C1♭ (surgery of intersection in the form the middle steps of Thm. 6.1 use), proved.
#check TopComb.surgeryCone

/-- info: 'TopComb.surgeryCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.surgeryCone

-- The cells of a good chain from `0` to `1` as sequences (`PLTop/Whitney/CellList.lean`).
#check TopComb.exists_cells_of_chainOK

/-- info: 'TopComb.exists_cells_of_chainOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cells_of_chainOK

-- Smooth to PL for the Whitney move of an immersion (2107.09816, Thm. 1.7(b), S3 item F).
#check TopComb.norm_kuhnErr_sub_le
#check TopComb.exists_pos_mul_le_norm_sub
#check TopComb.exists_pl_sheet

/-- info: 'TopComb.norm_kuhnErr_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.norm_kuhnErr_sub_le

/-- info: 'TopComb.exists_pos_mul_le_norm_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pos_mul_le_norm_sub

/-- info: 'TopComb.exists_pl_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_pl_sheet

-- The Whitney moves of an immersion with Whitney pairs in chart form, from the PL move for
-- cells `WhitneyMoveCellsIn` (a hypothesis).
#check TopComb.exists_sep_perturbed
#check TopComb.exists_move_of_whitneyChartPair
#check TopComb.exists_injective_of_whitneyChartPairs

/-- info: 'TopComb.exists_sep_perturbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_sep_perturbed

/-- info: 'TopComb.exists_move_of_whitneyChartPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_move_of_whitneyChartPair

/-- info: 'TopComb.exists_injective_of_whitneyChartPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_injective_of_whitneyChartPairs

-- The Whitney moves of a smooth immersion with a Whitney pairing, from the interfaces
-- `WhitneyMoveCellsIn` and `WhitneyInterface.WhitneyChartFormStmt` (hypotheses).
#check TopComb.WhitneyInterface.exists_continuous_injective_of_isWhitneyPaired

/--
info: 'TopComb.WhitneyInterface.exists_continuous_injective_of_isWhitneyPaired' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WhitneyInterface.exists_continuous_injective_of_isWhitneyPaired

-- The PL move for cells inside a neighbourhood of the cone, proved.
#check TopComb.whitneyMoveCellsIn

/--
info: 'TopComb.whitneyMoveCellsIn_of_whitneyConeInj' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.whitneyMoveCellsIn_of_whitneyConeInj

/-- info: 'TopComb.whitneyMoveCellsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.whitneyMoveCellsIn
