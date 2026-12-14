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
import TopComb.PLTop.Whitney.Proof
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
