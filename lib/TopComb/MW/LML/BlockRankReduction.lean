module

public import TopComb.MW.LML.BlockStabilizeCoordinates
public import TopComb.MW.LML.BlockStabilityZero

@[expose] public section

/-! # The required relative stability from one transverse rank reduction

The change between the prescribed ray coordinates and the usual disk axes extends
over the core disk. We choose the transition in these axes before reducing rank
so that the resulting correction has exactly the original rim parametrization.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

theorem stabilizedChart_fix_zero {s : ℕ} (c : RayCoordinates (s+1)) (ca : ℕ) :
    (stabilizedChart c ca).toHomeomorph ⟨0,mem_closedBall_self zero_le_one⟩ =
      ⟨0,mem_closedBall_self zero_le_one⟩ := by
  apply Subtype.ext
  apply (rawAxes s ca).injective
  rw [stabilizedChart_axes]
  have h0 : rawRay c ca 0 = 0 := norm_eq_zero.1 ((rawRay_norm c ca 0).trans norm_zero)
  change (1/2:ℝ) • rawRay c ca ((2:ℝ) • 0) = rawAxes s ca 0
  rw [smul_zero,h0,smul_zero,map_zero]

/-- The positive-dimensional, one-coordinate geometric descent implies the full
rank correction for the surgery model in its prescribed ray chart. -/
theorem blockRimStability_of_oneStep
    (step : ∀ (k n : ℕ), 0 < k → k+2 ≤ n → ∀ δ : BlockRim k (n+1),
      ∃ a : BlockRim k n, RimExtends ((stabilizeLast a.val).trans δ.val)) :
    BlockRimStabilityStmt := by
  intro k q ca rank c δ
  by_cases hk : k = 0
  · subst k
    exact blockRimStability_zero q ca rank c δ
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let G := stabilizedChart c ca
  let g := rimFiberMap k G
  let gi := rimFiberMap k G.symm
  have h0 : G.symm.toHomeomorph ⟨0,mem_closedBall_self zero_le_one⟩ =
      ⟨0,mem_closedBall_self zero_le_one⟩ :=
    G.toHomeomorph.symm_apply_eq.2 (stabilizedChart_fix_zero c ca).symm
  let b : BlockRim k (s+1+ca) := ⟨gi.trans δ.val,isBlockRim_precomposeFiber G.symm h0 δ⟩
  obtain ⟨a,ext⟩ := exists_iterated_block_correction (s:=s) (by omega)
    (fun n => step k n (Nat.pos_of_ne_zero hk)) ca b
  refine ⟨a,((rimExtends_fiberMap G).trans ext).congr fun x => ?_⟩
  apply congrArg δ.val.toHomeomorph
  change gi.toHomeomorph ((stabilizeMany (stabilizeLast a.val) ca).toHomeomorph (g.toHomeomorph x)) =
    ((c.change a.radiusChange).onDiskRim ca).toHomeomorph x
  rw [← stabilizedChart_intertwines c a ca x]
  exact rimFiberMap_symm G _

end TopComb.MW.LinearFrame.LML
