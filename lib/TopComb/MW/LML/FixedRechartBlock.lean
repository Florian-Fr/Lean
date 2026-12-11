module

public import TopComb.MW.LML.FixedRechartInner
public import TopComb.MW.LML.FixedRechartScaled

@[expose] public section

/-! # Exact lower reparametrization for the actual compact block correction -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- A normalized block change of the marked tube extends over the original
fixed-sheet box. The reparametrized fixed chart has exactly its previous image. -/
theorem FixedChart.exists_rechart_of_normalizedBlock (Q : FixedChart T) (hk : 0 < k) (hr : k+2 ≤ D.β)
    (b : RibbonChange k D.q') (ray : b.FixesRay)
    (block : IsBlockRim (b.onDiskRim 0)) :
    ∃ Q' : FixedChart (T.reparametrize b ray), Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β := by
  obtain ⟨H,wall,fixed⟩ := exists_block_fixedInner hk hr ⟨b.onDiskRim 0,block⟩
  obtain ⟨G,action⟩ := exists_fixedBox_of_inner (b.onDiskRim 0) H wall (fun u => Subtype.ext (fixed u))
  exact Q.exists_rechart_of_boxAction b ray G action

/-- This includes every actual correction supplied by compact rim stability for
every choice of ray coordinates. -/
theorem FixedChart.rechart_transverseBlock (Q : FixedChart T) (hk : 0 < k) (hr : k+2 ≤ D.β)
    (hq : 0 < D.q') (c : RayCoordinates D.q')
    (a : BlockRim k (D.q'-1)) :
    ∃ Q' : FixedChart (T.reparametrize (c.change a.radiusChange) (c.change_fixesRay _ a.radiusChange_zero)),
      Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β :=
  Q.exists_rechart_of_normalizedBlock hk hr (c.change a.radiusChange) _ (isBlockRim_normalizedAction hq c a 0)

end TopComb.MW.LinearFrame.LML
