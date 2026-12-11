module

public import TopComb.MW.Main.LMLBlockNeighborhood
public import TopComb.MW.Main.LMLHudsonCuts
public import TopComb.MW.Main.LMLZero
public import TopComb.MW.LML.BlockStability
public import TopComb.MW.LML.FixedRechartBlock

@[expose] public section

/-! # The full relative local model from an initial fixed-sheet chart -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TopComb.MW.LML

/-- The first fixed-sheet chart suffices. The upper disk, correction of the
marked framing, and extension over this same lower box are constructed here. -/
theorem RelativeProblem.hasRelativeLocalModel_of_initialChart {k : ℕ} (B : RelativeProblem k)
    {T : ParametrizedTube B.data B.annulus} (Q : FixedChart T) :
    HasRelativeLocalModel B.data B.annulus := by
  have hudson := fixedBoundaryProductAt_surgery B.data fixedBoundaryProduct
  by_cases hz : k = 0
  · subst k
    exact B.hasRelativeLocalModel_zero_of_fixedChart Q hudson
  have hk : 0 < k := Nat.pos_of_ne_zero hz
  have hq : k+2 ≤ B.data.q' - 1 := by
    have := B.dimension
    dsimp [SurgeryData.q']
    omega
  have hβ : k+2 ≤ B.data.β := by
    have := B.data.whitney_i
    have := B.data.k_le
    dsimp [SurgeryData.β]
    omega
  obtain ⟨ρ,hρ,h1,⟨N⟩⟩ := exists_shrunk_unframed Q B.end_eq B.dimension (by omega)
  let Q' := Q.shrink ρ hρ h1 (by omega)
  let c := RayCoordinates.of_pos B.data.q' (by omega)
  have sub : seamTrace Q' N.cut ⊆ N.region.carrier ∩ B.data.fi '' Cube B.ni :=
    fun _ h => ⟨plBoundary_subset _ _ (N.face h.1),h.2⟩
  let δ : BlockRim k (B.data.q' + B.data.ca) :=
    ⟨rimTransition N.disk (seamRibbonEquiv Q' N.cut) sub N.trace,N.blocks⟩
  obtain ⟨a,ha⟩ := blockRimStability k B.data.q' B.data.ca hq c δ
  obtain ⟨U,hU⟩ := exists_upperConstruction_with_change Q' N.cut N.region hudson N.proper N.face
    N.disk N.trace c a.radiusChange a.radiusChange_zero ha
  have rechart : ∃ Q'' : FixedChart U.adjusted,
      Q''.map '' qBox k B.data.q' B.data.β = Q'.map '' qBox k B.data.q' B.data.β := by
    rw [hU]
    exact Q'.rechart_transverseBlock hk hβ (by omega) c a
  obtain ⟨Q'',same⟩ := rechart
  obtain ⟨ext⟩ := U.extend Q'' same
  obtain ⟨H⟩ := ext.nonempty_upperChart
  exact H.hasRelativeLocalModel B.inj B.end_eq B.mapsTo

end TopComb.MW.LinearFrame.LML
