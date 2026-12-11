module

public import TopComb.MW.Main.LMLShrunkFraming
public import TopComb.MW.LML.BlockStabilityZero
public import TopComb.MW.LML.FixedRechartZero

@[expose] public section

/-!
# Constructing the relative local model at a zero-sphere

The shrunken moving disk has the prescribed pair of boundary blocks. Classifying
their transition up to a reflection corrects its parametrization, and the two
fixed-sheet meridians can be reparametrized onto the same box. The complementary
product is the single cylinder in the boundary dimension of this surgery.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

/-- A fixed-sheet chart and relative unknotting of the single complementary cylinder
give the exact public relative local model for a zero-sphere. -/
theorem RelativeProblem.hasRelativeLocalModel_zero_of_fixedChart (B : RelativeProblem 0)
    {T : ParametrizedTube B.data B.annulus} (Q : FixedChart T)
    (hudson : FixedBoundaryProductAt 0 (B.data.q' + B.data.ca) (B.d - 1)) :
    HasRelativeLocalModel B.data B.annulus := by
  have hq : 2 ≤ B.data.q' - 1 := by
    have := B.dimension
    dsimp [SurgeryData.q']
    omega
  obtain ⟨ρ,hρ,h1,⟨N⟩⟩ := exists_shrunk_unframed_zero Q B.end_eq B.dimension (by omega)
  let Q' := Q.shrink ρ hρ h1 (by omega)
  let c := RayCoordinates.of_pos B.data.q' (by omega)
  have sub : seamTrace Q' N.cut ⊆ N.region.carrier ∩ B.data.fi '' Cube B.ni :=
    fun _ h => ⟨plBoundary_subset _ _ (N.face h.1),h.2⟩
  let δ : BlockRim 0 (B.data.q' + B.data.ca) :=
    ⟨rimTransition N.disk (seamRibbonEquiv Q' N.cut) sub N.trace,N.blocks⟩
  obtain ⟨a,ha⟩ := blockRimStability_zero _ _ hq c δ
  obtain ⟨U⟩ := upperConstruction_of_relativeFraming_at Q' N.cut N.region hudson N.proper N.face
    N.disk N.trace c a.radiusChange a.radiusChange_zero ha
  obtain ⟨Q'',hbox⟩ := Q'.canRechart_zero U.adjusted U.tube_image U.tube_boundary
  obtain ⟨ext⟩ := U.extend Q'' hbox
  obtain ⟨H⟩ := ext.nonempty_upperChart
  exact H.hasRelativeLocalModel B.inj B.end_eq B.mapsTo

/-- Surgery on any given zero-sphere with any prescribed annulus, from the existence of
one fixed-sheet chart and complementary-cylinder unknotting in that surgery's dimensions. -/
theorem lmlInput_zero_of_fixedCharts
    (fixedChart : ∀ B : RelativeProblem 0, ∃ T : ParametrizedTube B.data B.annulus, Nonempty (FixedChart T))
    (hudson : ∀ B : RelativeProblem 0, FixedBoundaryProductAt 0 (B.data.q' + B.data.ca) (B.d - 1)) :
    LMLInput 0 := by
  intro d ni nr D hdim hrank A hpl hi hend hm hoff
  let B : RelativeProblem 0 := ⟨d,ni,nr,D,hdim,hrank,A,hpl,hi,hend,hm,hoff⟩
  obtain ⟨T,⟨Q⟩⟩ := fixedChart B
  exact B.hasRelativeLocalModel_zero_of_fixedChart Q (hudson B)

end TopComb.MW.LinearFrame.LML
