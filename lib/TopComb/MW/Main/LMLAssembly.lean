module

public import TopComb.MW.LML.Assembly
public import TopComb.MW.LML.AssemblyFraming
public import TopComb.MW.LML.AssemblyPair
public import TopComb.MW.LML.Statement

@[expose] public section

/-!
# The local model from the parametrized tube and relative ball-pair construction

The first chart fixes the image of the lower box. The upper construction uses that
image and corrects the parametrization of the tube to extend over the moving ball.
Only then is the lower chart chosen again and glued to the upper parametrization.
All geometric existence inputs to this reduction are ordinary hypotheses.
-/

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- A first chart can realize any admissible reparametrization of the same ribbon
onto the same box image, including the prescribed image of the ribbon boundary. -/
def FixedChart.CanRechart (Q : FixedChart T) : Prop :=
  ∀ T' : ParametrizedTube D A,
    T'.tube '' tubeDomain k D.q' = T.tube '' tubeDomain k D.q' →
    T'.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2) = T.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2) →
    ∃ Q' : FixedChart T', Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β

/-- A change in rank `q′−1` transverse to the given annulus can be installed in the
fixed-sheet chart, with its whole box image unchanged. The same coordinates `c` may be
used in trivializing the moving disk. -/
theorem FixedChart.CanRechart.transverse {Q : FixedChart T} (hQ : Q.CanRechart)
    (c : RayCoordinates D.q') (b : RibbonChange k (D.q'-1))
    (hb : ∀ x ∈ CubeBd (k+1), b.map (x, 0) = (x, 0)) :
    ∃ Q' : FixedChart (T.reparametrize (c.change b) (c.change_fixesRay b hb)),
      Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β :=
  hQ _ (T.reparametrize_image _ _) (T.reparametrize_boundary _ _)

/-- The upper construction fixes its target region before the last change of chart.
Its relative extension uses the face map of the corrected chart. -/
structure UpperConstruction (Q : FixedChart T) where
  cut : VerticalCut D
  region : UpperRegion cut
  adjusted : ParametrizedTube D A
  tube_image : adjusted.tube '' tubeDomain k D.q' = T.tube '' tubeDomain k D.q'
  tube_boundary : adjusted.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2) =
    T.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2)
  extend : ∀ Q' : FixedChart adjusted,
    Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β → Nonempty (region.Extension Q')

/-- The pointwise conclusion of the public statement, for a specific relative
upper chart and the same annulus used to parametrize the tube. -/
theorem UpperChart.hasRelativeLocalModel {Q : FixedChart T} {C : VerticalCut D} (H : UpperChart Q C)
    (hi : InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1)) (hend : ∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x)
    (hm : MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) : HasRelativeLocalModel D A :=
  ⟨H.glue, Q.map, C.ψ, PLEquiv.refl _, H.conclusion hend,
    T.ε, T.ε_pos, T.ε_le, Q.ray, H.disjoint_initial hi hm⟩

/-- The input to one instance of `LMLInput k`, bundled for the three constructions
which must all work with this same specified annulus. -/
structure RelativeProblem (k : ℕ) where
  d : ℕ
  ni : ℕ
  nr : ℕ
  data : SurgeryData d ni nr k
  dimension : 2 * k + 3 ≤ ni + nr - d
  rank : d - nr ≤ data.q'
  annulus : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ
  pl : IsPiecewiseAffineOn annulus (CubeBd (k + 1) ×ˢ Icc 0 1)
  inj : InjOn annulus (CubeBd (k + 1) ×ˢ Icc 0 1)
  end_eq : ∀ x ∈ CubeBd (k + 1), annulus (x, 1) = data.u x
  mapsTo : MapsTo annulus (CubeBd (k + 1) ×ˢ Icc 0 1) (data.M ∩ ball 0 1)
  off : ∀ p ∈ CubeBd (k + 1) ×ˢ Ioc (0 : ℝ) 1, (annulus p, (0 : Fin (d - nr) → ℝ)) ∉ data.Ξ

/-- Reduce LML to existence of the annular tube, fixed-sheet neighborhood, and upper
construction. The final extension is invoked only after changing the framing and
reselecting a lower map with unchanged image. -/
theorem lmlInput_of_relative_charts (k : ℕ)
    (tube : ∀ B : RelativeProblem k, Nonempty (ParametrizedTube B.data B.annulus))
    (fixedChart : ∀ (B : RelativeProblem k) (T : ParametrizedTube B.data B.annulus),
      ∃ Q : FixedChart T, Q.CanRechart)
    (upper : ∀ (B : RelativeProblem k) (T : ParametrizedTube B.data B.annulus) (Q : FixedChart T),
      Nonempty (UpperConstruction Q)) : LMLInput k := by
  intro d ni nr D hdim hrank A hpl hi hend hm hoff
  let B : RelativeProblem k := ⟨d, ni, nr, D, hdim, hrank, A, hpl, hi, hend, hm, hoff⟩
  obtain ⟨T⟩ := tube B
  obtain ⟨Q, rechart⟩ := fixedChart B T
  obtain ⟨G⟩ := upper B T Q
  obtain ⟨Q', hbox⟩ := rechart G.adjusted G.tube_image G.tube_boundary
  obtain ⟨ext⟩ := G.extend Q' hbox
  obtain ⟨H⟩ := ext.nonempty_upperChart
  exact H.hasRelativeLocalModel hi hend hm

end TopComb.MW.LinearFrame.LML
