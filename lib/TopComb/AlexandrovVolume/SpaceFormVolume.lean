module

public import TopComb.AlexandrovVolume.ConeVolume
import TopComb.ModelSpaces.Homogeneity

/-!
# The volume of balls in spheres and hyperbolic spaces

`TopComb.AlexandrovVolume.modelVolume κ n r` is defined as the volume of the ball about the apex of
a cone. The spaces of constant curvature are homogeneous, so it is the volume of every ball of
radius `r` in every space isometric to this cone (`measure_ball_eq_modelVolume_of_isometryEquiv`):
in Euclidean spaces, in spheres of radius `c = 1 / √κ` with the length metric
(`measure_ball_sphere`), and in hyperbolic spaces (`measure_ball_hyperbolicSpace`).
-/

public section

open Real Set TauCeti MeasureTheory Measure Metric TopComb.MetricCones TopComb.Discontinuity
  TopComb.LengthSpaces TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.AlexandrovVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ r : ℝ} {n : ℕ}

/-- In a space `Z` isometric to the space of constant curvature `κ` and dimension `n`, every ball of
radius `r` has the volume `modelVolume κ n r`. -/
theorem measure_ball_eq_modelVolume_of_isometryEquiv {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (hE : Module.finrank ℝ E = n) (hn : n ≠ 0) (e : KCone κ (AngSphere E) ≃ᵢ Z)
    (z : Z) (hr : 0 ≤ r) : μHE[n] (ball z r) = modelVolume κ n r := by
  borelize E
  obtain ⟨F, hF⟩ := (ModelSpaces.isFullyHomogeneous_kCone (E := E) κ).exists_eq
    KCone.apex (e.symm z)
  have h := measure_ball_eq_modelVolume hE hn (F.trans e) hr
  rwa [IsometryEquiv.trans_apply, hF, e.apply_symm_apply] at h

/-- **Balls in spheres.** The sphere of radius `c` in the space `ℝ × E`, with its length metric, is
the unit sphere with the angular metric multiplied by `c`. It has curvature `1 / c²` and dimension
`dim E`. -/
theorem measure_ball_sphere {c : ℝ} [NeZero c] (hc : 0 < c)
    [MeasurableSpace (ScaledSpace c (AngSphere (WithLp 2 (ℝ × E))))]
    [BorelSpace (ScaledSpace c (AngSphere (WithLp 2 (ℝ × E))))]
    (hE : Module.finrank ℝ E = n) (hn : n ≠ 0)
    (z : ScaledSpace c (AngSphere (WithLp 2 (ℝ × E)))) (hr : 0 ≤ r) :
    μHE[n] (ball z r) = modelVolume (1 / c ^ 2) n r :=
  measure_ball_eq_modelVolume_of_isometryEquiv hE hn
    ((KCone.scaleEquiv 1 _ hc).trans (scaledCongr c (KCone.sphereEquiv E))) z hr

/-- **Balls in hyperbolic spaces.** The hyperbolic space of curvature `-1 / c²` is that of curvature
`-1` with the metric multiplied by `c`. -/
theorem measure_ball_hyperbolicSpace {c : ℝ} [NeZero c] (hc : 0 < c)
    [MeasurableSpace (ScaledSpace c (HyperbolicSpace E))]
    [BorelSpace (ScaledSpace c (HyperbolicSpace E))]
    (hE : Module.finrank ℝ E = n) (hn : n ≠ 0) (z : ScaledSpace c (HyperbolicSpace E))
    (hr : 0 ≤ r) : μHE[n] (ball z r) = modelVolume (-1 / c ^ 2) n r :=
  measure_ball_eq_modelVolume_of_isometryEquiv hE hn
    ((KCone.scaleEquiv (-1) _ hc).trans (scaledCongr c (KCone.hyperbolicEquiv E))) z hr

end TopComb.AlexandrovVolume
