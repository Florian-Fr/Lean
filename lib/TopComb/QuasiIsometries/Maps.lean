module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import TopComb.MetricConvergence.ScaledSpace

/-!
# Quasi-isometries: perturbation, scaling, finite Gromov–Hausdorff distance

Supplements to the calculus of `Metric.IsQuasiIsometricEmbedding`, `Metric.IsQuasiIsometry` and
`Metric.IsQuasiIsometric`. All spaces are pseudometric spaces in arbitrary universes.

## Main results

* `IsQuasiIsometricEmbedding.of_le`, `isQuasiIsometry_of_coarse_inverse`: a map with affine bounds
  in both directions, and a map with a coarse inverse, for arbitrary real constants.
* `IsQuasiIsometricEmbedding.of_dist_le`, `IsQuasiIsometry.of_dist_le`: a map at bounded distance
  from a quasi-isometry is a quasi-isometry.
* `IsQuasiIsometricEmbedding.mapScaled`, `IsQuasiIsometry.mapScaled`: an `(L, C)`-quasi-isometry
  `X → Y` is an `(L, |c| * C)`-quasi-isometry `cX → cY`. As `c → 0` the additive constant tends to
  `0`.
* `isQuasiIsometric_of_correspondenceEGHDist_ne_top`: spaces at finite Gromov–Hausdorff distance are
  quasi-isometric.
* `IsQuasiIsometricEmbedding.isQuasiIsometry_rangeFactorization`: a quasi-isometric embedding is a
  quasi-isometry onto its image.
-/

@[expose] public section

open Set Metric TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.QuasiIsometries

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {L C δ : ℝ} {f f' : X → Y}

/-- A map with affine bounds in both directions is a quasi-isometric embedding. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.of_le {a b : ℝ}
    (h₁ : ∀ x x', dist (f x) (f x') ≤ a * dist x x' + b)
    (h₂ : ∀ x x', dist x x' ≤ a * dist (f x) (f x') + b) :
    IsQuasiIsometricEmbedding (max 1 a) |b| f := by
  have hL : 1 ≤ max 1 a := le_max_left _ _
  have hL0 : 0 < max 1 a := by linarith
  refine ⟨hL, abs_nonneg b, fun x x' ↦ ⟨?_, (h₁ x x').trans ?_⟩⟩
  · have h3 : dist x x' ≤ max 1 a * (dist (f x) (f x') + |b|) := by
      refine (h₂ x x').trans ?_
      rw [mul_add]
      have h4 : b ≤ max 1 a * |b| := (le_abs_self b).trans
        (le_mul_of_one_le_left (abs_nonneg b) hL)
      have h5 : a * dist (f x) (f x') ≤ max 1 a * dist (f x) (f x') := by
        gcongr
        exact le_max_right _ _
      linarith
    rw [← inv_mul_le_iff₀ hL0] at h3
    linarith
  · gcongr
    exacts [le_max_right _ _, le_abs_self b]

/-- **Criterion by a coarse inverse.** If `f` and `g` increase distances at most by an affine
function and both compositions are at bounded distance from the identity, then `f` is a
quasi-isometry. -/
theorem isQuasiIsometry_of_coarse_inverse {g : Y → X} {a b c : ℝ}
    (hf : ∀ x x', dist (f x) (f x') ≤ a * dist x x' + b)
    (hg : ∀ y y', dist (g y) (g y') ≤ a * dist y y' + b)
    (hgf : ∀ x, dist (g (f x)) x ≤ c) (hfg : ∀ y, dist (f (g y)) y ≤ c) :
    IsQuasiIsometry (max 1 a) (|b| + 2 * |c|) f := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have hb0 := abs_nonneg b
  have h := IsQuasiIsometricEmbedding.of_le (f := f) (a := a) (b := |b| + 2 * |c|)
    (fun x x' ↦ (hf x x').trans (by linarith [le_abs_self b])) (fun x x' ↦ by
      have h1 := dist_triangle4 x (g (f x)) (g (f x')) x'
      rw [dist_comm x (g (f x))] at h1
      linarith [hg (f x) (f x'), hgf x, hgf x', le_abs_self b])
  rw [abs_of_nonneg (by linarith)] at h
  exact ⟨h, fun y ↦ ⟨g y, (hfg y).trans (by linarith)⟩⟩

/-- A map at distance at most `δ` from an `(L, C)`-quasi-isometric embedding is an
`(L, C + 2 * δ)`-quasi-isometric embedding. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.of_dist_le (hf : IsQuasiIsometricEmbedding L C f)
    (hδ : 0 ≤ δ) (h : ∀ x, dist (f x) (f' x) ≤ δ) : IsQuasiIsometricEmbedding L (C + 2 * δ) f' := by
  refine ⟨hf.one_le, by linarith [hf.nonneg], fun x x' ↦ ?_⟩
  have h1 := dist_triangle4 (f x) (f' x) (f' x') (f x')
  have h2 := dist_triangle4 (f' x) (f x) (f x') (f' x')
  have h3 := h x
  have h4 := h x'
  rw [dist_comm (f' x') (f x')] at h1
  rw [dist_comm (f' x) (f x)] at h2
  exact ⟨by linarith [hf.le_dist x x'], by linarith [hf.dist_le x x']⟩

/-- A map at distance at most `δ` from an `(L, C)`-quasi-isometry is an
`(L, C + 2 * δ)`-quasi-isometry. -/
theorem _root_.Metric.IsQuasiIsometry.of_dist_le (hf : IsQuasiIsometry L C f)
    (hδ : 0 ≤ δ) (h : ∀ x, dist (f x) (f' x) ≤ δ) : IsQuasiIsometry L (C + 2 * δ) f' := by
  refine ⟨hf.1.of_dist_le hδ h, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 y
  exact ⟨x, by linarith [dist_triangle (f' x) (f x) y, h x, dist_comm (f x) (f' x)]⟩

/-- A quasi-isometric embedding is a quasi-isometry onto its image. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.isQuasiIsometry_rangeFactorization
    (hf : IsQuasiIsometricEmbedding L C f) : IsQuasiIsometry L C (rangeFactorization f) :=
  ⟨hf, fun ⟨_, x, hx⟩ ↦ ⟨x, by
    subst hx
    exact (dist_self (rangeFactorization f x)).trans_le hf.nonneg⟩⟩

/-- A quasi-isometric embedding whose image is a net is a quasi-isometry. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.isQuasiIsometry {D : ℝ}
    (hf : IsQuasiIsometricEmbedding L C f) (h : ∀ y, ∃ x, dist (f x) y ≤ D) :
    IsQuasiIsometry L (max C D) f :=
  ⟨hf.mono le_rfl (le_max_left _ _), fun y ↦ (h y).imp fun _ hx ↦ hx.trans (le_max_right _ _)⟩

/-! ### Scaled spaces -/

/-- An `(L, C)`-quasi-isometric embedding `X → Y` is an `(L, |c| * C)`-quasi-isometric embedding
`cX → cY`. -/
theorem _root_.Metric.IsQuasiIsometricEmbedding.mapScaled (hf : IsQuasiIsometricEmbedding L C f)
    (c : ℝ) :
    IsQuasiIsometricEmbedding L (|c| * C) (mapScaled c f) := by
  refine ⟨hf.one_le, mul_nonneg (abs_nonneg c) hf.nonneg, fun x x' ↦ ?_⟩
  rw [dist_scaledSpace, dist_scaledSpace, toScaled_symm_mapScaled, toScaled_symm_mapScaled]
  have h1 := mul_le_mul_of_nonneg_left (hf.le_dist ((toScaled c).symm x) ((toScaled c).symm x'))
    (abs_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (hf.dist_le ((toScaled c).symm x) ((toScaled c).symm x'))
    (abs_nonneg c)
  constructor <;> linarith

/-- An `(L, C)`-quasi-isometry `X → Y` is an `(L, |c| * C)`-quasi-isometry `cX → cY`. -/
theorem _root_.Metric.IsQuasiIsometry.mapScaled (hf : IsQuasiIsometry L C f) (c : ℝ) :
    IsQuasiIsometry L (|c| * C) (mapScaled c f) := by
  refine ⟨hf.1.mapScaled c, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 ((toScaled c).symm y)
  refine ⟨toScaled c x, ?_⟩
  rw [dist_scaledSpace, toScaled_symm_mapScaled, Equiv.symm_apply_apply]
  gcongr

/-- A space and its copy with the distance multiplied by `c ≠ 0` are quasi-isometric. -/
theorem isQuasiIsometric_scaledSpace {c : ℝ} (hc : c ≠ 0) :
    IsQuasiIsometric X (ScaledSpace c X) := by
  have h0 : 0 < |c| := abs_pos.2 hc
  refine ⟨_, _, toScaled c, IsQuasiIsometricEmbedding.of_le (a := max |c| |c|⁻¹) (b := 0)
    (fun x x' ↦ ?_) (fun x x' ↦ ?_), fun y ↦ ⟨(toScaled c).symm y, by simp⟩⟩
  · rw [dist_toScaled, add_zero]
    gcongr
    exact le_max_left _ _
  · rw [dist_toScaled, add_zero]
    calc dist x x' = |c|⁻¹ * (|c| * dist x x') := by rw [inv_mul_cancel_left₀ h0.ne']
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### Finite Gromov–Hausdorff distance -/

/-- Spaces at finite Gromov–Hausdorff distance are quasi-isometric, with multiplicative constant
`1`. -/
theorem exists_isQuasiIsometry_one_iff :
    (∃ (C : ℝ) (f : X → Y), IsQuasiIsometry 1 C f) ↔ correspondenceEGHDist X Y ≠ ⊤ := by
  refine ⟨fun ⟨C, f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((isApproxIsometry_iff_isQuasiIsometry hf.1.nonneg).2 hf).correspondenceEGHDist_le
  · obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (X := X) (Y := Y)
      (ε := (correspondenceEGHDist X Y).toReal + 1)
      ((ENNReal.lt_ofReal_iff_toReal_lt h).2 (lt_add_one _))
    exact ⟨_, f, (isApproxIsometry_iff_isQuasiIsometry (by positivity)).1 hf⟩

/-- Spaces at finite Gromov–Hausdorff distance are quasi-isometric. -/
theorem isQuasiIsometric_of_correspondenceEGHDist_ne_top (h : correspondenceEGHDist X Y ≠ ⊤) :
    IsQuasiIsometric X Y :=
  let ⟨C, f, hf⟩ := exists_isQuasiIsometry_one_iff.2 h
  ⟨1, C, f, hf⟩

end TopComb.QuasiIsometries
