module

public import MetricReconstruction.GromovHausdorff

@[expose] public section

/-!
# Thickenings inside the thickening of a common space

Let `φ : X → W` and `ψ : Y → W` be maps to a metric space `W`, for instance isometric embeddings.
Push-forward along `φ` and `ψ` maps `VR^m(X; ∞)` and `VR^m(Y; ∞)` to `VR^m(W; ∞)`, isometrically
if `φ` and `ψ` are isometric embeddings (`TopComb.FiniteProbability.isometry_map`). The Hausdorff
distance of the two images in `VR^m(W; ∞)` equals the Hausdorff distance of `φ(X)` and `ψ(Y)` in
`W` (`hausdorffEDist_range_map_finiteProbability`).

* `≤`: if every point `φ(x)` is within `r` of a point `ψ(g(x))`, then pushing a law `μ` on `X`
  forward along `g` gives a law on `Y` whose image is within `r` of the image of `μ`
  (`TopComb.FiniteProbability.dist_map_map_le`); likewise with `X` and `Y` exchanged.
* `≥`: the distance from `δ_{φ(x)}` to the image of a law `ν` on `Y` is the integral of
  `d(φ(x), ψ(y))` against `ν` (`TopComb.FiniteProbability.dist_dirac_right`), so it is at least
  the distance from `φ(x)` to `ψ(Y)` (`infEDist_le_infEDist_dirac_range_map`).
-/

noncomputable section

open TopComb Metric
open scoped ENNReal

namespace MetricReconstruction

variable {X Y W : Type*} [MetricSpace W]

/-- The distance from a point `w` to `ψ(Y)` is at most the distance from `δ_w` to the
push-forwards of the laws on `Y`. -/
theorem infEDist_le_infEDist_dirac_range_map (w : W) (ψ : Y → W) :
    infEDist w (Set.range ψ) ≤
      infEDist (FiniteProbability.dirac w) (Set.range (FiniteProbability.map ψ)) := by
  refine le_infEDist.mpr ?_
  rintro _ ⟨ν, rfl⟩
  obtain ⟨y₀, -⟩ := ν.support_nonempty
  have hc : infEDist w (Set.range ψ) ≠ ∞ :=
    ne_top_of_le_ne_top (edist_ne_top w (ψ y₀)) (infEDist_le_edist_of_mem (Set.mem_range_self y₀))
  rw [edist_dist, dist_comm, FiniteProbability.dist_dirac_right, FiniteProbability.linearExt_map,
    ← ENNReal.ofReal_toReal hc]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← FiniteProbability.linearExt_const (infEDist w (Set.range ψ)).toReal ν]
  refine FiniteProbability.linearExt_mono ν fun y _ => ?_
  have h := infEDist_le_edist_of_mem (x := w) (Set.mem_range_self (f := ψ) y)
  rw [edist_dist] at h
  rw [Function.comp_apply, dist_comm]
  exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h

/-- If `φ(X)` lies within Hausdorff distance `< r` of `ψ(Y)`, then every push-forward of a law on
`X` is within `r` of a push-forward of a law on `Y`. -/
theorem exists_edist_map_le_of_hausdorffEDist_lt (φ : X → W) (ψ : Y → W) {r : ℝ≥0∞}
    (hr : hausdorffEDist (Set.range φ) (Set.range ψ) < r) (hrt : r ≠ ∞) :
    ∀ a ∈ Set.range (FiniteProbability.map φ),
      ∃ b ∈ Set.range (FiniteProbability.map ψ), edist a b ≤ r := by
  rintro _ ⟨μ, rfl⟩
  have h : ∀ x, ∃ y, dist (φ x) (ψ y) ≤ r.toReal := fun x => by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hr
    rw [edist_dist] at hy
    exact ⟨y, ((ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hrt).mp hy).le⟩
  choose g hg using h
  refine ⟨_, Set.mem_range_self (FiniteProbability.map g μ), ?_⟩
  rw [edist_dist, FiniteProbability.map_map]
  refine ENNReal.ofReal_le_of_le_toReal ((FiniteProbability.dist_map_map_le _ _ μ).trans ?_)
  rw [← FiniteProbability.linearExt_const r.toReal μ]
  exact FiniteProbability.linearExt_mono _ fun x _ => hg x

/-- **Thickenings inside a common space.** For maps `φ : X → W` and `ψ : Y → W` to a metric space
`W` (for instance isometric embeddings of metric spaces `X` and `Y`), the Hausdorff distance in
`VR^m(W; ∞)` of the push-forwards of `VR^m(X; ∞)` and `VR^m(Y; ∞)` equals the Hausdorff distance of
`φ(X)` and `ψ(Y)` in `W`. -/
theorem hausdorffEDist_range_map_finiteProbability (φ : X → W) (ψ : Y → W) :
    hausdorffEDist (Set.range (FiniteProbability.map φ)) (Set.range (FiniteProbability.map ψ)) =
      hausdorffEDist (Set.range φ) (Set.range ψ) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_)
    (hausdorffEDist_le_of_infEDist ?_ ?_)
  · rcases eq_or_ne r ∞ with rfl | hrt
    · exact le_top
    exact hausdorffEDist_le_of_mem_edist (exists_edist_map_le_of_hausdorffEDist_lt φ ψ hr hrt)
      (exists_edist_map_le_of_hausdorffEDist_lt ψ φ (by rwa [hausdorffEDist_comm]) hrt)
  · rintro _ ⟨x, rfl⟩
    refine (infEDist_le_infEDist_dirac_range_map (φ x) ψ).trans ?_
    rw [← FiniteProbability.map_dirac]
    exact infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self _)
  · rintro _ ⟨y, rfl⟩
    refine (infEDist_le_infEDist_dirac_range_map (ψ y) φ).trans ?_
    rw [← FiniteProbability.map_dirac, hausdorffEDist_comm]
    exact infEDist_le_hausdorffEDist_of_mem (Set.mem_range_self _)

end MetricReconstruction
