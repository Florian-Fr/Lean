module

public import OptimalBrouwer.Approximation
public import TauCeti.Analysis.Convex.SchauderFixedPoint

@[expose] public section

/-!
# Klee's theorem

The theorem of Klee that the introduction of arXiv:2512.14934 cites [Klee 1961, Theorem 3]: an
`ε`-continuous self-map of a nonempty compact convex subset of a real normed space has an
`ε'`-fixed point for every `ε' > ε` (`klee_theorem`). The proof gives an `ε`-fixed point
(`klee_theorem_le`). The continuous partition-of-unity approximation `g` of `f` at a uniform
scale `δ` (`exists_continuous_mem_convexHull_ball_image`) maps the convex set into itself, so it
has a fixed point `y` by Schauder's theorem (Tau Ceti's `schauderFixedPoint_compactConvex`). Then
`y = g y` is a convex combination of values `f z` with `dist z y < δ`, all within `ε` of `f y`.
-/

noncomputable section

open Set Metric

namespace OptimalBrouwer

/-- Klee's theorem with `ε' = ε`: an `ε`-continuous self-map of a nonempty compact convex subset of
a real normed space has an `ε`-fixed point. -/
theorem klee_theorem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hX : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    {f : X → X} (hf : IsEpsContinuous ε f) : ∃ x : X, dist x (f x) ≤ ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨δ, hδ, hdiam⟩ := hf.exists_uniform_ball_image_ediam_le
  obtain ⟨F, hF⟩ := exists_continuous_mem_convexHull_ball_image (fun z => (f z : E)) hδ
  have hFX : ∀ x, F x ∈ X := fun x => by
    refine convexHull_min ?_ hconv (hF x)
    rintro _ ⟨z, -, rfl⟩
    exact (f z).property
  let G : C(X, X) := ⟨fun x => ⟨F x, hFX x⟩, F.continuous.subtype_mk hFX⟩
  obtain ⟨y, hy⟩ := TauCeti.schauderFixedPoint_compactConvex hX hconv hne G
  have hyF : (y : E) = F y := congrArg Subtype.val hy.symm
  -- Every value `f z` with `z` near `y` is within `ε` of `f y`.
  have hclose : (fun z => (f z : E)) '' Metric.ball y δ ⊆ Metric.closedBall (f y : E) ε := by
    rintro _ ⟨z, hz, rfl⟩
    have he : edist (f z) (f y) ≤ ENNReal.ofReal ε :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hz)
        (mem_image_of_mem f (Metric.mem_ball_self hδ))).trans (hdiam y)
    rw [Metric.mem_closedBall, ← Subtype.dist_eq]
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp (by simpa only [edist_dist] using he)
  have hmem : (y : E) ∈ Metric.closedBall (f y : E) ε := by
    rw [hyF]
    exact convexHull_min hclose (convex_closedBall _ _) (hF y)
  exact ⟨y, by rw [Subtype.dist_eq]; exact hmem⟩

/-- **Klee's theorem** [Klee 1961, Theorem 3], cited in the introduction of arXiv:2512.14934: if
`X` is a nonempty compact convex subset of a real normed space and `f : X → X` is
`ε`-continuous, then `f` has an `ε'`-fixed point for every `ε' > ε`. -/
theorem klee_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hX : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty) {ε ε' : ℝ} (hε : 0 ≤ ε)
    {f : X → X} (hf : IsEpsContinuous ε f) (hε' : ε < ε') : ∃ x : X, dist x (f x) ≤ ε' := by
  obtain ⟨x, hx⟩ := klee_theorem_le hX hconv hne hε hf
  exact ⟨x, hx.trans hε'.le⟩

end OptimalBrouwer
