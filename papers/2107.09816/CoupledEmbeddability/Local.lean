module

public import TopComb.Coupled.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-!
# Local coupled embeddings

Proposition 3.9 of arXiv:2107.09816 in local coordinates: a map `ℝ^m × ℝ^n → ℝ^d` whose mixed
second derivative is nonsingular at a point is a coupled embedding on a product neighborhood of
that point. The proof makes the paper's Taylor argument quantitative with two applications of the
mean value inequality.
-/

noncomputable section

open Filter Topology TopComb.Coupled

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {m n d : ℕ}

/-- `f` is a local coupled embedding at `(x, y)` (Definition 3.7 of arXiv:2107.09816): it has no
axis-aligned parallelogram on some product neighborhood of `(x, y)`. It is stated for maps on any
product of topological spaces `X × Y`. -/
def IsLocalCoupledEmbeddingAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → E d) (x : X) (y : Y) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ V, ∀ y₂ ∈ V, x₁ ≠ x₂ → y₁ ≠ y₂ →
    rectangularDifference f x₁ x₂ y₁ y₂ ≠ 0

/-- The second derivative of `f` at `(x, y)` on the pair `(u, 0)`, `(0, v)`: the mixed second
derivative `∂²f/∂x∂y` as a bilinear map. -/
def mixedDeriv (f : E m × E n → E d) (x : E m) (y : E n) (u : E m) (v : E n) : E d :=
  fderiv ℝ (fderiv ℝ f) (x, y) (0, v) (u, 0)

/-- `f` is coupled nonsingular at `(x, y)` (Definition 3.8 of arXiv:2107.09816, second
formulation): the second derivative is nonzero on every pair `(u, 0)`, `(0, v)` with `u ≠ 0` and
`v ≠ 0`. -/
def IsCoupledNonsingularAt (f : E m × E n → E d) (x : E m) (y : E n) : Prop :=
  ∀ u v, u ≠ 0 → v ≠ 0 → mixedDeriv f x y u v ≠ 0

/-- A nonsingular mixed bilinear map is bounded below by a multiple of `‖u‖ ‖v‖`. -/
private theorem exists_pos_mul_le_norm (L : E m × E n →L[ℝ] E m × E n →L[ℝ] E d)
    (hL : ∀ u v, u ≠ 0 → v ≠ 0 → L (0, v) (u, 0) ≠ 0) :
    ∃ c > 0, ∀ u v, c * (‖u‖ * ‖v‖) ≤ ‖L (0, v) (u, 0)‖ := by
  set S := Metric.sphere (0 : E m) 1 ×ˢ Metric.sphere (0 : E n) 1
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hcont : Continuous fun z : E m × E n => ‖L (0, z.2) (z.1, 0)‖ := by fun_prop
  have hnorm : ∀ {k : ℕ} (w : E k), w ≠ 0 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E k) 1 := by
    intro k w hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hscale : ∀ (u : E m) (v : E n),
      L (0, ‖v‖⁻¹ • v) (‖u‖⁻¹ • u, 0) = (‖u‖⁻¹ * ‖v‖⁻¹) • L (0, v) (u, 0) := by
    intro u v
    have h1 : ((0 : E m), ‖v‖⁻¹ • v) = ‖v‖⁻¹ • ((0 : E m), v) := by simp
    have h2 : (‖u‖⁻¹ • u, (0 : E n)) = ‖u‖⁻¹ • (u, (0 : E n)) := by simp
    rw [h1, h2, map_smul, map_smul]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul]
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · refine ⟨1, one_pos, fun u v => ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hmem : (‖u‖⁻¹ • u, ‖v‖⁻¹ • v) ∈ S := ⟨hnorm u hu, hnorm v hv⟩
    rw [hSe] at hmem
    exact hmem.elim
  obtain ⟨z, hzS, hz⟩ := hS.exists_isMinOn hSn hcont.continuousOn
  have hz₁ : z.1 ≠ 0 := by
    have := hzS.1
    rw [mem_sphere_zero_iff_norm] at this
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  have hz₂ : z.2 ≠ 0 := by
    have := hzS.2
    rw [mem_sphere_zero_iff_norm] at this
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  refine ⟨‖L (0, z.2) (z.1, 0)‖, norm_pos_iff.2 (hL _ _ hz₁ hz₂), fun u v => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hmin := isMinOn_iff.1 hz _ (show (‖u‖⁻¹ • u, ‖v‖⁻¹ • v) ∈ S from
    ⟨hnorm u hu, hnorm v hv⟩)
  simp only at hmin
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 hu)) (inv_pos.2 (norm_pos_iff.2 hv)))] at hmin
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  calc ‖L (0, z.2) (z.1, 0)‖ * (‖u‖ * ‖v‖)
      ≤ ‖u‖⁻¹ * ‖v‖⁻¹ * ‖L (0, v) (u, 0)‖ * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
    _ = ‖L (0, v) (u, 0)‖ := by field_simp

/-- Proposition 3.9 of arXiv:2107.09816 at one point, in local coordinates: a map that is `C²`
near `(x, y)` and coupled nonsingular at `(x, y)` is a local coupled embedding at `(x, y)`. -/
theorem proposition_3_9_at {f : E m × E n → E d} {x : E m} {y : E n}
    (hf : ContDiffAt ℝ 2 f (x, y)) (hB : IsCoupledNonsingularAt f x y) :
    IsLocalCoupledEmbeddingAt f x y := by
  set p : E m × E n := (x, y)
  set L := fderiv ℝ (fderiv ℝ f) p
  obtain ⟨c, hc, hcL⟩ := exists_pos_mul_le_norm L hB
  have h1 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q := hf.eventually (by simp)
  have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ (fderiv ℝ f) q - L‖ < c / 2 := by
    filter_upwards [hD2.eventually (Metric.ball_mem_nhds L (half_pos hc))] with q hq
    convert hq using 1
    exact (dist_eq_norm_sub (fderiv ℝ (fderiv ℝ f) q) L).symm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, Metric.ball y r,
    Metric.ball_mem_nhds y hr, ?_⟩
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  have hmem : ∀ ξ ∈ Metric.ball x r, ∀ η ∈ Metric.ball y r, (ξ, η) ∈ Metric.ball p r := by
    intro ξ hξ η hη
    rw [← ball_prod_same]
    exact ⟨hξ, hη⟩
  -- The mean value inequality in the second variable, for a fixed first variable and direction.
  have inner : ∀ ξ ∈ Metric.ball x r, ∀ u : E m,
      ‖fderiv ℝ f (ξ, y₁) (u, 0) - fderiv ℝ f (ξ, y₂) (u, 0) - L (0, y₁ - y₂) (u, 0)‖ ≤
        c / 2 * ‖u‖ * ‖y₁ - y₂‖ := by
    intro ξ hξ u
    let ev := ContinuousLinearMap.apply ℝ (E d) ((u, 0) : E m × E n)
    let inr := ContinuousLinearMap.inr ℝ (E m) (E n)
    have hderiv : ∀ η ∈ Metric.ball y r,
        HasFDerivWithinAt (fun η => fderiv ℝ f (ξ, η) (u, 0))
          (ev ∘L (fderiv ℝ (fderiv ℝ f) (ξ, η) ∘L inr)) (Metric.ball y r) η := by
      intro η hη
      have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (ξ, η) :=
        ((hball _ (hmem ξ hξ η hη)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)
      exact (ev.hasFDerivAt.comp η
        (hdiff.hasFDerivAt.comp η (hasFDerivAt_prodMk_right ξ η))).hasFDerivWithinAt
    have hbound : ∀ η ∈ Metric.ball y r,
        ‖ev ∘L (fderiv ℝ (fderiv ℝ f) (ξ, η) ∘L inr) - ev ∘L (L ∘L inr)‖ ≤ c / 2 * ‖u‖ := by
      intro η hη
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hle : ‖fderiv ℝ (fderiv ℝ f) (ξ, η) - L‖ ≤ c / 2 :=
        (hball _ (hmem ξ hξ η hη)).2.le
      calc ‖(ev ∘L (fderiv ℝ (fderiv ℝ f) (ξ, η) ∘L inr) - ev ∘L (L ∘L inr)) v‖
          = ‖(fderiv ℝ (fderiv ℝ f) (ξ, η) - L) (0, v) (u, 0)‖ := rfl
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) (ξ, η) - L‖ * ‖((0 : E m), v)‖ *
              ‖((u, 0) : E m × E n)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) (ξ, η) - L‖ * ‖v‖ * ‖u‖ := by simp [Prod.norm_def]
        _ ≤ c / 2 * ‖v‖ * ‖u‖ := by gcongr
        _ = c / 2 * ‖u‖ * ‖v‖ := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hbound
      (convex_ball y r) hy₂ hy₁
    exact hmv
  -- The mean value inequality in the first variable.
  let inl := ContinuousLinearMap.inl ℝ (E m) (E n)
  let h : E m → E d := fun ξ => f (ξ, y₁) - f (ξ, y₂)
  have hderiv : ∀ ξ ∈ Metric.ball x r, HasFDerivWithinAt h
      (fderiv ℝ f (ξ, y₁) ∘L inl - fderiv ℝ f (ξ, y₂) ∘L inl) (Metric.ball x r) ξ := by
    intro ξ hξ
    have d₁ : DifferentiableAt ℝ f (ξ, y₁) :=
      (hball _ (hmem ξ hξ y₁ hy₁)).1.differentiableAt (by norm_num)
    have d₂ : DifferentiableAt ℝ f (ξ, y₂) :=
      (hball _ (hmem ξ hξ y₂ hy₂)).1.differentiableAt (by norm_num)
    exact ((d₁.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_left ξ y₁)).sub
      (d₂.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_left ξ y₂))).hasFDerivWithinAt
  have hbound : ∀ ξ ∈ Metric.ball x r,
      ‖(fderiv ℝ f (ξ, y₁) ∘L inl - fderiv ℝ f (ξ, y₂) ∘L inl) - L (0, y₁ - y₂) ∘L inl‖ ≤
        c / 2 * ‖y₁ - y₂‖ := by
    intro ξ hξ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    calc ‖((fderiv ℝ f (ξ, y₁) ∘L inl - fderiv ℝ f (ξ, y₂) ∘L inl) - L (0, y₁ - y₂) ∘L inl) u‖
        = ‖fderiv ℝ f (ξ, y₁) (u, 0) - fderiv ℝ f (ξ, y₂) (u, 0) - L (0, y₁ - y₂) (u, 0)‖ := rfl
      _ ≤ c / 2 * ‖u‖ * ‖y₁ - y₂‖ := inner ξ hξ u
      _ = c / 2 * ‖y₁ - y₂‖ * ‖u‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hbound
    (convex_ball x r) hx₂ hx₁
  have hΦ : h x₁ - h x₂ = rectangularDifference f x₁ x₂ y₁ y₂ := by
    simp only [h, rectangularDifference]
    abel
  have hψ : (L (0, y₁ - y₂) ∘L inl) (x₁ - x₂) = L (0, y₁ - y₂) (x₁ - x₂, 0) := rfl
  have hlow := hcL (x₁ - x₂) (y₁ - y₂)
  have hpos : 0 < ‖x₁ - x₂‖ * ‖y₁ - y₂‖ :=
    mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) (norm_pos_iff.2 (sub_ne_zero.2 hy))
  intro h0
  rw [hΦ, h0, zero_sub, norm_neg, hψ] at hmv
  nlinarith

/-- Proposition 3.9 of arXiv:2107.09816 in local coordinates: a map that is `C²` on an open set
`W ⊆ ℝ^m × ℝ^n` and coupled nonsingular at every point of `W` is a local coupled embedding at
every point of `W`. -/
theorem proposition_3_9 {f : E m × E n → E d} {W : Set (E m × E n)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f W) (hB : ∀ z ∈ W, IsCoupledNonsingularAt f z.1 z.2) :
    ∀ z ∈ W, IsLocalCoupledEmbeddingAt f z.1 z.2 :=
  fun z hz => proposition_3_9_at (hf.contDiffAt (hW.mem_nhds hz)) (hB z hz)

end CoupledEmbeddability
