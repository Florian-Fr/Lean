module

public import TopComb.PLTop.Surgery.TubeInj

@[expose] public section

/-!
# Thin tubes over a core with point-dependent frames

The sweep of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is a thickening
`Φ(b, z) = G b + ε D b z` of a two-dimensional core disk `G` by a frame field `D b`, which depends
on the point `b` of the core (not on a real parameter, as in `injective_thin_tube`,
`PLTop/Surgery/TubeInj.lean`). The core is ruled and piecewise bilinear, so near pairs satisfy the
linear relation `G b' - G b = Lm (b' - b)` only up to a small error `η ‖b' - b‖`.

`exists_injOn_thin_tube`: if `G` is continuous and injective on a compact `B`, the secants of
`D b` lie in a set of frames `𝓜 b`, `D` is Lipschitz in `b` and bounded, and near pairs satisfy
`‖G b' - G b - Lm (b' - b)‖ ≤ η ‖b' - b‖` with a uniform margin
`‖b' - b‖ + ‖z‖ ≤ C' ‖Lm (b' - b) + M z‖` for the frames `M ∈ 𝓜 b'`, where `C' η < 1`, then `Φ` is
injective on `B × box` for every small `ε > 0`.

Proof. Far pairs: `‖G b - G b'‖ ≥ c > 0` by compactness, while the pushes have size `≤ ε C₀`.
Near pairs: the equation reads `Lm (b' - b) + M (ε (z' - z)) = -r + ε e` with `‖r‖ ≤ η ‖b' - b‖`
and `‖e‖ ≤ L ‖b' - b‖`, and the margin gives `(1 - C' (η + ε L)) ‖b' - b‖ + ε ‖z' - z‖ ≤ 0`.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **A thin tube over a core with point-dependent frames is injective.** -/
theorem exists_injOn_thin_tube {G : E → F} {B : Set E} (hB : IsCompact B)
    (hGc : ContinuousOn G B) (hinj : InjOn G B) {box : Set Z} {D : E → Z → F}
    {𝓜 : E → Set (Z →L[ℝ] F)}
    (hsec : ∀ b ∈ B, ∀ z ∈ box, ∀ z' ∈ box, ∃ M ∈ 𝓜 b, D b z' - D b z = M (z' - z))
    {L : ℝ} (hL : ∀ b ∈ B, ∀ b' ∈ B, ∀ z ∈ box, ‖D b z - D b' z‖ ≤ L * ‖b - b'‖)
    {C₀ : ℝ} (hC₀ : ∀ b ∈ B, ∀ z ∈ box, ‖D b z‖ ≤ C₀)
    {ρ C' η : ℝ} (hρ : 0 < ρ) (hC' : 0 ≤ C') (hη : C' * η < 1)
    (hmargin : ∀ b ∈ B, ∀ b' ∈ B, dist b b' < ρ → ∃ Lm : E →L[ℝ] F,
      ‖G b' - G b - Lm (b' - b)‖ ≤ η * ‖b' - b‖ ∧
      ∀ M ∈ 𝓜 b', ∀ z, ‖b' - b‖ + ‖z‖ ≤ C' * ‖Lm (b' - b) + M z‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      InjOn (fun x : E × Z => G x.1 + ε • D x.1 x.2) (B ×ˢ box) := by
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_dist_image hB hGc hinj hρ
  set C₁ := max C₀ 0 + 1 with hC₁
  set L₁ := max L 0 + 1 with hL₁
  have hC₁0 : 0 < C₁ := by positivity
  have hL₁0 : 0 < L₁ := by positivity
  -- the room left by the error of the near-pair relation
  set κ := 1 - C' * η with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  refine ⟨min (c / (4 * C₁)) (κ / (2 * ((C' + 1) * L₁))),
    lt_min (div_pos hc (by positivity)) (div_pos hκ0 (by positivity)), ?_⟩
  rintro ε ⟨hε, hεle⟩ ⟨b, z⟩ ⟨hb, hz⟩ ⟨b', z'⟩ ⟨hb', hz'⟩ heq
  simp only at heq
  have hε1 : ε ≤ c / (4 * C₁) := hεle.trans (min_le_left _ _)
  have hε2 : ε ≤ κ / (2 * ((C' + 1) * L₁)) := hεle.trans (min_le_right _ _)
  -- near pair
  have hnear : dist b b' < ρ := by
    by_contra hd
    have h1 := hfar b hb b' hb' (not_lt.1 hd)
    have h2 : dist (G b) (G b') ≤ ε * (2 * C₁) := by
      rw [dist_eq_norm, show G b - G b' = ε • D b' z' - ε • D b z by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (ε • D b' z'), ← heq, add_comm]]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have := hC₀ b' hb' z' hz'
      have := hC₀ b hb z hz
      have : C₀ ≤ C₁ := by rw [hC₁]; linarith [le_max_left C₀ 0]
      nlinarith
    have : ε * (2 * C₁) < c := by
      calc ε * (2 * C₁) ≤ c / (4 * C₁) * (2 * C₁) := by gcongr
        _ = c / 2 := by field_simp; ring
        _ < c := by linarith
    linarith
  obtain ⟨Lm, hLm, hmar⟩ := hmargin b hb b' hb' hnear
  obtain ⟨M, hM, hMeq⟩ := hsec b' hb' z hz z' hz'
  set e := D b z - D b' z with he
  set r := G b' - G b - Lm (b' - b) with hr
  have hkey : Lm (b' - b) + M (ε • (z' - z)) = -r + ε • e := by
    rw [map_smul, ← hMeq, hr, he]
    have : G b' - G b = ε • D b z - ε • D b' z' := by
      rw [sub_eq_sub_iff_add_eq_add, ← heq, add_comm]
    rw [this]
    simp only [smul_sub]
    abel
  have hE : ‖e‖ ≤ L₁ * ‖b' - b‖ := by
    refine (hL b hb b' hb' z hz).trans ?_
    rw [← norm_neg (b - b'), neg_sub]
    exact mul_le_mul_of_nonneg_right (by rw [hL₁]; linarith [le_max_left L 0]) (norm_nonneg _)
  have hbound := hmar M hM (ε • (z' - z))
  rw [hkey] at hbound
  have hrhs : ‖-r + ε • e‖ ≤ η * ‖b' - b‖ + ε * (L₁ * ‖b' - b‖) := by
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hLm) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hE hε.le
  have hεL : C' * (ε * L₁) ≤ κ / 2 := by
    have h1 : ε * ((C' + 1) * L₁) ≤ κ / 2 := by
      calc ε * ((C' + 1) * L₁) ≤ κ / (2 * ((C' + 1) * L₁)) * ((C' + 1) * L₁) :=
            mul_le_mul_of_nonneg_right hε2 (by positivity)
        _ = κ / 2 := by field_simp
    have h2 : C' * (ε * L₁) ≤ ε * ((C' + 1) * L₁) := by nlinarith
    linarith
  have hmain : ‖b' - b‖ + ‖ε • (z' - z)‖ ≤ (1 - κ / 2) * ‖b' - b‖ := by
    calc ‖b' - b‖ + ‖ε • (z' - z)‖ ≤ C' * ‖-r + ε • e‖ := hbound
      _ ≤ C' * (η * ‖b' - b‖ + ε * (L₁ * ‖b' - b‖)) := mul_le_mul_of_nonneg_left hrhs hC'
      _ = (C' * η + C' * (ε * L₁)) * ‖b' - b‖ := by ring
      _ ≤ (1 - κ + κ / 2) * ‖b' - b‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [hκ]; linarith
      _ = (1 - κ / 2) * ‖b' - b‖ := by ring
  have hbb : ‖b' - b‖ = 0 := by
    have := norm_nonneg (ε • (z' - z))
    nlinarith [norm_nonneg (b' - b)]
  have hbb' : b = b' := (sub_eq_zero.1 (norm_eq_zero.1 hbb)).symm
  subst hbb'
  have hz0 : ‖ε • (z' - z)‖ = 0 := by
    rw [hbb, mul_zero] at hmain
    exact le_antisymm (by linarith) (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hz0
  have := (mul_eq_zero.1 hz0).resolve_left hε.ne'
  rw [Prod.mk.injEq]
  exact ⟨rfl, (sub_eq_zero.1 (norm_eq_zero.1 this)).symm⟩

end TopComb
