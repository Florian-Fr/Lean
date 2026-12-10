module

public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# Injectivity of a thin pushed tube (C1♭)

The chart of C1♭ is `Ξ(b, z) = G(b) + ε · D(σ b, z)`. This file proves the abstract statement
that `Ξ` is injective on `B × box` for small `ε`. Hypotheses:
* `G` is continuous and injective on a compact `B`;
* `D s` has secants in a set of frames `𝓜 s`, and `D` is Lipschitz in `s` (`L`), uniformly
  bounded (`C₀`); `σ` is Lipschitz (`Lσ`);
* *uniform local margin*: two points of `B` at distance `< ρ` satisfy
  `G b' - G b = Lm (b' - b)` for a linear `Lm`, and `‖w‖ + ‖z‖ ≤ C' ‖Lm w + M z‖` for every
  frame `M ∈ 𝓜 (σ b')`.

The margin comes from the two-piece structure of `G` (`Collar.sub_eq_of_two_piece`) and the
complementarity of the frames, made uniform by compactness. For `Steps.disp`, the secant and
Lipschitz facts are `Surgery/DispSecant.lean`.

Proof.
* Far pairs: `‖G b - G b'‖ ≥ c > 0` by compactness, while the pushes have size `≤ ε C₀`.
* Near pairs: the equation reads `Lm (b' - b) + M (ε (z' - z)) = -ε E` with
  `‖E‖ ≤ L Lσ ‖b' - b‖`. The margin gives `‖b' - b‖ ≤ C' ε L Lσ ‖b' - b‖`, hence `b = b'`, and
  then `z = z'`.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Far apart points of a compact set on which `G` is continuous and injective have images
uniformly far apart. -/
theorem exists_pos_le_dist_image {G : E → F} {B : Set E} (hB : IsCompact B)
    (hGc : ContinuousOn G B) (hinj : InjOn G B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > 0, ∀ b ∈ B, ∀ b' ∈ B, ρ ≤ dist b b' → c ≤ dist (G b) (G b') := by
  set P := (B ×ˢ B) ∩ {x : E × E | ρ ≤ dist x.1 x.2}
  have hP : IsCompact P := (hB.prod hB).inter_right (isClosed_le continuous_const continuous_dist)
  rcases P.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun b hb b' hb' hd => absurd
      (show (b, b') ∈ P from ⟨⟨hb, hb'⟩, hd⟩) ?_⟩
    rw [he]
    exact id
  have hcont : ContinuousOn (fun x : E × E => dist (G x.1) (G x.2)) P :=
    continuous_dist.comp_continuousOn
      ((hGc.comp continuousOn_fst fun x (hx : x ∈ P) => hx.1.1).prodMk
        (hGc.comp continuousOn_snd fun x (hx : x ∈ P) => hx.1.2))
  obtain ⟨x₀, hx₀, hmin⟩ := hP.exists_isMinOn hne hcont
  refine ⟨dist (G x₀.1) (G x₀.2), ?_, fun b hb b' hb' hd =>
    isMinOn_iff.1 hmin (b, b') ⟨⟨hb, hb'⟩, hd⟩⟩
  refine dist_pos.2 fun h => ?_
  have := hinj hx₀.1.1 hx₀.1.2 h
  have h2 : ρ ≤ dist x₀.1 x₀.2 := hx₀.2
  rw [this, dist_self] at h2
  linarith

/-- **A thin pushed tube is injective.** -/
theorem injective_thin_tube {G : E → F} {B : Set E} (hB : IsCompact B) (hGc : ContinuousOn G B)
    (hinj : InjOn G B) {σ : E → ℝ} {Lσ : ℝ} (hσ : ∀ b b', |σ b - σ b'| ≤ Lσ * ‖b - b'‖)
    {box : Set Z} {D : ℝ → Z → F} {𝓜 : ℝ → Set (Z →L[ℝ] F)}
    (hsec : ∀ s, ∀ z ∈ box, ∀ z' ∈ box, ∃ M ∈ 𝓜 s, D s z' - D s z = M (z' - z))
    {L : ℝ} (hL : ∀ s s', ∀ z ∈ box, ‖D s z - D s' z‖ ≤ L * |s - s'|)
    {C₀ : ℝ} (hC₀ : ∀ s, ∀ z ∈ box, ‖D s z‖ ≤ C₀)
    {ρ C' : ℝ} (hρ : 0 < ρ) (hC' : 0 ≤ C')
    (hmargin : ∀ b ∈ B, ∀ b' ∈ B, dist b b' < ρ → ∃ Lm : E →L[ℝ] F,
      G b' - G b = Lm (b' - b) ∧ ∀ M ∈ 𝓜 (σ b'), ∀ w z, ‖w‖ + ‖z‖ ≤ C' * ‖Lm w + M z‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ b ∈ B, ∀ b' ∈ B, ∀ z ∈ box, ∀ z' ∈ box,
      G b + ε • D (σ b) z = G b' + ε • D (σ b') z' → b = b' ∧ z = z' := by
  obtain ⟨c, hc, hfar⟩ := exists_pos_le_dist_image hB hGc hinj hρ
  set K := C' * (max L 0 * max Lσ 0) + 1 with hK
  set C₁ := max C₀ 0 + 1 with hC₁
  have hK0 : 0 < K := by positivity
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨min (c / (4 * C₁)) (1 / (2 * K)), lt_min (div_pos hc (by positivity)) (by positivity), ?_⟩
  rintro ε ⟨hε, hεle⟩ b hb b' hb' z hz z' hz' heq
  have hε1 : ε ≤ c / (4 * C₁) := hεle.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * K) := hεle.trans (min_le_right _ _)
  -- near pair
  have hnear : dist b b' < ρ := by
    by_contra hd
    have h1 := hfar b hb b' hb' (not_lt.1 hd)
    have h2 : dist (G b) (G b') ≤ ε * (2 * C₁) := by
      rw [dist_eq_norm, show G b - G b' = ε • D (σ b') z' - ε • D (σ b) z by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (ε • D (σ b') z'), ← heq, add_comm]]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have := hC₀ (σ b') z' hz'
      have := hC₀ (σ b) z hz
      have : C₀ ≤ C₁ := by rw [hC₁]; linarith [le_max_left C₀ 0]
      nlinarith
    have : ε * (2 * C₁) < c := by
      calc ε * (2 * C₁) ≤ c / (4 * C₁) * (2 * C₁) := by gcongr
        _ = c / 2 := by field_simp; ring
        _ < c := by linarith
    linarith
  obtain ⟨Lm, hLm, hmar⟩ := hmargin b hb b' hb' hnear
  obtain ⟨M, hM, hMeq⟩ := hsec (σ b') z hz z' hz'
  -- the equation `Lm (b' - b) + M (ε (z' - z)) = -ε E`
  set e := D (σ b') z - D (σ b) z with he
  have hkey : Lm (b' - b) + M (ε • (z' - z)) = -(ε • e) := by
    rw [← hLm, map_smul, ← hMeq]
    have : G b' - G b = ε • D (σ b) z - ε • D (σ b') z' := by
      rw [sub_eq_sub_iff_add_eq_add, ← heq, add_comm]
    rw [this, he]
    simp only [smul_sub]
    abel
  have hE : ‖e‖ ≤ max L 0 * max Lσ 0 * ‖b' - b‖ := by
    refine (hL (σ b') (σ b) z hz).trans ?_
    have h1 := hσ b' b
    calc L * |σ b' - σ b| ≤ max L 0 * |σ b' - σ b| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max L 0 * (max Lσ 0 * ‖b' - b‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (norm_nonneg _))) (le_max_right _ _)
      _ = _ := by ring
  have hbound := hmar M hM (b' - b) (ε • (z' - z))
  rw [hkey, norm_neg, norm_smul ε e, Real.norm_eq_abs, abs_of_pos hε] at hbound
  have hbb : ‖b' - b‖ = 0 := by
    have h3 : ‖b' - b‖ ≤ C' * (ε * (max L 0 * max Lσ 0 * ‖b' - b‖)) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hε.le) hC'))
    have h4 : C' * (max L 0 * max Lσ 0) ≤ K := by rw [hK]; linarith
    have h5 : ε * K ≤ 1 / 2 := by
      calc ε * K ≤ 1 / (2 * K) * K := mul_le_mul_of_nonneg_right hε2 hK0.le
        _ = 1 / 2 := by field_simp
    have h6 : C' * (ε * (max L 0 * max Lσ 0 * ‖b' - b‖)) ≤ 1 / 2 * ‖b' - b‖ := by
      have : C' * (ε * (max L 0 * max Lσ 0 * ‖b' - b‖)) =
          ε * (C' * (max L 0 * max Lσ 0)) * ‖b' - b‖ := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ε * (C' * (max L 0 * max Lσ 0)) ≤ ε * K := mul_le_mul_of_nonneg_left h4 hε.le
        _ ≤ 1 / 2 := h5
    linarith [norm_nonneg (b' - b)]
  have hbb' : b = b' := (sub_eq_zero.1 (norm_eq_zero.1 hbb)).symm
  refine ⟨hbb', ?_⟩
  subst hbb'
  have hz0 : ‖ε • (z' - z)‖ = 0 := by
    simp only [he, sub_self, norm_zero, mul_zero, zero_add] at hbound
    exact le_antisymm hbound (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hz0
  have := (mul_eq_zero.1 hz0).resolve_left hε.ne'
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

end AdmissiblePrescribable
