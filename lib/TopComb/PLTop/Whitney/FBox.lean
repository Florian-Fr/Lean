module

public import TopComb.PLTop.Whitney.FPath
public import TopComb.PLTop.Whitney.Choices

@[expose] public section

/-!
# The box of `F` as a tube with linear slices

For the injective Whitney move the box of the sheet `F` around the arc from `a = u_X` to `b = u_Y`
must be a tube with linear slices: `F (ψ t y) = F (ψ t 0) + ε D t y` with `D t` linear and
independent of the thickness `ε`.

`exists_fbox`: the core of the box is the straightened generic path (`exists_straight_path`,
`PLTop/Whitney/FPath.lean`): `ψ t y = bend (a + t d₁ + ε slice Q d₁ (ρ t) y)`, `d₁ = 2 (c - a)`,
with the shear `ρ` of `exists_wall_box` (`PLTop/Whitney/WallBox.lean`), which is zero near the
ends, so that there the slices are `Q y`. For small `ε` the box lies in a given open set `U`, is
injective on `[-T, 1 + T] × B̄(0, 1)`, and `F` is affine on its slices.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace TopComb

namespace WallBox

variable {p n d : ℕ}

/-- The slice as a linear map. -/
def sliceL (Q : Matrix (Fin p) (Fin n) ℝ) (e : Fin p → ℝ) (ρ : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
  Matrix.toLin' Q + LinearMap.smulRight (dotL ρ : (Fin n → ℝ) →L[ℝ] ℝ).toLinearMap e

theorem sliceL_apply (Q : Matrix (Fin p) (Fin n) ℝ) (e : Fin p → ℝ) (ρ y : Fin n → ℝ) :
    sliceL Q e ρ y = slice Q e ρ y := by
  simp [sliceL, slice, dotL_apply]

theorem norm_slice_le' {Q : Matrix (Fin p) (Fin n) ℝ} {CQ : ℝ} (hQ : ∀ y, ‖Q *ᵥ y‖ ≤ CQ * ‖y‖)
    (e : Fin p → ℝ) (ρ y : Fin n → ℝ) :
    ‖slice Q e ρ y‖ ≤ (CQ + (∑ i, |ρ i|) * ‖e‖) * ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  refine add_le_add (hQ y) ?_
  have := abs_dotProduct_le ρ y
  nlinarith [norm_nonneg e, norm_nonneg y]

/-- An affine function of one variable keeps a weak sign between two points where it has it. -/
theorem sign_between {g : ℝ → ℝ} {m : ℝ} (hg : ∀ s s', g s' = g s + (s' - s) * m)
    {u u' s : ℝ} (hs : s ∈ Icc u u') :
    (0 ≤ g u → 0 ≤ g u' → 0 ≤ g s) ∧ (g u ≤ 0 → g u' ≤ 0 → g s ≤ 0) := by
  have e : (u' - u) * g s = (u' - s) * g u + (s - u) * g u' := by
    rw [hg u s, hg u u']; ring
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with h | h
  · have : s = u := by linarith [hs.1, hs.2]
    subst this
    exact ⟨fun h1 _ => h1, fun h1 _ => h1⟩
  · have h0 : 0 < u' - u := sub_pos.2 h
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hs.2) h1
      have := mul_nonneg (sub_nonneg.2 hs.1) h2
      by_contra hc
      push Not at hc
      nlinarith
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h1
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.1) h2
      by_contra hc
      push Not at hc
      nlinarith

/-- An affine function of one variable changes its sign at most once on an interval. -/
theorem exists_sign_split {g : ℝ → ℝ} {m : ℝ} (hg : ∀ s s', g s' = g s + (s' - s) * m)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) : ∃ tc ∈ Icc t₁ t₂,
      ((∀ s ∈ Icc t₁ tc, 0 ≤ g s) ∨ (∀ s ∈ Icc t₁ tc, g s ≤ 0)) ∧
      ((∀ s ∈ Icc tc t₂, 0 ≤ g s) ∨ (∀ s ∈ Icc tc t₂, g s ≤ 0)) := by
  by_cases hsame : (0 ≤ g t₁ ∧ 0 ≤ g t₂) ∨ (g t₁ ≤ 0 ∧ g t₂ ≤ 0)
  · refine ⟨t₁, ⟨le_rfl, h12⟩, ?_, ?_⟩
    · rcases le_total 0 (g t₁) with h | h
      · left; intro s hs; rwa [show s = t₁ by linarith [hs.1, hs.2]]
      · right; intro s hs; rwa [show s = t₁ by linarith [hs.1, hs.2]]
    · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact fun s hs => (sign_between hg hs).1 h1 h2
      · right; exact fun s hs => (sign_between hg hs).2 h1 h2
  · push Not at hsame
    obtain ⟨hs1, hs2⟩ := hsame
    have e := hg t₁ t₂
    -- the root
    have hroot : ∃ tc ∈ Icc t₁ t₂, g tc = 0 := by
      rcases le_total 0 (g t₁) with h1 | h1
      · have h2 := hs1 h1
        have hden : 0 < g t₁ - g t₂ := by linarith
        set l := g t₁ / (g t₁ - g t₂) with hl
        have hl0 : 0 ≤ l := div_nonneg h1 hden.le
        have hl1 : l ≤ 1 := (div_le_one hden).2 (by linarith)
        have hlm : l * (g t₁ - g t₂) = g t₁ := div_mul_cancel₀ _ hden.ne'
        refine ⟨t₁ + l * (t₂ - t₁), ⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [hg t₁]
        linear_combination (-l) * e - hlm
      · have h2 := hs2 h1
        have hden : 0 < g t₂ - g t₁ := by linarith
        set l := (-g t₁) / (g t₂ - g t₁) with hl
        have hl0 : 0 ≤ l := div_nonneg (by linarith) hden.le
        have hl1 : l ≤ 1 := (div_le_one hden).2 (by linarith)
        have hlm : l * (g t₂ - g t₁) = -g t₁ := div_mul_cancel₀ _ hden.ne'
        refine ⟨t₁ + l * (t₂ - t₁), ⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [hg t₁]
        linear_combination (-l) * e + hlm
    obtain ⟨tc, htc, hgc⟩ := hroot
    refine ⟨tc, htc, ?_, ?_⟩
    · rcases le_total 0 (g t₁) with h1 | h1
      · left; exact fun s hs => (sign_between hg hs).1 h1 hgc.ge
      · right; exact fun s hs => (sign_between hg hs).2 h1 hgc.le
    · rcases le_total 0 (g t₁) with h1 | h1
      · right; exact fun s hs => (sign_between hg hs).2 hgc.le (hs1 h1).le
      · left; exact fun s hs => (sign_between hg hs).1 hgc.ge (hs2 h1).le

/-- **Scaled secants.** If `f` is affine on `[t₁, tc]` and on `[tc, t₂]`, every multiple
`l (f t₂ - f t₁)`, `0 < l ≤ 1`, is a secant of `f` over a subinterval. -/
theorem exists_secant_scale {V : Type*} [AddCommGroup V] [Module ℝ V] {f : ℝ → V}
    {t₁ t₂ tc : ℝ} (h12 : t₁ < t₂) (htc : tc ∈ Icc t₁ t₂) {e₁ e₂ : V}
    (h1 : ∀ s ∈ Icc t₁ tc, f s = f tc + (s - tc) • e₁)
    (h2 : ∀ s ∈ Icc tc t₂, f s = f tc + (s - tc) • e₂) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) :
    ∃ s₁ s₂, s₁ ∈ Icc t₁ t₂ ∧ s₂ ∈ Icc t₁ t₂ ∧ s₁ < s₂ ∧ f s₂ - f s₁ = l • (f t₂ - f t₁) := by
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨hc1, hc2⟩ := htc
  have a1 := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hc1)
  have a2 := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hc2)
  have a3 := mul_nonneg hl0.le (sub_nonneg.2 hc1)
  have a4 := mul_nonneg hl0.le (sub_nonneg.2 hc2)
  have a5 := mul_pos hl0 (sub_pos.2 h12)
  have m1 : tc + l * (t₁ - tc) ∈ Icc t₁ tc := ⟨by nlinarith, by nlinarith⟩
  have m2 : tc + l * (t₂ - tc) ∈ Icc tc t₂ := ⟨by nlinarith, by nlinarith⟩
  refine ⟨tc + l * (t₁ - tc), tc + l * (t₂ - tc), ⟨m1.1, m1.2.trans hc2⟩,
    ⟨hc1.trans m2.1, m2.2⟩, by nlinarith, ?_⟩
  rw [h1 _ m1, h2 _ m2, h1 t₁ ⟨le_rfl, hc1⟩, h2 t₂ ⟨hc2, le_rfl⟩]
  module

set_option maxHeartbeats 1000000 in
/-- **The box of `F`.** Let `F` be PL on the cube and affine near `a ≠ b`; let `U ⊆ int I^p` be
open with the `ε₀`-balls around `[a, b]` in it; let `Q` be a frame with `[Q | 2 (c - a)]`
injective for `c` near the midpoint. Then there are an apex `c` and a bend functional `ℓ`
(`exists_straight_path`), `T > 0`, a Lipschitz shear `ρ` vanishing for `t ≤ T` and `t ≥ 1 - T`,
linear maps `D t`, and `ε₁ > 0` such that for `0 < ε ≤ ε₁` the box
`ψ t y = bend (a + t d₁ + ε slice Q d₁ (ρ t) y)` maps `[-T, 1 + T] × B̄(0, 1)` injectively into
`U`, with `F (ψ t y) = F (ψ t 0) + ε D t y`. If `F` is injective on `U`, the core arc
`α t = F (ψ t 0)` is transverse to the slices: for some `r > 0`, every secant `α t₂ - α t₁` with
`t₁ ≠ t₂` within `r` of `t` together with `D t` is injective. -/
theorem exists_fbox (hp : 2 ≤ p) {F : (Fin p → ℝ) → Fin d → ℝ}
    (hF : TauCeti.IsPiecewiseAffineOn F (unitCube p)) {U : Set (Fin p → ℝ)} (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube p)) {a b : Fin p → ℝ} (hab : a ≠ b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε₀ ⊆ U)
    {Aa Ab : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, F x = Aa x) (hAb : ∀ x ∈ ball b ρb, F x = Ab x)
    (Q : Matrix (Fin p) (Fin n) ℝ)
    (hQ : ∀ c ∈ ball (midpoint ℝ a b) ε₀, ∀ (y : Fin n → ℝ) (τ : ℝ),
      Q *ᵥ y + τ • ((2 : ℝ) • (c - a)) = 0 → y = 0 ∧ τ = 0) :
    ∃ c ∈ ball (midpoint ℝ a b) ε₀, (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      ∃ ℓ : Fin p → ℝ, ℓ ⬝ᵥ ((2 : ℝ) • (c - a)) = 1 ∧ ℓ ⬝ᵥ (b - (2 : ℝ) • c + a) = 0 ∧
      ∃ T : ℝ, 0 < T ∧ ∃ ρ : ℝ → Fin n → ℝ, (∀ t, (t ≤ T ∨ 1 - T ≤ t) → ρ t = 0) ∧
      (∃ L, 0 ≤ L ∧ ∀ t t', ‖ρ t - ρ t'‖ ≤ L * |t - t'|) ∧
      ∃ D : ℝ → (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ), ∃ ε₁ : ℝ, 0 < ε₁ ∧ (∀ ε ∈ Ioc 0 ε₁,
        (∀ t ∈ Icc (-T) (1 + T), ∀ y : Fin n → ℝ, ‖y‖ ≤ 1 →
          GBase.bend a (b - (2 : ℝ) • c + a) ℓ
            (a + t • ((2 : ℝ) • (c - a)) + ε • slice Q ((2 : ℝ) • (c - a)) (ρ t) y) ∈ U ∧
          F (GBase.bend a (b - (2 : ℝ) • c + a) ℓ
            (a + t • ((2 : ℝ) • (c - a)) + ε • slice Q ((2 : ℝ) • (c - a)) (ρ t) y)) =
            F (GBase.bend a (b - (2 : ℝ) • c + a) ℓ (a + t • ((2 : ℝ) • (c - a)))) +
              ε • D t y) ∧
        InjOn (fun x : ℝ × (Fin n → ℝ) => GBase.bend a (b - (2 : ℝ) • c + a) ℓ
            (a + x.1 • ((2 : ℝ) • (c - a)) + ε • slice Q ((2 : ℝ) • (c - a)) (ρ x.1) x.2))
          (Icc (-T) (1 + T) ×ˢ closedBall 0 1)) ∧
        (InjOn F U → ∃ r > 0, ∀ t ∈ Icc (-T) (1 + T), ∀ t₁ t₂ : ℝ, |t₁ - t| < r → |t₂ - t| < r →
          t₁ ≠ t₂ → ∀ (v : ℝ) (w : Fin n → ℝ),
            v • (F (GBase.bend a (b - (2 : ℝ) • c + a) ℓ (a + t₂ • ((2 : ℝ) • (c - a)))) -
              F (GBase.bend a (b - (2 : ℝ) • c + a) ℓ (a + t₁ • ((2 : ℝ) • (c - a))))) +
              D t w = 0 → v = 0 ∧ w = 0) := by
  classical
  obtain ⟨c, hc, hγU, ℓ, hℓd, hℓw, htwo⟩ :=
    exists_straight_path hp hF hUI hab hε₀ hUε hρa hρb hAa hAb
  refine ⟨c, hc, hγU, ℓ, hℓd, hℓw, ?_⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Fin p → ℝ, d₁ = (2 : ℝ) • (c - a) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Fin p → ℝ, w' = b - (2 : ℝ) • c + a := ⟨_, rfl⟩
  have hQc := hQ c hc
  rw [← hd₁] at hℓd htwo hQc ⊢
  rw [← hw'] at hℓw htwo ⊢
  set θ := GBase.bend a w' ℓ with hθdef
  set f : (Fin p → ℝ) → Fin d → ℝ := fun w => F (θ w) with hfdef
  set x : ℝ → Fin p → ℝ := fun t => a + t • d₁ with hxdef
  have hd₁0 : d₁ ≠ 0 := fun h0 => by
    have := hQc 0 1 (by rw [h0]; simp)
    exact one_ne_zero this.2
  set Λ : ℝ := ∑ i, |ℓ i| with hΛdef
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hdot : ∀ w t, ℓ ⬝ᵥ (w - a) = ℓ ⬝ᵥ (w - x t) + t := fun w t => by
    rw [show w - a = (w - x t) + t • d₁ by simp only [hxdef]; abel, dotProduct_add,
      dotProduct_smul, hℓd, smul_eq_mul, mul_one]
  have hbx1 : x 1 + w' = b := by simp only [hxdef, hd₁, hw']; module
  -- the bend is affine and Lipschitz on its far side
  set Lb : ℝ := 1 + 2 * Λ * ‖w'‖ with hLbdef
  have hbAff : ∀ v v', ‖bendAff a w' ℓ v - bendAff a w' ℓ v'‖ ≤ Lb * ‖v - v'‖ := by
    intro v v'
    rw [bendAff_apply, bendAff_apply]
    rw [show v + (2 * (ℓ ⬝ᵥ (v - a)) - 1) • w' - (v' + (2 * (ℓ ⬝ᵥ (v' - a)) - 1) • w') =
      (v - v') + (2 * (ℓ ⬝ᵥ (v - v'))) • w' by
        simp only [dotProduct_sub]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two, hLbdef]
    have := abs_dotProduct_le ℓ (v - v')
    nlinarith [norm_nonneg w', norm_nonneg (v - v')]
  have hbx : ∀ t, bendAff a w' ℓ (x t) = b + (t - 1) • (d₁ + (2 : ℝ) • w') := fun t => by
    rw [bendAff_apply, show x t - a = t • d₁ by simp only [hxdef]; abel, dotProduct_smul, hℓd,
      smul_eq_mul, mul_one, ← hbx1]
    simp only [hxdef]
    module
  -- the ends
  set T : ℝ := min (1 / 8) (min (min ρa ε₀ / (4 * (‖d₁‖ + 1)))
    (min ρb ε₀ / (4 * (‖d₁ + (2 : ℝ) • w'‖ + 1)))) with hTdef
  have hT : 0 < T := by rw [hTdef]; have := lt_min hρa hε₀; have := lt_min hρb hε₀; positivity
  have hT8 : T ≤ 1 / 8 := min_le_left _ _
  have hTa : T * (‖d₁‖ + 1) ≤ min ρa ε₀ / 4 := by
    have h : T ≤ min ρa ε₀ / (4 * (‖d₁‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hTb : T * (‖d₁ + (2 : ℝ) • w'‖ + 1) ≤ min ρb ε₀ / 4 := by
    have h : T ≤ min ρb ε₀ / (4 * (‖d₁ + (2 : ℝ) • w'‖ + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hxa : ∀ t, |t| ≤ T → dist (x t) a ≤ min ρa ε₀ / 4 := by
    intro t ht
    rw [dist_eq_norm, show x t - a = t • d₁ by simp only [hxdef]; abel, norm_smul,
      Real.norm_eq_abs]
    nlinarith [norm_nonneg d₁, abs_nonneg t]
  have hxb : ∀ t, |t - 1| ≤ T → dist (bendAff a w' ℓ (x t)) b ≤ min ρb ε₀ / 4 := by
    intro t ht
    rw [hbx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (d₁ + (2 : ℝ) • w'), abs_nonneg (t - 1)]
  set R₀ : ℝ := min (ρa / 4) (min (ρb / (4 * Lb)) (1 / (8 * (Λ + 1)))) with hR₀def
  have hLb : 0 < Lb := by rw [hLbdef]; positivity
  have hR₀ : 0 < R₀ := by rw [hR₀def]; positivity
  have hR₀Λ : 2 * Λ * R₀ ≤ 1 / 4 := by
    have h : R₀ ≤ 1 / (8 * (Λ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hdotw : ∀ w t, w ∈ ball (x t) R₀ → |ℓ ⬝ᵥ (w - x t)| ≤ Λ * R₀ := fun w t hw =>
    (abs_dotProduct_le ℓ _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (mem_ball.1 hw).le) hΛ)
  have hnearA : ∀ t ∈ Icc (-T) T, AffNear f (x t) := by
    intro t ht
    refine ⟨Aa, R₀, hR₀, fun w hw => ?_⟩
    have h1 : 2 * (ℓ ⬝ᵥ (w - a)) ≤ 1 := by
      rw [hdot w t]
      have := (abs_le.1 (hdotw w t hw)).2
      linarith [ht.2]
    have h2 : w ∈ ball a ρa := by
      rw [mem_ball]
      have h3 := hxa t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
      have h4 : min ρa ε₀ ≤ ρa := min_le_left _ _
      have : dist w (x t) < ρa / 4 := (mem_ball.1 hw).trans_le (min_le_left _ _)
      linarith [dist_triangle w (x t) a, hρa]
    simp only [hfdef, hθdef, GBase.bend_of_le h1]
    exact hAa w h2
  have hnearB : ∀ t ∈ Icc (1 - T) (1 + T), AffNear f (x t) := by
    intro t ht
    refine ⟨Ab.comp (bendAff a w' ℓ), R₀, hR₀, fun w hw => ?_⟩
    have h1 : 1 ≤ 2 * (ℓ ⬝ᵥ (w - a)) := by
      rw [hdot w t]
      have := (abs_le.1 (hdotw w t hw)).1
      linarith [ht.1]
    have h2 : bendAff a w' ℓ w ∈ ball b ρb := by
      rw [mem_ball]
      have hb1 : dist (bendAff a w' ℓ (x t)) b ≤ ρb / 4 :=
        (hxb t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans
          (by have := min_le_left ρb ε₀; linarith)
      have hb2 : dist (bendAff a w' ℓ w) (bendAff a w' ℓ (x t)) < ρb / 4 := by
        rw [dist_eq_norm]
        refine (hbAff w (x t)).trans_lt ?_
        have hR : R₀ ≤ ρb / (4 * Lb) := (min_le_right _ _).trans (min_le_left _ _)
        have : ‖w - x t‖ < R₀ := by rw [← dist_eq_norm]; exact mem_ball.1 hw
        calc Lb * ‖w - x t‖ < Lb * R₀ := mul_lt_mul_of_pos_left this hLb
          _ ≤ Lb * (ρb / (4 * Lb)) := mul_le_mul_of_nonneg_left hR hLb.le
          _ = ρb / 4 := by field_simp
      linarith [dist_triangle (bendAff a w' ℓ w) (bendAff a w' ℓ (x t)) b, hρb]
    simp only [hfdef, hθdef, bend_eq_bendAff h1, AffineMap.coe_comp, Function.comp_apply]
    exact hAb _ h2
  -- two-piece along the whole segment
  have htwo' : ∀ t ∈ Icc (-T) (1 + T), TwoPieceAt f (a + t • d₁) d₁ := by
    intro t ht
    by_cases h0 : t < 0
    · obtain ⟨B, R, hR, hB⟩ := hnearA t ⟨ht.1, by linarith⟩
      exact TwoPieceAt.of_eventually_eq_affine hd₁0
        (Filter.eventually_of_mem (ball_mem_nhds _ hR) hB)
    by_cases h1 : 1 < t
    · obtain ⟨B, R, hR, hB⟩ := hnearB t ⟨by linarith, ht.2⟩
      exact TwoPieceAt.of_eventually_eq_affine hd₁0
        (Filter.eventually_of_mem (ball_mem_nhds _ hR) hB)
    exact htwo t ⟨not_lt.1 h0, not_lt.1 h1⟩
  have hend : ∀ t ∈ Icc (-T) (1 + T), (t ≤ T ∨ 1 - T ≤ t) → AffNear f (a + t • d₁) := by
    rintro t ht (h | h)
    · exact hnearA t ⟨ht.1, h⟩
    · exact hnearB t ⟨h, ht.2⟩
  obtain ⟨ρ, hρ0, ⟨Lρ, hLρ, hρL⟩, κ, hκ, hloc⟩ := exists_wall_box Q htwo' hend
  refine ⟨T, hT, ρ, hρ0, ⟨Lρ, hLρ, hρL⟩, ?_⟩
  choose! A₁ A₂ φ hAφ hφsl hAsl using hloc
  refine ⟨fun t => (A₁ t).linear ∘ₗ sliceL Q d₁ (ρ t), ?_⟩
  -- bounds
  obtain ⟨CQ, hCQ, hQb⟩ := GBase.exists_mulVec_bound Q
  have hρb : ∀ t ∈ Icc (-T) (1 + T), (∑ i, |ρ t i|) ≤ n * (Lρ * 2) := by
    intro t ht
    have h0 : ρ (-T) = 0 := hρ0 _ (Or.inl (by linarith))
    have hn : ‖ρ t‖ ≤ Lρ * 2 := by
      have := hρL t (-T)
      rw [h0, sub_zero] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hLρ)
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    calc (∑ i, |ρ t i|) ≤ ∑ _i : Fin n, Lρ * 2 := Finset.sum_le_sum fun i _ => by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (ρ t) i).trans hn
      _ = n * (Lρ * 2) := by simp
  set Cs : ℝ := CQ + n * (Lρ * 2) * ‖d₁‖ + 1 with hCsdef
  have hCs : 0 < Cs := by rw [hCsdef]; positivity
  have hsl : ∀ t ∈ Icc (-T) (1 + T), ∀ y : Fin n → ℝ, ‖y‖ ≤ 1 → ‖slice Q d₁ (ρ t) y‖ ≤ Cs := by
    intro t ht y hy
    refine (norm_slice_le' hQb d₁ (ρ t) y).trans ?_
    have h1 : CQ + (∑ i, |ρ t i|) * ‖d₁‖ ≤ Cs - 1 := by
      rw [hCsdef]
      nlinarith [hρb t ht, norm_nonneg d₁]
    have h2 : 0 ≤ CQ + (∑ i, |ρ t i|) * ‖d₁‖ := by positivity
    nlinarith
  -- the core path lies in `U`
  have hcoreU : ∀ t ∈ Icc (-T) (1 + T), θ (x t) ∈ U := by
    intro t ht
    by_cases h0 : t < 0
    · have h1 : 2 * (ℓ ⬝ᵥ (x t - a)) ≤ 1 := by
        rw [hdot (x t) t, sub_self, dotProduct_zero, zero_add]; linarith
      rw [hθdef, GBase.bend_of_le h1]
      refine hUε 0 ⟨le_rfl, zero_le_one⟩ ?_
      rw [AffineMap.lineMap_apply_zero, mem_ball]
      have := hxa t (abs_le.2 ⟨by linarith [ht.1], by linarith⟩)
      have h4 : min ρa ε₀ ≤ ε₀ := min_le_right _ _
      linarith
    by_cases h1 : 1 < t
    · have h2 : 1 ≤ 2 * (ℓ ⬝ᵥ (x t - a)) := by
        rw [hdot (x t) t, sub_self, dotProduct_zero, zero_add]; linarith
      rw [hθdef, bend_eq_bendAff h2]
      refine hUε 1 ⟨zero_le_one, le_rfl⟩ ?_
      rw [AffineMap.lineMap_apply_one, mem_ball]
      have := hxb t (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)
      have h4 : min ρb ε₀ ≤ ε₀ := min_le_right _ _
      linarith
    · have := GBase.bend_line (vY := b) (hd₁ ▸ hℓd) t
      rw [← hd₁, ← hw'] at this
      rw [hθdef, show x t = a + t • d₁ from rfl, this]
      exact hγU t ⟨not_lt.1 h0, not_lt.1 h1⟩
  have hθc : Continuous θ := (GBase.isPL_bend a w' ℓ).continuousOn.comp_continuous
    continuous_id fun _ => mem_univ _
  have hKc : IsCompact ((fun t => θ (x t)) '' Icc (-T) (1 + T)) :=
    isCompact_Icc.image (hθc.comp (by fun_prop))
  obtain ⟨δU, hδU, hδUU⟩ := exists_thick hKc hUo (by
    rintro _ ⟨t, ht, rfl⟩; exact hcoreU t ht)
  -- `ε₁`
  set ε₁ : ℝ := min (κ / (2 * Cs)) (min (δU / (2 * (Lb * Cs))) (1 / (2 * (n * Lρ + 1))))
    with hε₁def
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; positivity
  refine ⟨ε₁, hε₁, fun ε hε => ⟨fun t ht y hy => ?_, ?_⟩, ?_⟩
  · have hsl' := hsl t ht y hy
    have hεCs : ε * Cs < κ := by
      have h : ε ≤ κ / (2 * Cs) := hε.2.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have hw : x t + ε • slice Q d₁ (ρ t) y ∈ ball (x t) κ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
      nlinarith [norm_nonneg (slice Q d₁ (ρ t) y), hε.1]
    refine ⟨?_, ?_⟩
    · refine hδUU _ (θ (x t)) ⟨t, ht, rfl⟩ ?_
      rw [dist_eq_norm, hθdef]
      refine (GBase.norm_bend_sub_le _ _).trans_lt ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
      have h : ε ≤ δU / (2 * (Lb * Cs)) := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at h
      have : (1 + 2 * (∑ i, |ℓ i|) * ‖w'‖) = Lb := by rw [hLbdef, hΛdef]
      rw [this]
      nlinarith [norm_nonneg (slice Q d₁ (ρ t) y)]
    · have hφw : φ t (x t + ε • slice Q d₁ (ρ t) y) = φ t (x t) := by
        rw [aff_add_real, map_smul, hφsl t ht y, smul_zero, add_zero]
      have hxt : x t ∈ ball (x t) κ := mem_ball_self hκ
      show f (x t + ε • slice Q d₁ (ρ t) y) = f (x t) + ε • ((A₁ t).linear (sliceL Q d₁ (ρ t) y))
      rw [sliceL_apply]
      rcases le_total 0 (φ t (x t)) with hpos | hneg
      · rw [((hAφ t ht) _ hw).1 (hφw ▸ hpos), ((hAφ t ht) _ hxt).1 hpos, aff_add, map_smul]
      · rw [((hAφ t ht) _ hw).2 (hφw ▸ hneg), ((hAφ t ht) _ hxt).2 hneg, aff_add, map_smul,
          hAsl t ht y]
  · rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ heq
    simp only at heq
    have heq' := GBase.bend_injective hℓw heq
    rw [mem_closedBall, dist_zero_right] at hy hy'
    have hsum : Q *ᵥ (ε • (y - y')) + ((t - t') + ε * (ρ t ⬝ᵥ y - ρ t' ⬝ᵥ y')) • d₁ = 0 := by
      have h2 : (a + t • d₁ + ε • slice Q d₁ (ρ t) y) - (a + t' • d₁ + ε • slice Q d₁ (ρ t') y') =
          0 := sub_eq_zero.2 heq'
      rw [← h2]
      simp only [slice, mulVec_smul, mulVec_sub]
      module
    obtain ⟨hy0, ht0⟩ := hQc _ _ hsum
    have hyy : y = y' := sub_eq_zero.1 ((smul_eq_zero.1 hy0).resolve_left hε.1.ne')
    subst hyy
    have hbd : |t - t'| ≤ ε * (n * Lρ) * |t - t'| := by
      have hρs : (∑ i, |(ρ t - ρ t') i|) ≤ n * (Lρ * |t - t'|) := by
        calc (∑ i, |(ρ t - ρ t') i|) ≤ ∑ _i : Fin n, Lρ * |t - t'| :=
              Finset.sum_le_sum fun i _ => by
                rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans (hρL t t')
          _ = n * (Lρ * |t - t'|) := by simp
      have key : |(ρ t - ρ t') ⬝ᵥ y| ≤ n * Lρ * |t - t'| := by
        refine (abs_dotProduct_le _ _).trans ?_
        calc (∑ i, |(ρ t - ρ t') i|) * ‖y‖ ≤ (n * (Lρ * |t - t'|)) * 1 :=
              mul_le_mul hρs hy (norm_nonneg _) (by positivity)
          _ = n * Lρ * |t - t'| := by ring
      have h3 : |t - t'| = ε * |(ρ t - ρ t') ⬝ᵥ y| := by
        rw [show t - t' = -(ε * ((ρ t - ρ t') ⬝ᵥ y)) by rw [sub_dotProduct]; linarith, abs_neg,
          abs_mul, abs_of_pos hε.1]
      calc |t - t'| = ε * |(ρ t - ρ t') ⬝ᵥ y| := h3
        _ ≤ ε * (n * Lρ * |t - t'|) := mul_le_mul_of_nonneg_left key hε.1.le
        _ = ε * (n * Lρ) * |t - t'| := by ring
    have hsmall : ε * (n * Lρ) < 1 := by
      have h : ε ≤ 1 / (2 * (n * Lρ + 1)) :=
        hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h
      have h0 : (0 : ℝ) ≤ n * Lρ := by positivity
      have h1 : ε * (n * Lρ) ≤ ε * (2 * (n * Lρ + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.1.le
      have h2 : 0 < ε * (2 * (n * Lρ + 1)) - ε * (n * Lρ) := by
        rw [← mul_sub]; exact mul_pos hε.1 (by linarith)
      linarith
    have : |t - t'| = 0 := by
      by_contra hne
      have hpos : 0 < |t - t'| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have : ε * (n * Lρ) * |t - t'| < 1 * |t - t'| := mul_lt_mul_of_pos_right hsmall hpos
      linarith
    rw [abs_eq_zero, sub_eq_zero] at this
    rw [this]
  · -- transversality of the core arc
    intro hFinj
    set κ' : ℝ := min κ (δU / Lb) with hκ'def
    have hκ' : 0 < κ' := lt_min hκ (div_pos hδU hLb)
    have hκκ : κ' ≤ κ := min_le_left _ _
    set r : ℝ := κ' / (4 * (‖d₁‖ + 1)) with hrdef
    have hr : 0 < r := by positivity
    refine ⟨r, hr, fun t ht t₁ t₂ h1 h2 hne v w hvw => ?_⟩
    have hxs : ∀ s, |s - t| < r → dist (x s) (x t) < κ' / 4 := by
      intro s hs
      rw [dist_eq_norm, show x s - x t = (s - t) • d₁ by simp only [hxdef]; module, norm_smul,
        Real.norm_eq_abs]
      calc |s - t| * ‖d₁‖ ≤ |s - t| * (‖d₁‖ + 1) := by nlinarith [abs_nonneg (s - t)]
        _ < r * (‖d₁‖ + 1) := mul_lt_mul_of_pos_right hs (by positivity)
        _ = κ' / 4 := by rw [hrdef]; field_simp
    have hU' : ∀ z, dist z (x t) < κ' → θ z ∈ U := by
      intro z hz
      refine hδUU _ (θ (x t)) ⟨t, ht, rfl⟩ ?_
      rw [dist_eq_norm, hθdef]
      refine (GBase.norm_bend_sub_le _ _).trans_lt ?_
      have : (1 + 2 * (∑ i, |ℓ i|) * ‖w'‖) = Lb := by rw [hLbdef, hΛdef]
      rw [this, ← dist_eq_norm]
      calc Lb * dist z (x t) < Lb * (δU / Lb) :=
            mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) hLb
        _ = δU := by field_simp
    -- `f` along the slices of `t` near `x t`
    have hsl : ∀ z y, z ∈ ball (x t) κ → z + slice Q d₁ (ρ t) y ∈ ball (x t) κ →
        f (z + slice Q d₁ (ρ t) y) = f z + (A₁ t).linear (slice Q d₁ (ρ t) y) := by
      intro z y hz hzy
      have hφw : φ t (z + slice Q d₁ (ρ t) y) = φ t z := by
        rw [aff_add_real, hφsl t ht y, add_zero]
      rcases le_total 0 (φ t z) with hpos | hneg
      · rw [((hAφ t ht) _ hzy).1 (hφw ▸ hpos), ((hAφ t ht) _ hz).1 hpos, aff_add]
      · rw [((hAφ t ht) _ hzy).2 (hφw ▸ hneg), ((hAφ t ht) _ hz).2 hneg, aff_add, hAsl t ht y]
    -- equal values on the box near `x t`
    have hinj' : ∀ s₁ s₂ y, dist (x s₂) (x t) < κ' →
        dist (x s₁ + slice Q d₁ (ρ t) y) (x t) < κ' →
        f (x s₂) = f (x s₁ + slice Q d₁ (ρ t) y) → y = 0 ∧ s₁ = s₂ := by
      intro s₁ s₂ y hs₂ hs₁ he
      have heq := GBase.bend_injective hℓw (hFinj (hU' _ hs₂) (hU' _ hs₁) he)
      have hsum : Q *ᵥ y + (ρ t ⬝ᵥ y - (s₂ - s₁)) • d₁ = 0 := by
        rw [← sub_eq_zero.2 heq.symm]
        simp only [hxdef, slice]
        module
      obtain ⟨hy0, hτ⟩ := hQc _ _ hsum
      subst hy0
      rw [dotProduct_zero] at hτ
      exact ⟨rfl, by linarith⟩
    -- small multiples of slices
    have hsmall : ∀ y : Fin n → ℝ, ∃ l ∈ Ioc (0 : ℝ) 1,
        ‖slice Q d₁ (ρ t) (l • y)‖ < κ' / 4 := by
      intro y
      set K := ‖slice Q d₁ (ρ t) y‖ with hK
      have hK0 : 0 ≤ K := norm_nonneg _
      set l := min 1 (κ' / (8 * (K + 1))) with hl
      have hl0 : 0 < l := lt_min one_pos (by positivity)
      have hl8 : l * (8 * (K + 1)) ≤ κ' := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      refine ⟨l, ⟨hl0, min_le_left _ _⟩, ?_⟩
      rw [← sliceL_apply, map_smul, sliceL_apply, norm_smul, Real.norm_of_nonneg hl0.le, ← hK]
      nlinarith
    have hA1 : ∀ s s', |s - t| < r → |s' - t| < r → 0 ≤ φ t (x s) → 0 ≤ φ t (x s') →
        f (x s') = f (x s) + (s' - s) • (A₁ t).linear d₁ := by
      intro s s' hs hs' h0 h0'
      rw [((hAφ t ht) _ (mem_ball.2 ((hxs s' hs').trans (by linarith)))).1 h0',
        ((hAφ t ht) _ (mem_ball.2 ((hxs s hs).trans (by linarith)))).1 h0,
        show x s' = x s + (s' - s) • d₁ by simp only [hxdef]; module, aff_add, map_smul]
    have hA2 : ∀ s s', |s - t| < r → |s' - t| < r → φ t (x s) ≤ 0 → φ t (x s') ≤ 0 →
        f (x s') = f (x s) + (s' - s) • (A₂ t).linear d₁ := by
      intro s s' hs hs' h0 h0'
      rw [((hAφ t ht) _ (mem_ball.2 ((hxs s' hs').trans (by linarith)))).2 h0',
        ((hAφ t ht) _ (mem_ball.2 ((hxs s hs).trans (by linarith)))).2 h0,
        show x s' = x s + (s' - s) • d₁ by simp only [hxdef]; module, aff_add, map_smul]
    have hg : ∀ s s', φ t (x s') = φ t (x s) + (s' - s) * (φ t).linear d₁ := by
      intro s s'
      rw [show x s' = x s + (s' - s) • d₁ by simp only [hxdef]; module, aff_add_real, map_smul,
        smul_eq_mul]
    -- no secant near `t` is a slice direction
    have hkey : ∀ s₁ s₂, |s₁ - t| < r → |s₂ - t| < r → s₁ < s₂ → ∀ y,
        f (x s₂) - f (x s₁) ≠ (A₁ t).linear (slice Q d₁ (ρ t) y) := by
      intro s₁ s₂ hs₁ hs₂ h12 y hc
      have hin : ∀ s ∈ Icc s₁ s₂, |s - t| < r := by
        intro s hs
        rw [abs_lt] at hs₁ hs₂ ⊢
        constructor <;> linarith [hs.1, hs.2]
      obtain ⟨tc, htc, hleft, hright⟩ := exists_sign_split hg h12.le
      have htcr := hin tc htc
      obtain ⟨e₁, he₁⟩ : ∃ e, ∀ s ∈ Icc s₁ tc, f (x s) = f (x tc) + (s - tc) • e := by
        rcases hleft with hl | hl
        · exact ⟨_, fun s hs => hA1 tc s htcr (hin s ⟨hs.1, hs.2.trans htc.2⟩)
            (hl tc ⟨htc.1, le_rfl⟩) (hl s hs)⟩
        · exact ⟨_, fun s hs => hA2 tc s htcr (hin s ⟨hs.1, hs.2.trans htc.2⟩)
            (hl tc ⟨htc.1, le_rfl⟩) (hl s hs)⟩
      obtain ⟨e₂, he₂⟩ : ∃ e, ∀ s ∈ Icc tc s₂, f (x s) = f (x tc) + (s - tc) • e := by
        rcases hright with hl | hl
        · exact ⟨_, fun s hs => hA1 tc s htcr (hin s ⟨htc.1.trans hs.1, hs.2⟩)
            (hl tc ⟨le_rfl, htc.2⟩) (hl s hs)⟩
        · exact ⟨_, fun s hs => hA2 tc s htcr (hin s ⟨htc.1.trans hs.1, hs.2⟩)
            (hl tc ⟨le_rfl, htc.2⟩) (hl s hs)⟩
      obtain ⟨l, hl, hly⟩ := hsmall y
      obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hu⟩ :=
        exists_secant_scale (f := fun s => f (x s)) h12 htc he₁ he₂ hl
      rw [hc, ← map_smul, ← sliceL_apply, ← map_smul, sliceL_apply] at hu
      have hd₁ := hxs u₁ (hin u₁ hu₁)
      have hd₂ : dist (x u₁ + slice Q d₁ (ρ t) (l • y)) (x t) < κ' / 2 := by
        calc _ ≤ dist (x u₁ + slice Q d₁ (ρ t) (l • y)) (x u₁) + dist (x u₁) (x t) :=
              dist_triangle _ _ _
          _ < κ' / 4 + κ' / 4 := by
              rw [dist_eq_norm, add_sub_cancel_left]; exact add_lt_add hly hd₁
          _ = κ' / 2 := by ring
      have hval : f (x u₂) = f (x u₁ + slice Q d₁ (ρ t) (l • y)) := by
        rw [hsl _ _ (mem_ball.2 (hd₁.trans (by linarith))) (mem_ball.2 (hd₂.trans
          (by linarith))), ← hu]
        abel
      have := (hinj' u₁ u₂ (l • y) ((hxs u₂ (hin u₂ hu₂)).trans (by linarith))
        (hd₂.trans (by linarith)) hval).2
      linarith
    by_cases hv : v = 0
    · subst hv
      rw [zero_smul, zero_add] at hvw
      have hDw : (A₁ t).linear (slice Q d₁ (ρ t) w) = 0 := by
        simpa [sliceL_apply] using hvw
      obtain ⟨l, hl, hlw⟩ := hsmall w
      have hd : dist (x t + slice Q d₁ (ρ t) (l • w)) (x t) < κ' / 4 := by
        rw [dist_eq_norm, add_sub_cancel_left]; exact hlw
      have hval : f (x t) = f (x t + slice Q d₁ (ρ t) (l • w)) := by
        rw [hsl _ _ (mem_ball_self hκ) (mem_ball.2 (hd.trans (by linarith))), ← sliceL_apply,
          map_smul, sliceL_apply, map_smul, hDw, smul_zero, add_zero]
      have h0 := (hinj' t t (l • w) (by rw [dist_self]; exact hκ') (hd.trans (by linarith))
        hval).1
      exact ⟨rfl, (smul_eq_zero.1 h0).resolve_left hl.1.ne'⟩
    · exfalso
      have hc : f (x t₂) - f (x t₁) = (A₁ t).linear (slice Q d₁ (ρ t) (-v⁻¹ • w)) := by
        have h' : v • (f (x t₂) - f (x t₁)) = -((A₁ t).linear (slice Q d₁ (ρ t) w)) := by
          have := eq_neg_of_add_eq_zero_left hvw
          simpa [sliceL_apply] using this
        rw [← sliceL_apply, map_smul, sliceL_apply, map_smul, neg_smul, ← smul_neg, ← h',
          smul_smul, inv_mul_cancel₀ hv, one_smul]
      rcases lt_or_gt_of_ne hne with h | h
      · exact hkey t₁ t₂ h1 h2 h _ hc
      · refine hkey t₂ t₁ h2 h1 h (-(-v⁻¹ • w)) ?_
        rw [← sliceL_apply, map_neg, sliceL_apply, map_neg, ← hc, neg_sub]

end WallBox

end TopComb
