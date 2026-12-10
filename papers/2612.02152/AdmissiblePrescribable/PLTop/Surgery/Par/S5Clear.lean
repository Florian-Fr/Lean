module

public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Cone

@[expose] public section

/-!
# Linear clearance along `λ_G` (C1♭, `q = d − 2`)

From H′ (the half-open segments from the circle to the apex miss `G(b_G)`), (B) (the apex is in
the range of no affine piece of `G`) and (N2) (near each point of `[v_X, v_Y]`, `G` is affine or
two-piece across a hyperplane transverse to the segment), the segments from `λ_G` toward `c`
clear `G(b_G)` linearly: `κ₀ θ ≤ dist (λ s + θ (c − λ s)) y`.

* `exists_homog_lower`: a linear map with no zero on a closed cone is bounded below there.
* `model_bound`: the local model (a two-piece sheet, base point on one side).
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace S5

/-- **A linear map without zeros on a closed cone is bounded below on it.** -/
theorem exists_homog_lower {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →ₗ[ℝ] W)
    {C : Set V} (hC : IsClosed C) (hcone : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C)
    (hf : ∀ x ∈ C, f x = 0 → x = 0) : ∃ m > 0, ∀ x ∈ C, m * ‖x‖ ≤ ‖f x‖ := by
  have hfc : Continuous f := LinearMap.continuous_of_finiteDimensional f
  set S := C ∩ Metric.sphere (0 : V) 1
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hC
  have hscale : ∀ x ∈ C, x ≠ 0 → ‖x‖⁻¹ • x ∈ S := fun x hx hx0 =>
    ⟨hcone x hx _ (inv_nonneg.2 (norm_nonneg _)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have := hscale x hx hx0
      rw [hSe] at this
      exact absurd this (Set.notMem_empty _)
  obtain ⟨x₀, hx₀S, hmin⟩ := hS.exists_isMinOn hSne (continuous_norm.comp hfc).continuousOn
  have hx₀0 : x₀ ≠ 0 := by
    intro h; have := hx₀S.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  have hm : 0 < ‖f x₀‖ := norm_pos_iff.2 fun h => hx₀0 (hf x₀ hx₀S.1 h)
  refine ⟨‖f x₀‖, hm, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have h1 : ‖f x₀‖ ≤ ‖f (‖x‖⁻¹ • x)‖ := hmin (hscale x hx hx0)
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  calc ‖f x₀‖ * ‖x‖ ≤ (‖x‖⁻¹ * ‖f x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h1 hxpos.le
    _ = ‖f x‖ := by field_simp

/-- **The local model.** On the closed cone of `(α, θ, η)` with `α, θ ≥ 0`, `ψ η + α ≤ 0` (and
`α = 0` unless `R`), the map `α n + θ v − L η` has no zero but `0`; then it is `≥ κ θ`. -/
theorem model_bound {q d : ℕ} (L : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (ψ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (n v : Fin d → ℝ) (R : Prop)
    (hZ : ∀ (α θ : ℝ) (η : Fin q → ℝ), 0 ≤ α → 0 ≤ θ → ψ η + α ≤ 0 → (R ∨ α = 0) →
      α • n + θ • v = L η → α = 0 ∧ θ = 0 ∧ η = 0) :
    ∃ κ > 0, ∀ (α θ : ℝ) (η : Fin q → ℝ), 0 ≤ α → 0 ≤ θ → ψ η + α ≤ 0 → (R ∨ α = 0) →
      κ * θ ≤ ‖α • n + θ • v - L η‖ := by
  let f : (ℝ × ℝ × (Fin q → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearMap.fst ℝ ℝ _).smulRight n + ((LinearMap.fst ℝ ℝ _).comp (LinearMap.snd ℝ ℝ _)).smulRight v
      - L.comp ((LinearMap.snd ℝ ℝ _).comp (LinearMap.snd ℝ ℝ _))
  have hf : ∀ x : ℝ × ℝ × (Fin q → ℝ), f x = x.1 • n + x.2.1 • v - L x.2.2 := fun x => rfl
  set C : Set (ℝ × ℝ × (Fin q → ℝ)) :=
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ ψ x.2.2 + x.1 ≤ 0 ∧ (R ∨ x.1 = 0)}
  have hψc : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ
  have hC : IsClosed C := by
    have hR : IsClosed {x : ℝ × ℝ × (Fin q → ℝ) | R ∨ x.1 = 0} := by
      by_cases hr : R
      · simp [hr]
      · simp only [hr, false_or]; exact isClosed_eq continuous_fst continuous_const
    refine ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le ((hψc.comp (continuous_snd.comp continuous_snd)).add continuous_fst)
          continuous_const).inter hR)))
  have hcone : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C := by
    rintro ⟨α, θ, η⟩ ⟨h1, h2, h3, h4⟩ r hr
    refine ⟨mul_nonneg hr h1, mul_nonneg hr h2, ?_, ?_⟩
    · show ψ (r • η) + r * α ≤ 0
      rw [map_smul, smul_eq_mul, ← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos hr h3
    · rcases h4 with h | h
      · exact Or.inl h
      · right; show r * α = 0; simp only at h; rw [h, mul_zero]
  obtain ⟨m, hm, hbd⟩ := exists_homog_lower f hC hcone (by
    rintro ⟨α, θ, η⟩ ⟨h1, h2, h3, h4⟩ h0
    rw [hf, sub_eq_zero] at h0
    obtain ⟨rfl, rfl, rfl⟩ := hZ α θ η h1 h2 h3 h4 h0
    rfl)
  refine ⟨m, hm, fun α θ η h1 h2 h3 h4 => ?_⟩
  have := hbd (α, θ, η) ⟨h1, h2, h3, h4⟩
  rw [hf] at this
  have hθ : θ ≤ ‖((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))‖ := by
    calc θ = ‖θ‖ := (Real.norm_of_nonneg h2).symm
      _ ≤ ‖((θ, η) : ℝ × (Fin q → ℝ))‖ := norm_fst_le ((θ, η) : ℝ × (Fin q → ℝ))
      _ ≤ _ := norm_snd_le ((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))
  exact (mul_le_mul_of_nonneg_left hθ hm.le).trans this

/-! ### The local structure at a point of the segment -/

variable {q d : ℕ}

/-- The local data at `v₀` given by (N2), on a ball inside `b_G`. -/
structure Loc (G : (Fin q → ℝ) → Fin d → ℝ) (bG : Set (Fin q → ℝ)) (e v₀ : Fin q → ℝ) where
  R : ℝ
  hR : 0 < R
  A₁ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ
  A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ
  φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ
  hball : Metric.ball v₀ R ⊆ bG
  h₁ : ∀ w ∈ Metric.ball v₀ R, 0 ≤ φ w → G w = A₁ w
  h₂ : ∀ w ∈ Metric.ball v₀ R, φ w ≤ 0 → G w = A₂ w
  hφ0 : φ v₀ = 0
  hce : φ.linear e ≠ 0

namespace Loc

variable {G : (Fin q → ℝ) → Fin d → ℝ} {bG : Set (Fin q → ℝ)} {e v₀ : Fin q → ℝ}
  (S : Loc G bG e v₀)

/-- Swap the sides. -/
def swap : Loc G bG e v₀ where
  R := S.R
  hR := S.hR
  A₁ := S.A₂
  A₂ := S.A₁
  φ := -S.φ
  hball := S.hball
  h₁ w hw h := S.h₂ w hw (by simpa using h)
  h₂ w hw h := S.h₁ w hw (by simpa using h)
  hφ0 := by simp [S.hφ0]
  hce := by simpa using S.hce

theorem φ_apply (x : Fin q → ℝ) : S.φ (v₀ + x) = S.φ.linear x := by
  rw [show v₀ + x = x +ᵥ v₀ from add_comm _ _, S.φ.map_vadd, S.hφ0, vadd_eq_add, add_zero]

omit S in
theorem A_apply (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (v₀ x : Fin q → ℝ) :
    A (v₀ + x) = A v₀ + A.linear x := by
  rw [show v₀ + x = x +ᵥ v₀ from add_comm _ _, A.map_vadd, vadd_eq_add, add_comm]

/-- Small multiples of a vector stay in the ball. -/
theorem eventually_mem_ball (x : Fin q → ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), v₀ + ε • x ∈ Metric.ball v₀ S.R := by
  have hc : Continuous fun ε : ℝ => v₀ + ε • x := by fun_prop
  have := hc.tendsto 0
  simp only [zero_smul, add_zero] at this
  exact this (Metric.ball_mem_nhds _ S.hR)

theorem exists_small (x : Fin q → ℝ) : ∃ ε : ℝ, 0 < ε ∧ v₀ + ε • x ∈ Metric.ball v₀ S.R := by
  obtain ⟨ε, hε, h⟩ := ((S.eventually_mem_ball x).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  exact ⟨ε, h, hε⟩

theorem v₀_mem : v₀ ∈ Metric.ball v₀ S.R := Metric.mem_ball_self S.hR

theorem A₁_v₀ : S.A₁ v₀ = G v₀ := (S.h₁ v₀ S.v₀_mem (by rw [S.hφ0])).symm

theorem A₂_v₀ : S.A₂ v₀ = G v₀ := (S.h₂ v₀ S.v₀_mem (by rw [S.hφ0])).symm

/-- The two linear parts agree on the wall. -/
theorem lin_eq_of_wall {x : Fin q → ℝ} (hx : S.φ.linear x = 0) : S.A₁.linear x = S.A₂.linear x := by
  obtain ⟨ε, hε, hm⟩ := S.exists_small x
  have hφ : S.φ (v₀ + ε • x) = 0 := by rw [S.φ_apply, map_smul, hx, smul_zero]
  have h := (S.h₁ _ hm hφ.ge).symm.trans (S.h₂ _ hm hφ.le)
  rw [A_apply, A_apply, S.A₁_v₀, S.A₂_v₀, map_smul, map_smul] at h
  exact smul_right_injective _ hε.ne' (add_left_cancel h)

/-- The unit transverse vector `t = e / φ(e)`. -/
def t : Fin q → ℝ := (S.φ.linear e)⁻¹ • e

theorem φ_t : S.φ.linear S.t = 1 := by
  rw [t, map_smul, smul_eq_mul, inv_mul_cancel₀ S.hce]

/-- The jump vector across the wall. -/
def n : Fin d → ℝ := S.A₁.linear S.t - S.A₂.linear S.t

theorem lin_sub (x : Fin q → ℝ) :
    S.A₁.linear x - S.A₂.linear x = S.φ.linear x • S.n := by
  have hw : S.φ.linear (x - S.φ.linear x • S.t) = 0 := by
    rw [map_sub, map_smul, S.φ_t, smul_eq_mul, mul_one, sub_self]
  have h := S.lin_eq_of_wall hw
  rw [map_sub, map_sub, map_smul, map_smul] at h
  rw [n, smul_sub]
  linear_combination (exp := 1) h

theorem swap_n : S.swap.n = S.n := by
  have h1 := S.swap.lin_sub S.t
  have h2 := S.lin_sub S.t
  have ht : S.swap.φ.linear S.t = -1 := by
    show (-S.φ).linear S.t = -1
    simp [S.φ_t]
  rw [ht] at h1
  rw [S.φ_t, one_smul] at h2
  have : S.swap.A₁.linear S.t - S.swap.A₂.linear S.t = -(S.A₁.linear S.t - S.A₂.linear S.t) := by
    show S.A₂.linear S.t - S.A₁.linear S.t = _
    abel
  rw [this, h2, neg_one_smul] at h1
  exact (neg_inj.1 h1).symm

/-- Two small multiples at once. -/
theorem exists_small₂ (x y : Fin q → ℝ) : ∃ ε : ℝ, 0 < ε ∧ v₀ + ε • x ∈ Metric.ball v₀ S.R ∧
    v₀ + ε • y ∈ Metric.ball v₀ S.R := by
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((S.eventually_mem_ball x).and (S.eventually_mem_ball y)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  exact ⟨ε, hε, h1, h2⟩

/-- The linear part of the `φ ≥ 0` piece is injective. -/
theorem inj₁ (hinj : InjOn G bG) : Function.Injective S.A₁.linear := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  set y := (1 + |S.φ.linear x|)⁻¹ • x
  have hpos : 0 < 1 + |S.φ.linear x| := by positivity
  have hφy : 0 ≤ S.φ.linear (S.t + y) := by
    rw [map_add, S.φ_t, map_smul, smul_eq_mul]
    have : |(1 + |S.φ.linear x|)⁻¹ * S.φ.linear x| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]; linarith
    linarith [neg_abs_le ((1 + |S.φ.linear x|)⁻¹ * S.φ.linear x)]
  obtain ⟨ε, hε, hm1, hm2⟩ := S.exists_small₂ S.t (S.t + y)
  have hφ1 : 0 ≤ S.φ (v₀ + ε • S.t) := by
    rw [S.φ_apply, map_smul, S.φ_t]; simp [hε.le]
  have hφ2 : 0 ≤ S.φ (v₀ + ε • (S.t + y)) := by
    rw [S.φ_apply, map_smul, smul_eq_mul]; exact mul_nonneg hε.le hφy
  have hLy : S.A₁.linear y = 0 := by rw [map_smul, hx, smul_zero]
  have hG : G (v₀ + ε • S.t) = G (v₀ + ε • (S.t + y)) := by
    rw [S.h₁ _ hm1 hφ1, S.h₁ _ hm2 hφ2, A_apply, A_apply, map_smul, map_smul, map_add, hLy,
      add_zero]
  have := hinj (S.hball hm1) (S.hball hm2) hG
  rw [add_right_inj, smul_right_inj hε.ne', left_eq_add] at this
  exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hpos.ne')

theorem inj₂ (hinj : InjOn G bG) : Function.Injective S.A₂.linear := S.swap.inj₁ hinj

/-- The apex is off the affine hull of the `φ ≥ 0` piece. -/
theorem not_mem_range₁ {c : Fin d → ℝ}
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ bG → EqOn G A U → c ∉ Set.range A) :
    c - G v₀ ∉ LinearMap.range S.A₁.linear := by
  rintro ⟨x, hx⟩
  set U := Metric.ball v₀ S.R ∩ {w | 0 < S.φ w}
  have hU : IsOpen U := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional S.φ))
  obtain ⟨ε, hε, hm⟩ := S.exists_small S.t
  have hne : U.Nonempty := ⟨_, hm, by
    show 0 < S.φ (v₀ + ε • S.t); rw [S.φ_apply, map_smul, S.φ_t]; simpa using hε⟩
  refine hB S.A₁ U hU hne (fun w hw => S.hball hw.1) (fun w hw => S.h₁ w hw.1 (le_of_lt hw.2))
    ⟨v₀ + x, ?_⟩
  rw [A_apply, hx, S.A₁_v₀, add_sub_cancel]

theorem not_mem_range₂ {c : Fin d → ℝ}
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ bG → EqOn G A U → c ∉ Set.range A) :
    c - G v₀ ∉ LinearMap.range S.A₂.linear := S.swap.not_mem_range₁ hB

omit S in
theorem lineMap_eq {vX vY : Fin q → ℝ} {s₀ : ℝ} (hv₀ : v₀ = AffineMap.lineMap vX vY s₀)
    (he : e = vY - vX) (σ : ℝ) : AffineMap.lineMap vX vY (s₀ + σ) = v₀ + σ • e := by
  rw [hv₀, he, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
  module

/-- **The two-sided bound** (base on `φ ≥ 0`, target on `φ ≤ 0`): no fold by injectivity, no
shadow by H′. -/
theorem side_bound (hinj : InjOn G bG) {vX vY : Fin q → ℝ} {c : Fin d → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hv₀ : v₀ = AffineMap.lineMap vX vY s₀) (he : e = vY - vX)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      G (AffineMap.lineMap vX vY s) + r • (c - G (AffineMap.lineMap vX vY s)) ∉ G '' bG) :
    ∃ κ > 0, ∀ (α θ : ℝ) (η : Fin q → ℝ), 0 ≤ α → 0 ≤ θ → S.φ.linear η + α ≤ 0 →
      ((∃ σ₁ : ℝ, 0 < σ₁ * S.φ.linear e ∧ s₀ + σ₁ ∈ Icc (0 : ℝ) 1) ∨ α = 0) →
      κ * θ ≤ ‖α • S.n + θ • (c - G v₀) - S.A₂.linear η‖ := by
  set ce := S.φ.linear e
  refine model_bound S.A₂.linear S.φ.linear S.n (c - G v₀) _ ?_
  intro α θ η hα hθ hψ hR heq
  rcases eq_or_lt_of_le hθ with hθ0 | hθpos
  · -- `θ = 0`: no fold
    subst hθ0
    rw [zero_smul, add_zero] at heq
    by_cases hα0 : α = 0
    · subst hα0
      rw [zero_smul] at heq
      exact ⟨rfl, rfl, S.inj₂ hinj (by rw [← heq, map_zero])⟩
    exfalso
    have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    obtain ⟨ε, hε, hm1, hm2⟩ := S.exists_small₂ (α • S.t) (α • S.t + η)
    have hφ1 : S.φ (v₀ + ε • (α • S.t)) = ε * α := by
      rw [S.φ_apply, map_smul, map_smul, S.φ_t]; simp
    have hφ2 : S.φ (v₀ + ε • (α • S.t + η)) = ε * (α + S.φ.linear η) := by
      rw [S.φ_apply, map_smul, map_add, map_smul, S.φ_t]; simp
    have hG : G (v₀ + ε • (α • S.t)) = G (v₀ + ε • (α • S.t + η)) := by
      rw [S.h₁ _ hm1 (by rw [hφ1]; positivity),
        S.h₂ _ hm2 (by rw [hφ2]; exact mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith)),
        A_apply, A_apply, S.A₁_v₀, S.A₂_v₀]
      congr 1
      have h1 := S.lin_sub (α • S.t)
      have hφα : S.φ.linear (α • S.t) = α := by rw [map_smul, S.φ_t, smul_eq_mul, mul_one]
      rw [hφα, heq, sub_eq_iff_eq_add] at h1
      rw [map_smul S.A₁.linear ε, map_smul S.A₂.linear ε, map_add, h1, add_comm]
    have := congrArg S.φ (hinj (S.hball hm1) (S.hball hm2) hG)
    rw [hφ1, hφ2] at this
    nlinarith
  · -- `θ > 0`: no shadow, by H′
    exfalso
    obtain ⟨σ₁, hσ₁, hσ₁'⟩ : ∃ σ₁ : ℝ, 0 < σ₁ * ce ∧ (α = 0 ∨ s₀ + σ₁ ∈ Icc (0 : ℝ) 1) := by
      rcases hR with ⟨σ₁, h1, h2⟩ | h
      · exact ⟨σ₁, h1, Or.inr h2⟩
      · exact ⟨ce⁻¹, by rw [inv_mul_cancel₀ S.hce]; norm_num, Or.inl h⟩
    set lam : ℝ → ℝ := fun r => r * α / (θ * (1 - r) * (σ₁ * ce))
    set ξ : ℝ → Fin q → ℝ := fun r => (1 - r) • ((lam r * σ₁) • e) + (r / θ) • η
    have hlam : ContinuousAt lam 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hθpos.ne', hσ₁.ne'])
    have hlam0 : lam 0 = 0 := by simp [lam]
    have hc1 : ContinuousAt (fun r => v₀ + (lam r * σ₁) • e) 0 := by fun_prop
    have hc2 : ContinuousAt (fun r => v₀ + ξ r) 0 := by
      show ContinuousAt (fun r => v₀ + ((1 - r) • ((lam r * σ₁) • e) + (r / θ) • η)) 0
      fun_prop
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), lam r < 1 ∧ r < 1 ∧
        v₀ + (lam r * σ₁) • e ∈ Metric.ball v₀ S.R ∧ v₀ + ξ r ∈ Metric.ball v₀ S.R := by
      refine (hlam.eventually (gt_mem_nhds (by rw [hlam0]; norm_num))).and
        ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).and
        ((hc1.eventually (Metric.isOpen_ball.mem_nhds ?_)).and
          (hc2.eventually (Metric.isOpen_ball.mem_nhds ?_))))
      · simp [hlam0, S.hR]
      · simp [ξ, hlam0, S.hR]
    obtain ⟨r, ⟨hl1, hr1, hb1, hb2⟩, hr0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    have hr0 : 0 < r := hr0
    have h1r : 0 < 1 - r := by linarith
    have hlampos : 0 ≤ lam r := div_nonneg (mul_nonneg hr0.le hα) (by positivity)
    set k := lam r * σ₁
    have hkce : (1 - r) * (k * ce) = r / θ * α := by
      have hσ₁0 : σ₁ ≠ 0 := by rintro rfl; simp at hσ₁
      have hce0 : ce ≠ 0 := by rintro h; rw [h, mul_zero] at hσ₁; exact lt_irrefl _ hσ₁
      simp only [k, lam]
      field_simp
    -- the base point is admissible
    have hs : s₀ + k ∈ Icc (0 : ℝ) 1 := by
      rcases hσ₁' with hα0 | hreal
      · have : k = 0 := by simp [k, lam, hα0]
        rw [this, add_zero]; exact hs₀
      · constructor <;> nlinarith [hs₀.1, hs₀.2, hreal.1, hreal.2, mul_nonneg hlampos hs₀.1]
    have hbase : G (AffineMap.lineMap vX vY (s₀ + k)) = G v₀ + S.A₁.linear (k • e) := by
      rw [lineMap_eq hv₀ he, S.h₁ _ hb1 ?_, A_apply, S.A₁_v₀]
      rw [S.φ_apply, map_smul, smul_eq_mul]
      have : 0 ≤ k * ce := by
        simp only [k]; rw [mul_assoc]; exact mul_nonneg hlampos hσ₁.le
      exact this
    have hφξ : S.φ (v₀ + ξ r) ≤ 0 := by
      have hlin : S.φ.linear (ξ r) = (1 - r) * (k * ce) + r / θ * S.φ.linear η := by
        simp only [ξ, k, ce, map_add, map_smul, smul_eq_mul]
      rw [S.φ_apply, hlin, hkce, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr0.le hθpos.le) (by linarith)
    refine hH (s₀ + k) hs r ⟨hr0, hr1.le⟩ ⟨v₀ + ξ r, S.hball hb2, ?_⟩
    rw [S.h₂ _ hb2 hφξ, A_apply, S.A₂_v₀, hbase]
    have hsplit : S.A₁.linear (k • e) = S.A₂.linear (k • e) + (k * ce) • S.n := by
      have := S.lin_sub (k • e)
      rw [show S.φ.linear (k • e) = k * ce by rw [map_smul, smul_eq_mul]] at this
      rw [← this]; abel
    have hξ : S.A₂.linear (ξ r) = (1 - r) • S.A₂.linear (k • e) + (r / θ) • (α • S.n + θ • (c - G v₀)) := by
      simp only [ξ, map_add, map_smul]
      rw [heq]
    rw [hξ, hsplit, smul_add, smul_smul, smul_smul, ← hkce,
      div_mul_cancel₀ r hθpos.ne']
    module

/-- **Same piece.** -/
theorem same_bound₁ (hinj : InjOn G bG) {c : Fin d → ℝ}
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ bG → EqOn G A U → c ∉ Set.range A) :
    ∃ κ > 0, ∀ (σ θ : ℝ) (ξ : Fin q → ℝ), 0 ≤ θ →
      κ * θ ≤ ‖(1 - θ) • S.A₁.linear (σ • e) + θ • (c - G v₀) - S.A₁.linear ξ‖ := by
  obtain ⟨κ, hκ, h⟩ := model_bound S.A₁.linear 0 0 (c - G v₀) False (by
    intro α θ η _ hθ _ hR heq
    have hα : α = 0 := hR.resolve_left id
    subst hα
    rw [zero_smul, zero_add] at heq
    rcases eq_or_lt_of_le hθ with rfl | hθpos
    · rw [zero_smul] at heq
      exact ⟨rfl, rfl, S.inj₁ hinj (by rw [← heq, map_zero])⟩
    · exfalso
      refine S.not_mem_range₁ hB ⟨θ⁻¹ • η, ?_⟩
      rw [map_smul, ← heq, smul_smul, inv_mul_cancel₀ hθpos.ne', one_smul])
  refine ⟨κ, hκ, fun σ θ ξ hθ => ?_⟩
  have := h 0 θ (ξ - (1 - θ) • σ • e) le_rfl hθ (by simp) (Or.inr rfl)
  convert this using 2
  rw [zero_smul, zero_add, map_sub, map_smul, map_smul, map_smul]
  module

/-- **Two pieces, in the form used along the segment.** -/
theorem pair_bound (hinj : InjOn G bG) {vX vY : Fin q → ℝ} {c : Fin d → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hv₀ : v₀ = AffineMap.lineMap vX vY s₀) (he : e = vY - vX)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      G (AffineMap.lineMap vX vY s) + r • (c - G (AffineMap.lineMap vX vY s)) ∉ G '' bG) :
    ∃ κ > 0, ∀ (σ θ : ℝ) (ξ : Fin q → ℝ), 0 ≤ σ * S.φ.linear e → s₀ + σ ∈ Icc (0 : ℝ) 1 →
      θ ∈ Icc (0 : ℝ) 1 → S.φ.linear ξ ≤ 0 →
      κ * θ ≤ ‖(1 - θ) • S.A₁.linear (σ • e) + θ • (c - G v₀) - S.A₂.linear ξ‖ := by
  obtain ⟨κ, hκ, h⟩ := S.side_bound hinj hs₀ hv₀ he hH
  refine ⟨κ, hκ, fun σ θ ξ hσ hs hθ hξ => ?_⟩
  set α := (1 - θ) * (σ * S.φ.linear e)
  have hα : 0 ≤ α := mul_nonneg (by linarith [hθ.2]) hσ
  have hR : (∃ σ₁ : ℝ, 0 < σ₁ * S.φ.linear e ∧ s₀ + σ₁ ∈ Icc (0 : ℝ) 1) ∨ α = 0 := by
    by_cases h0 : α = 0
    · exact Or.inr h0
    · refine Or.inl ⟨σ, lt_of_le_of_ne hσ ?_, hs⟩
      intro h'; exact h0 (by simp only [α, ← h', mul_zero])
  have := h α θ (ξ - (1 - θ) • σ • e) hα hθ.1 (by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp only [α]; linarith) hR
  convert this using 2
  have hs := S.lin_sub (σ • e)
  rw [show S.φ.linear (σ • e) = σ * S.φ.linear e by rw [map_smul, smul_eq_mul]] at hs
  rw [map_sub, map_smul (S.A₂.linear) (1 - θ), sub_eq_iff_eq_add.1 hs]
  simp only [α, smul_add, smul_smul]
  module

omit S in
theorem dist_form (o a b c : Fin d → ℝ) (θ : ℝ) :
    dist (o + a + θ • (c - (o + a))) (o + b) = ‖(1 - θ) • a + θ • (c - o) - b‖ := by
  rw [dist_eq_norm]; congr 1; module

include S in
/-- **The local bound at a point of the segment.** -/
theorem local_bound (hinj : InjOn G bG) (hGc : ContinuousOn G bG) {vX vY : Fin q → ℝ}
    {c : Fin d → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hv₀ : v₀ = AffineMap.lineMap vX vY s₀)
    (he : e = vY - vX) (hbG : IsCompact bG)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      G (AffineMap.lineMap vX vY s) + r • (c - G (AffineMap.lineMap vX vY s)) ∉ G '' bG)
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ bG → EqOn G A U → c ∉ Set.range A) :
    ∃ ε > 0, ∃ θ₀ > 0, ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < ε → ∀ θ ∈ Icc (0 : ℝ) θ₀,
      ∀ y ∈ G '' bG, κ * θ ≤
        dist (G (AffineMap.lineMap vX vY s) + θ • (c - G (AffineMap.lineMap vX vY s))) y := by
  obtain ⟨κ₁, hκ₁, h₁₁⟩ := S.same_bound₁ hinj hB
  obtain ⟨κ₂, hκ₂, h₂₂⟩ := S.swap.same_bound₁ hinj hB
  obtain ⟨κ₃, hκ₃, h₁₂⟩ := S.pair_bound hinj hs₀ hv₀ he hH
  obtain ⟨κ₄, hκ₄, h₂₁⟩ := S.swap.pair_bound hinj hs₀ hv₀ he hH
  -- localisation: points of `K` near `G v₀` come from the ball
  have hv₀b : v₀ ∈ bG := S.hball S.v₀_mem
  obtain ⟨ρ, hρ, hloc⟩ : ∃ ρ > 0, ∀ u ∈ bG \ Metric.ball v₀ S.R, ∀ z ∈ ({G v₀} : Set _),
      ρ ≤ dist (G u) z := by
    have hc : IsCompact (G '' (bG \ Metric.ball v₀ S.R)) :=
      (hbG.diff Metric.isOpen_ball).image_of_continuousOn (hGc.mono sdiff_subset)
    obtain ⟨ρ, hρ, h⟩ := exists_pos_dist_of_disjoint hc isClosed_singleton (by
      rw [Set.disjoint_singleton_right]
      rintro ⟨u, hu, hGu⟩
      exact hu.2 (hinj hu.1 hv₀b hGu ▸ S.v₀_mem))
    exact ⟨ρ, hρ, fun u hu z hz => h _ ⟨u, hu, rfl⟩ z hz⟩
  -- continuity along the segment
  have hcontG : ContinuousAt G v₀ := hGc.continuousAt (S.hball.trans le_rfl |>
    fun h => Filter.mem_of_superset (Metric.ball_mem_nhds v₀ S.hR) h)
  have hcl : ContinuousAt (fun σ : ℝ => v₀ + σ • e) 0 := by fun_prop
  have hcG : ContinuousAt (fun σ : ℝ => G (v₀ + σ • e)) 0 := by
    exact ContinuousAt.comp (f := fun σ : ℝ => v₀ + σ • e) (by simpa using hcontG) hcl
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.continuousAt_iff.1 hcG (ρ / 4) (by positivity)
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.continuousAt_iff.1 hcl S.R S.hR
  set M := ‖c - G v₀‖ + ρ / 4 + 1
  have hM : 0 < M := by positivity
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min 1 (ρ / (4 * M)), lt_min one_pos (by positivity),
    min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2), lt_min (lt_min (lt_min hκ₁ hκ₂) (lt_min hκ₃ hκ₄))
      (by positivity), ?_⟩
  intro s hs hss θ hθ y hy
  have hθ1 : θ ≤ 1 := hθ.2.trans (min_le_left _ _)
  have hθM : θ * M ≤ ρ / 4 := by
    have := hθ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set σ := s - s₀
  have hsσ : s = s₀ + σ := by ring
  have hlm : AffineMap.lineMap vX vY s = v₀ + σ • e := by rw [hsσ, lineMap_eq hv₀ he]
  rw [hlm]
  have hσ0 : dist σ 0 < min ε₁ ε₂ := by rw [Real.dist_eq, sub_zero]; exact hss
  have hball : v₀ + σ • e ∈ Metric.ball v₀ S.R := by
    have := hε₂' (hσ0.trans_le (min_le_right _ _)); simpa using this
  have hGnear : dist (G (v₀ + σ • e)) (G v₀) < ρ / 4 := by
    have := hε₁' (hσ0.trans_le (min_le_left _ _)); simpa using this
  set Gb := G (v₀ + σ • e)
  have hPnear : dist (Gb + θ • (c - Gb)) (G v₀) < ρ / 2 := by
    have h1 : ‖c - Gb‖ ≤ ‖c - G v₀‖ + ρ / 4 := by
      calc ‖c - Gb‖ = ‖(c - G v₀) + (G v₀ - Gb)‖ := by congr 1; abel
        _ ≤ ‖c - G v₀‖ + ‖G v₀ - Gb‖ := norm_add_le _ _
        _ ≤ _ := by
          have := hGnear; rw [dist_eq_norm'] at this; linarith
    calc dist (Gb + θ • (c - Gb)) (G v₀) ≤ dist Gb (G v₀) + ‖θ • (c - Gb)‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖Gb + θ • (c - Gb) - G v₀‖ = ‖(Gb - G v₀) + θ • (c - Gb)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < ρ / 4 + θ * (‖c - G v₀‖ + ρ / 4) := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1]
          exact add_lt_add_of_lt_of_le hGnear (mul_le_mul_of_nonneg_left h1 hθ.1)
      _ ≤ ρ / 2 := by
          have : θ * (‖c - G v₀‖ + ρ / 4) ≤ ρ / 4 :=
            le_trans (mul_le_mul_of_nonneg_left (by simp only [M]; linarith) hθ.1) hθM
          linarith
  obtain ⟨u, hu, rfl⟩ := hy
  by_cases hfar : u ∈ Metric.ball v₀ S.R
  swap
  · -- far from `G v₀`
    have h1 := hloc u ⟨hu, hfar⟩ (G v₀) rfl
    have h2 := dist_triangle (G u) (Gb + θ • (c - Gb)) (G v₀)
    have h3 : dist (G u) (Gb + θ • (c - Gb)) = dist (Gb + θ • (c - Gb)) (G u) := dist_comm _ _
    calc min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2) * θ ≤ ρ / 2 * 1 :=
          mul_le_mul (min_le_right _ _) hθ1 hθ.1 (by positivity)
      _ ≤ _ := by linarith
  set ξ := u - v₀
  have hu' : u = v₀ + ξ := by simp [ξ]
  have hκ : min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2) * θ ≤ κ₁ * θ ∧
      min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2) * θ ≤ κ₂ * θ ∧
      min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2) * θ ≤ κ₃ * θ ∧
      min (min (min κ₁ κ₂) (min κ₃ κ₄)) (ρ / 2) * θ ≤ κ₄ * θ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hθ.1 <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  have hφu : S.φ u = S.φ.linear ξ := by rw [hu', S.φ_apply]
  by_cases hb : 0 ≤ σ * S.φ.linear e
  · have hGb : Gb = G v₀ + S.A₁.linear (σ • e) := by
      simp only [Gb]
      rw [S.h₁ _ hball (by rw [S.φ_apply, map_smul, smul_eq_mul]; exact hb), A_apply, S.A₁_v₀]
    rw [hGb]
    by_cases ht : 0 ≤ S.φ.linear ξ
    · rw [S.h₁ u hfar (by rw [hφu]; exact ht), hu', A_apply, S.A₁_v₀, dist_form]
      exact hκ.1.trans (h₁₁ σ θ ξ hθ.1)
    · rw [S.h₂ u hfar (by rw [hφu]; linarith), hu', A_apply, S.A₂_v₀, dist_form]
      exact hκ.2.2.1.trans (h₁₂ σ θ ξ hb (hsσ ▸ hs) ⟨hθ.1, hθ1⟩ (by linarith))
  · have hb' : σ * S.φ.linear e ≤ 0 := by linarith
    have hGb : Gb = G v₀ + S.A₂.linear (σ • e) := by
      simp only [Gb]
      rw [S.h₂ _ hball (by rw [S.φ_apply, map_smul, smul_eq_mul]; exact hb'), A_apply, S.A₂_v₀]
    rw [hGb]
    by_cases ht : 0 ≤ S.φ.linear ξ
    · rw [S.h₁ u hfar (by rw [hφu]; exact ht), hu', A_apply, S.A₁_v₀, dist_form]
      refine hκ.2.2.2.trans (h₂₁ σ θ ξ ?_ (hsσ ▸ hs) ⟨hθ.1, hθ1⟩ ?_)
      · show 0 ≤ σ * (-S.φ).linear e
        simp only [AffineMap.neg_linear, LinearMap.neg_apply]; linarith
      · show (-S.φ).linear ξ ≤ 0
        simp only [AffineMap.neg_linear, LinearMap.neg_apply]; linarith
    · rw [S.h₂ u hfar (by rw [hφu]; linarith), hu', A_apply, S.A₂_v₀, dist_form]
      exact hκ.2.1.trans (h₂₂ σ θ ξ hθ.1)

end Loc

/-- **Linear clearance along `λ_G`** (`q = d − 2`, from H′, (B), (N2)). -/
theorem exists_clearance {G : (Fin q → ℝ) → Fin d → ℝ} {bG : Set (Fin q → ℝ)}
    {vX vY : Fin q → ℝ} {c : Fin d → ℝ} (hbG : IsCompact bG) (hGc : ContinuousOn G bG)
    (hinj : InjOn G bG) (hnb : ∀ s ∈ Icc (0 : ℝ) 1, bG ∈ 𝓝 (AffineMap.lineMap vX vY s))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      G (AffineMap.lineMap vX vY s) + r • (c - G (AffineMap.lineMap vX vY s)) ∉ G '' bG)
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ bG → EqOn G A U → c ∉ Set.range A)
    (hN2 : ∀ v ∈ segment ℝ vX vY, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
      (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (vY - vX) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)) :
    ∃ κ₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ G '' bG, κ₀ * θ ≤
      dist (G (AffineMap.lineMap vX vY s) + θ • (c - G (AffineMap.lineMap vX vY s))) y := by
  -- the local data
  have hloc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∃ θ₀ > 0, ∃ κ > 0, ∀ s ∈ Icc (0 : ℝ) 1,
      |s - s₀| < ε → ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ y ∈ G '' bG, κ * θ ≤
        dist (G (AffineMap.lineMap vX vY s) + θ • (c - G (AffineMap.lineMap vX vY s))) y := by
    intro s₀ hs₀
    have hseg : AffineMap.lineMap vX vY s₀ ∈ segment ℝ vX vY := by
      rw [segment_eq_image_lineMap]; exact ⟨s₀, hs₀, rfl⟩
    obtain ⟨U, hU, A₁, A₂, φ, hce, hφ0, h₁, h₂⟩ := hN2 _ hseg
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hnb s₀ hs₀))
    let S : Loc G bG (vY - vX) (AffineMap.lineMap vX vY s₀) :=
      { R := R, hR := hR, A₁ := A₁, A₂ := A₂, φ := φ
        hball := fun w hw => (hRU hw).2
        h₁ := fun w hw h => h₁ w (hRU hw).1 h
        h₂ := fun w hw h => h₂ w (hRU hw).1 h
        hφ0 := hφ0, hce := hce }
    exact S.local_bound hinj hGc hs₀ rfl rfl hbG hH hB
  -- compactness
  set lam : ℝ → Fin d → ℝ := fun s => G (AffineMap.lineMap vX vY s)
  have hlamc : ContinuousOn lam (Icc 0 1) :=
    hGc.comp (AffineMap.continuous_of_finiteDimensional (AffineMap.lineMap vX vY : ℝ →ᵃ[ℝ] _)).continuousOn
      (fun s hs => mem_of_mem_nhds (hnb s hs))
  set F : ℝ × ℝ × (Fin d → ℝ) → ℝ := fun x => dist (lam x.1 + x.2.1 • (c - lam x.1)) x.2.2
  have hKc : IsCompact (G '' bG) := hbG.image_of_continuousOn hGc
  set T := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (G '' bG)
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod hKc)
  have hFc : ContinuousOn F T := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ × (Fin d → ℝ) => lam x.1) T :=
      hlamc.comp continuous_fst.continuousOn (fun x hx => hx.1)
    exact continuous_dist.comp_continuousOn (ContinuousOn.prodMk
      (h1.add ((continuous_fst.comp continuous_snd).continuousOn.smul (continuousOn_const.sub h1)))
      (continuous_snd.comp continuous_snd).continuousOn)
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ x ∈ T, F x < x.2.1 / (n + 1) := by
    intro n
    obtain ⟨s, hs, θ, hθ, y, hy, h⟩ := hcon (1 / (n + 1)) (by positivity)
    exact ⟨(s, θ, y), ⟨hs, hθ, hy⟩, by simp only [F, lam]; rw [div_eq_mul_one_div, mul_comm]; exact h⟩
  choose x hxT hxF using hseq
  obtain ⟨a, haT, ψ, hψ, hlim⟩ := hT.tendsto_subseq hxT
  have hθlim : Tendsto (fun n => (x (ψ n)).2.1) atTop (𝓝 a.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto a).comp hlim
  have hpos : ∀ n, 0 < (x n).2.1 := fun n =>
    (div_pos_iff_of_pos_right (by positivity)).1 (lt_of_le_of_lt dist_nonneg (hxF n))
  rcases eq_or_lt_of_le haT.2.1.1 with hθ0 | hθpos
  · -- `θ → 0`: contradict the local bound at the limit
    obtain ⟨ε, hε, θ₀, hθ₀, κ, hκ, hb⟩ := hloc a.1 haT.1
    have hslim : Tendsto (fun n => (x (ψ n)).1) atTop (𝓝 a.1) :=
      (continuous_fst.tendsto a).comp hlim
    have ev1 : ∀ᶠ n in atTop, |(x (ψ n)).1 - a.1| < ε := by
      have := (Metric.tendsto_nhds.1 hslim) ε hε
      filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
    have ev2 : ∀ᶠ n in atTop, (x (ψ n)).2.1 < θ₀ := by
      rw [← hθ0] at hθlim; exact hθlim.eventually (gt_mem_nhds hθ₀)
    have ev3 : ∀ᶠ n in atTop, (1 : ℝ) / ((ψ n : ℝ) + 1) < κ := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (h1.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hκ)
    obtain ⟨n, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
    have hxn := hxT (ψ n)
    have := hb _ hxn.1 h1 _ ⟨hxn.2.1.1, h2.le⟩ _ hxn.2.2
    have h4 := hxF (ψ n)
    have h5 := hpos (ψ n)
    have h6 : (x (ψ n)).2.1 / ((ψ n : ℝ) + 1) < κ * (x (ψ n)).2.1 := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_lt_mul_of_pos_right h3 h5
    simp only [F, lam] at h4
    linarith
  · -- `θ → θ* > 0`: the limit point lies in `K`, against H′
    have hFlim : Tendsto (fun n => F (x (ψ n))) atTop (𝓝 (F a)) :=
      (hFc a haT).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hxT _⟩)
    have hup : Tendsto (fun n => (x (ψ n)).2.1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := hθlim.mul (h1.comp hψ.tendsto_atTop)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]; ring
    have hFa : F a ≤ 0 := le_of_tendsto_of_tendsto hFlim hup
      (Eventually.of_forall fun n => (hxF (ψ n)).le)
    have hFa0 : F a = 0 := le_antisymm hFa dist_nonneg
    simp only [F, dist_eq_zero] at hFa0
    exact hH a.1 haT.1 a.2.1 ⟨hθpos, haT.2.1.2⟩ (hFa0 ▸ haT.2.2)

/-- **The cone over the polygons, assembled.** The base `S` of the cone splits into `B₁`, made of
points of `A` (`⊆ Λ`, off `K`) or of the original cone off the circle (compact), and `B₂`, made of
pushed points `x + θ (c − x) + e` over `Λ'` with `‖e‖ ≤ κ₀ θ − m`, where the segments from `Λ'`
toward `c` clear `K` linearly. Then `coneOver c S` is at positive distance from `K`. -/
theorem exists_dist_coneOver_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E)
    {Λ Λ' A K S B₁ B₂ : Set E} {κ₀ m : ℝ} (hκ₀ : 0 ≤ κ₀) (hm : 0 < m)
    (hH : ∀ x ∈ Λ, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (c - x) ∉ K) (hAΛ : A ⊆ Λ) (hAK : Disjoint A K)
    (hB₁ : B₁ ⊆ A ∪ {y | ∃ x ∈ Λ, ∃ r ∈ Ioc (0 : ℝ) 1, y = x + r • (c - x)})
    (hB₁c : IsCompact B₁) (hK : IsCompact K)
    (hLC : ∀ x ∈ Λ', ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, κ₀ * θ ≤ dist (x + θ • (c - x)) y)
    (hB₂ : ∀ p ∈ B₂, ∃ x ∈ Λ', ∃ θ ∈ Icc (0 : ℝ) 1, ∃ e : E, ‖e‖ ≤ κ₀ * θ - m ∧
      p = x + θ • (c - x) + e)
    (hS : S ⊆ B₁ ∪ B₂) : ∃ δ > 0, ∀ y ∈ coneOver c S, ∀ v ∈ K, δ ≤ dist y v := by
  have hlm : ∀ x : E, ∀ t : ℝ, AffineMap.lineMap c x t = x + (1 - t) • (c - x) := fun x t => by
    rw [AffineMap.lineMap_apply_module']; module
  have hH' : ∀ x ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c x t ∉ K := by
    intro x hx t ht
    rw [hlm]; exact hH x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_dist_coneOver c hH' hAΛ hAK (by
    intro y hy
    rcases hB₁ hy with h | ⟨x, hx, r, hr, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, hx, 1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      rw [hlm, sub_sub_cancel]) hB₁c hK
  have h₂ := coneOver_dist_of_clearance c hκ₀ hLC hB₂
  refine ⟨min δ₁ m, lt_min hδ₁ hm, ?_⟩
  rintro y ⟨p, hp, t, ht, rfl⟩ v hv
  rcases hS hp with hp1 | hp2
  · exact (min_le_left _ _).trans (h₁ _ ⟨p, hp1, t, ht, rfl⟩ v hv)
  · exact (min_le_right _ _).trans (h₂ _ ⟨p, hp2, t, ht, rfl⟩ v hv)

/-- **Linear clearance from the hypotheses of `SurgeryCone`** (`q = d − 2` part): `G` PL on the
cube and injective on `b_G`, `v_X, v_Y` interior, the cone in `{h < 0}`, H′, (B), (N2). -/
theorem exists_clearance_of_surgeryCone {p : ℕ} {h : (Fin d → ℝ) → ℝ}
    {F : (Fin p → ℝ) → Fin d → ℝ} {G : (Fin q → ℝ) → Fin d → ℝ} {uX uY : Fin p → ℝ}
    {vX vY : Fin q → ℝ} {c : Fin d → ℝ}
    (hhpl : TauCeti.IsPiecewiseAffineOn h univ)
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q))
    (hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0})
    (hvX : vX ∈ interior (unitCube q)) (hvY : vY ∈ interior (unitCube q))
    (hcone : coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0})
    (hH : ∀ x ∈ F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY, ∀ r ∈ Ioc (0 : ℝ) 1,
      x + r • (c - x) ∉ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0})
    (hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
      U ⊆ unitCube q → EqOn G A U → c ∉ Set.range A)
    (hN2 : ∀ v ∈ segment ℝ vX vY, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
      (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (vY - vX) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)) :
    ∃ κ₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}, κ₀ * θ ≤
      dist (G (AffineMap.lineMap vX vY s) + θ • (c - G (AffineMap.lineMap vX vY s))) y := by
  set bG := {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  have hGc : ContinuousOn G (unitCube q) := hGpl.continuousOn
  have hhc : Continuous h := continuousOn_univ.1 hhpl.continuousOn
  have hbG : IsCompact bG := (isCompact_unitCube q).of_isClosed_subset
    ((hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed (isCompact_unitCube q).isClosed
      isClosed_Iic) fun u hu => hu.1
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap vX vY s ∈ segment ℝ vX vY := fun s hs => by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap vX vY s ∈ interior (unitCube q) :=
    fun s hs => (convex_unitCube q).interior.segment_subset hvX hvY (hseg s hs)
  have hnb : ∀ s ∈ Icc (0 : ℝ) 1, bG ∈ 𝓝 (AffineMap.lineMap vX vY s) := by
    intro s hs
    have hi := hint s hs
    have hneg : h (G (AffineMap.lineMap vX vY s)) < 0 :=
      hcone (subset_coneOver _ _ (Or.inr ⟨_, hseg s hs, rfl⟩))
    have hca : ContinuousAt (fun v => h (G v)) (AffineMap.lineMap vX vY s) :=
      hhc.continuousAt.comp (hGc.continuousAt (mem_interior_iff_mem_nhds.1 hi))
    filter_upwards [mem_interior_iff_mem_nhds.1 hi, hca.eventually (gt_mem_nhds hneg)] with v h1 h2
    exact ⟨h1, h2.le⟩
  refine exists_clearance hbG (hGc.mono fun v hv => hv.1) hGinj hnb ?_
    (fun A U hU hne hUb hEq => hB A U hU hne (hUb.trans fun v hv => hv.1) hEq) hN2
  intro s hs r hr
  exact hH _ (Or.inr ⟨_, hseg s hs, rfl⟩) r hr

/-! ### Near the ends: the wedge between `λ_G` and `λ_F` -/

/-- **Wedge clearance at an end `Z`.** Near `Z`, `K` lies in the sheet `Z + range L` and contains
it; the points `Z + τ a` (`λ_F`) see the apex past `K` (H′); and `λ_G` (`Z + σ L eG`) clears `K`
linearly. Then the wedge points `x = Z + σ L eG + τ a` clear `K` linearly in `θ + τ`. -/
theorem wedge_clearance {K : Set (Fin d → ℝ)} {Z c a : Fin d → ℝ}
    {L : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ} {eG : Fin q → ℝ} {ρ ρ' κ₀ σ₁ τ₁ : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hκ₀ : 0 < κ₀) (hσ₁ : 0 < σ₁) (hτ₁ : 0 < τ₁)
    (hLinj : Function.Injective L) (ha : a ∉ LinearMap.range L)
    (hK : ∀ y ∈ K, dist y Z < ρ → y - Z ∈ LinearMap.range L)
    (hKZ : ∀ ξ : Fin q → ℝ, ‖ξ‖ < ρ' → Z + L ξ ∈ K)
    (hF : ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ r ∈ Ioc (0 : ℝ) 1, Z + τ • a + r • (c - (Z + τ • a)) ∉ K)
    (hLC : ∀ σ ∈ Icc (0 : ℝ) σ₁, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      κ₀ * θ ≤ dist (Z + σ • L eG + θ • (c - (Z + σ • L eG))) y) :
    ∃ σ₂ > 0, ∃ τ₀ > 0, ∃ κ > 0, ∀ σ ∈ Icc (0 : ℝ) σ₂, ∀ τ ∈ Icc (0 : ℝ) τ₀,
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, κ * (θ + τ) ≤
        dist (Z + σ • L eG + τ • a + θ • (c - (Z + σ • L eG + τ • a))) y := by
  set v := c - Z
  -- the local model
  let f : (ℝ × ℝ × (Fin q → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearMap.fst ℝ ℝ _).smulRight a + ((LinearMap.fst ℝ ℝ _).comp (LinearMap.snd ℝ ℝ _)).smulRight v
      - L.comp ((LinearMap.snd ℝ ℝ _).comp (LinearMap.snd ℝ ℝ _))
  have hf : ∀ x : ℝ × ℝ × (Fin q → ℝ), f x = x.1 • a + x.2.1 • v - L x.2.2 := fun x => rfl
  set C : Set (ℝ × ℝ × (Fin q → ℝ)) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1}
  have hC : IsClosed C := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
  obtain ⟨m, hm, hbd⟩ := exists_homog_lower f hC
    (fun x hx r hr => ⟨mul_nonneg hr hx.1, mul_nonneg hr hx.2⟩) (by
      rintro ⟨α, θ, η⟩ ⟨hα, hθ⟩ h0
      rw [hf, sub_eq_zero] at h0
      simp only at hα hθ h0
      rcases eq_or_lt_of_le hθ with rfl | hθpos
      · rw [zero_smul, add_zero] at h0
        rcases eq_or_lt_of_le hα with rfl | hαpos
        · rw [zero_smul] at h0
          have : η = 0 := hLinj (by rw [← h0, map_zero])
          simp [this]
        · exact absurd ⟨α⁻¹ • η, by rw [map_smul, ← h0, smul_smul, inv_mul_cancel₀ hαpos.ne',
            one_smul]⟩ ha
      · exfalso
        -- a shadow of `λ_F` near `Z`, against H′
        set τf : ℝ → ℝ := fun r => r * α / (θ * (1 - r))
        have hτf : ContinuousAt τf 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hθpos.ne'])
        have hξ : ContinuousAt (fun r : ℝ => (r / θ) • η) 0 := by fun_prop
        have hev : ∀ᶠ r in 𝓝 (0 : ℝ), τf r < τ₁ ∧ r < 1 ∧ ‖(r / θ) • η‖ < ρ' := by
          refine (hτf.eventually (gt_mem_nhds (by simp [τf, hτ₁]))).and
            ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).and ?_)
          have := hξ.norm.eventually (gt_mem_nhds (by simpa using hρ'))
          exact this
        obtain ⟨r, ⟨h1, h2, h3⟩, hr0⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
            (f := 𝓝[>] (0 : ℝ))
        have hr0 : 0 < r := hr0
        have h1r : 0 < 1 - r := by linarith
        have hτnn : 0 ≤ τf r := div_nonneg (mul_nonneg hr0.le hα) (by positivity)
        refine hF (τf r) ⟨hτnn, h1.le⟩ r ⟨hr0, h2.le⟩ ?_
        have hkey : (1 - r) * τf r = r / θ * α := by
          simp only [τf]; field_simp
        have : Z + τf r • a + r • (c - (Z + τf r • a)) = Z + L ((r / θ) • η) := by
          rw [map_smul, ← h0, smul_add, smul_smul, smul_smul, div_mul_cancel₀ r hθpos.ne', ← hkey]
          simp only [v]; module
        rw [this]; exact hKZ _ h3)
  have hmx : ∀ α θ η, 0 ≤ α → 0 ≤ θ → m / 2 * (α + θ) ≤ ‖α • a + θ • v - L η‖ := by
    intro α θ η hα hθ
    have h := hbd (α, θ, η) ⟨hα, hθ⟩
    rw [hf] at h
    have h1 : α ≤ ‖((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))‖ := by
      calc α = ‖α‖ := (Real.norm_of_nonneg hα).symm
        _ ≤ _ := norm_fst_le ((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))
    have h2 : θ ≤ ‖((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))‖ := by
      calc θ = ‖θ‖ := (Real.norm_of_nonneg hθ).symm
        _ ≤ ‖((θ, η) : ℝ × (Fin q → ℝ))‖ := norm_fst_le ((θ, η) : ℝ × (Fin q → ℝ))
        _ ≤ _ := norm_snd_le ((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))
    have h3 : (α + θ) / 2 ≤ ‖((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))‖ := by linarith
    calc m / 2 * (α + θ) = m * ((α + θ) / 2) := by ring
      _ ≤ m * ‖((α, θ, η) : ℝ × ℝ × (Fin q → ℝ))‖ := mul_le_mul_of_nonneg_left h3 hm.le
      _ ≤ _ := h
  -- the scales
  set A := ‖a‖ + 1
  set B := ‖L eG‖ + 1
  set θ₁ := min 1 (ρ / (4 * (‖v‖ + 1)))
  have hθ₁ : 0 < θ₁ := lt_min one_pos (by positivity)
  set τ₀ := min (min τ₁ θ₁) (min (ρ / (8 * A)) (κ₀ * θ₁ / (2 * A)))
  have hτ₀ : 0 < τ₀ := lt_min (lt_min hτ₁ hθ₁) (lt_min (by positivity) (by positivity))
  set σ₂ := min σ₁ (ρ / (8 * B))
  have hσ₂ : 0 < σ₂ := lt_min hσ₁ (by positivity)
  refine ⟨σ₂, hσ₂, τ₀, hτ₀, min (min (m / 4) (ρ / 4)) (κ₀ / 4), lt_min (lt_min (by positivity)
    (by positivity)) (by positivity), ?_⟩
  intro σ hσ τ hτ θ hθ y hy
  set κ := min (min (m / 4) (ρ / 4)) (κ₀ / 4)
  have hτ1 : τ ≤ 1 := hτ.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτθ₁ : τ ≤ θ₁ := hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτA : τ * ‖a‖ ≤ ρ / 8 := by
    have : τ ≤ ρ / (8 * A) := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg a, hτ.1]
  have hτA' : τ * ‖a‖ ≤ κ₀ * θ₁ / 2 := by
    have : τ ≤ κ₀ * θ₁ / (2 * A) := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg a, hτ.1]
  have hσB : σ * ‖L eG‖ ≤ ρ / 8 := by
    have : σ ≤ ρ / (8 * B) := hσ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg (L eG), hσ.1]
  set b := Z + σ • L eG
  have hP : Z + σ • L eG + τ • a + θ • (c - (Z + σ • L eG + τ • a)) =
      (b + θ • (c - b)) + (1 - θ) • (τ • a) := by simp only [b]; module
  rw [hP]
  rcases le_or_gt θ₁ θ with hθ₁θ | hθθ₁
  · -- `θ ≥ θ₁`: from the clearance of `λ_G`
    have h1 := hLC σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ θ hθ y hy
    have h2 : ‖(1 - θ) • (τ • a)‖ ≤ τ * ‖a‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
        Real.norm_of_nonneg hτ.1]
      nlinarith [mul_nonneg hτ.1 (norm_nonneg a), hθ.1]
    have h3 : dist (b + θ • (c - b)) y ≤ dist (b + θ • (c - b) + (1 - θ) • (τ • a)) y +
        ‖(1 - θ) • (τ • a)‖ := by
      have := dist_triangle (b + θ • (c - b)) (b + θ • (c - b) + (1 - θ) • (τ • a)) y
      rw [dist_self_add_right] at this
      linarith
    have hκ : κ ≤ κ₀ / 4 := min_le_right _ _
    nlinarith [hθ.1, hτ.1]
  · -- `θ < θ₁`: near `Z`
    have hPZ : dist (b + θ • (c - b) + (1 - θ) • (τ • a)) Z ≤ ρ / 2 := by
      have : b + θ • (c - b) + (1 - θ) • (τ • a) - Z =
          (1 - θ) • (σ • L eG) + (1 - θ) • (τ • a) + θ • v := by simp only [b, v]; module
      rw [dist_eq_norm, this]
      have h1θ : 0 ≤ 1 - θ := by linarith [hθ.2]
      have hθv : θ * ‖v‖ ≤ ρ / 4 := by
        have : θ ≤ ρ / (4 * (‖v‖ + 1)) := hθθ₁.le.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this; nlinarith [norm_nonneg v, hθ.1]
      calc ‖(1 - θ) • (σ • L eG) + (1 - θ) • (τ • a) + θ • v‖
          ≤ ‖(1 - θ) • (σ • L eG)‖ + ‖(1 - θ) • (τ • a)‖ + ‖θ • v‖ := norm_add₃_le
        _ ≤ σ * ‖L eG‖ + τ * ‖a‖ + θ * ‖v‖ := by
          rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1θ,
            Real.norm_of_nonneg hσ.1, Real.norm_of_nonneg hτ.1, Real.norm_of_nonneg hθ.1]
          have e1 : (1 - θ) * (σ * ‖L eG‖) ≤ σ * ‖L eG‖ := by
            nlinarith [mul_nonneg hσ.1 (norm_nonneg (L eG)), hθ.1]
          have e2 : (1 - θ) * (τ * ‖a‖) ≤ τ * ‖a‖ := by
            nlinarith [mul_nonneg hτ.1 (norm_nonneg a), hθ.1]
          linarith
        _ ≤ ρ / 2 := by linarith
    by_cases hyZ : dist y Z < ρ
    · obtain ⟨ξ, hξ⟩ := hK y hy hyZ
      have hyeq : y = Z + L ξ := by rw [hξ]; abel
      have : dist (b + θ • (c - b) + (1 - θ) • (τ • a)) y =
          ‖((1 - θ) * τ) • a + θ • v - L (ξ - ((1 - θ) * σ) • eG)‖ := by
        rw [dist_eq_norm, hyeq, map_sub, map_smul]; congr 1; simp only [b, v]; module
      rw [this]
      have h1 := hmx ((1 - θ) * τ) θ (ξ - ((1 - θ) * σ) • eG)
        (mul_nonneg (by linarith [hθ.2]) hτ.1) hθ.1
      have hκ : κ ≤ m / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have : (θ + τ) / 2 ≤ (1 - θ) * τ + θ := by nlinarith [hθ.1, hθ.2, hτ.1, hτ1]
      nlinarith [hθ.1, hτ.1]
    · have h1 := dist_triangle y (b + θ • (c - b) + (1 - θ) • (τ • a)) Z
      have h1' : dist y (b + θ • (c - b) + (1 - θ) • (τ • a)) =
          dist (b + θ • (c - b) + (1 - θ) • (τ • a)) y := dist_comm _ _
      have h2 := not_lt.1 hyZ
      have hκ : κ ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : θ + τ ≤ 2 := by linarith [hθ.2]
      have h4 : κ * (θ + τ) ≤ ρ / 4 * 2 :=
        mul_le_mul hκ h3 (by linarith [hθ.1, hτ.1]) (by positivity)
      linarith

/-- **Wedge clearance at an end, in terms of `G`.** `G` is affine (`A_Z`) near `v_Z`, and every
point of `G(b_G)` within `ρ` of `Z` is on that sheet. -/
theorem wedge_at_end {G : (Fin q → ℝ) → Fin d → ℝ} {bG : Set (Fin q → ℝ)} {Z c a : Fin d → ℝ}
    {vZ w : Fin q → ℝ} {AZ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ} {ρ κ₀ σ₁ τ₁ : ℝ}
    (hρ : 0 < ρ) (hκ₀ : 0 < κ₀) (hσ₁ : 0 < σ₁) (hτ₁ : 0 < τ₁)
    (hGZ : G vZ = Z) (hbG : bG ∈ 𝓝 vZ) (hsheet : ∀ v ∈ bG, dist (G v) Z < ρ → G v = AZ v)
    (hAZ : ∀ᶠ v in 𝓝 vZ, G v = AZ v)
    (hLinj : Function.Injective AZ.linear) (ha : a ∉ LinearMap.range AZ.linear)
    (hF : ∀ τ ∈ Icc (0 : ℝ) τ₁, ∀ r ∈ Ioc (0 : ℝ) 1, Z + τ • a + r • (c - (Z + τ • a)) ∉ G '' bG)
    (hLC : ∀ σ ∈ Icc (0 : ℝ) σ₁, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ G '' bG,
      κ₀ * θ ≤ dist (G (vZ + σ • w) + θ • (c - G (vZ + σ • w))) y) :
    ∃ σ₂ > 0, ∃ τ₀ > 0, ∃ κ > 0, ∀ σ ∈ Icc (0 : ℝ) σ₂, ∀ τ ∈ Icc (0 : ℝ) τ₀,
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y ∈ G '' bG, κ * (θ + τ) ≤
        dist (G (vZ + σ • w) + τ • a + θ • (c - (G (vZ + σ • w) + τ • a))) y := by
  have hAZ0 : AZ vZ = Z := hAZ.self_of_nhds ▸ hGZ
  have hAadd : ∀ ξ, AZ (vZ + ξ) = Z + AZ.linear ξ := fun ξ => by
    rw [Loc.A_apply, hAZ0]
  -- `G` is affine along the segment near `v_Z`
  have hcw : ContinuousAt (fun σ : ℝ => vZ + σ • w) 0 := by fun_prop
  obtain ⟨σ₃, hσ₃, hσ₃'⟩ : ∃ σ₃ : ℝ, 0 < σ₃ ∧ ∀ σ : ℝ, |σ| < σ₃ →
      G (vZ + σ • w) = AZ (vZ + σ • w) := by
    have h0 : (fun σ : ℝ => vZ + σ • w) 0 = vZ := by simp
    have := hcw.preimage_mem_nhds (t := {v | G v = AZ v}) (by rw [zero_smul, add_zero]; exact hAZ)
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε, hε, fun σ hσ => hεs (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hσ)⟩
  -- the sheet near `Z` lies in `K`
  obtain ⟨ρ', hρ', hρ'b⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hbG hAZ)
  have hKZ : ∀ ξ : Fin q → ℝ, ‖ξ‖ < ρ' → Z + AZ.linear ξ ∈ G '' bG := by
    intro ξ hξ
    have hm : vZ + ξ ∈ Metric.ball vZ ρ' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hξ
    exact ⟨vZ + ξ, (hρ'b hm).1, by rw [(hρ'b hm).2, hAadd]⟩
  have hK : ∀ y ∈ G '' bG, dist y Z < ρ → y - Z ∈ LinearMap.range AZ.linear := by
    rintro _ ⟨v, hv, rfl⟩ hd
    refine ⟨v - vZ, ?_⟩
    rw [hsheet v hv hd, ← hAZ0]; exact AZ.linear_apply_vsub v vZ
  have hσ' : 0 < min σ₁ (σ₃ / 2) := lt_min hσ₁ (by positivity)
  have hGσ : ∀ σ ∈ Icc (0 : ℝ) (min σ₁ (σ₃ / 2)), G (vZ + σ • w) = Z + σ • AZ.linear w := by
    intro σ hσ
    rw [hσ₃' σ (by rw [abs_of_nonneg hσ.1]; linarith [hσ.2.trans (min_le_right _ _)]), hAadd,
      map_smul]
  obtain ⟨σ₂, hσ₂, τ₀, hτ₀, κ, hκ, h⟩ := wedge_clearance (L := AZ.linear) (eG := w) hρ hρ' hκ₀ hσ'
    hτ₁ hLinj ha hK hKZ hF (fun σ hσ θ hθ y hy => by
      rw [← hGσ σ hσ]; exact hLC σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ θ hθ y hy)
  refine ⟨min σ₂ (min σ₁ (σ₃ / 2)), lt_min hσ₂ hσ', τ₀, hτ₀, κ, hκ, fun σ hσ τ hτ θ hθ y hy => ?_⟩
  rw [hGσ σ ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩]
  exact h σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ τ hτ θ hθ y hy

/-- **General cone distance.** Every base point is `x + θ (c − x) + e`, where the segment from
`x + θ (c − x)` to `c` stays at distance `≥ Φ` from `K` and `‖e‖ ≤ Φ − m`. -/
theorem coneOver_dist_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E)
    {K B : Set E} {m : ℝ}
    (hB : ∀ p ∈ B, ∃ x : E, ∃ θ ∈ Icc (0 : ℝ) 1, ∃ e : E, ∃ Φ : ℝ, p = x + θ • (c - x) + e ∧
      ‖e‖ ≤ Φ - m ∧ ∀ θ' ∈ Icc θ 1, ∀ y ∈ K, Φ ≤ dist (x + θ' • (c - x)) y) :
    ∀ z ∈ coneOver c B, ∀ y ∈ K, m ≤ dist z y := by
  rintro z ⟨p, hp, t, ht, rfl⟩ y hy
  obtain ⟨x, θ, hθ, e, Φ, rfl, he, hΦ⟩ := hB p hp
  set θ'' := θ + (1 - t) * (1 - θ)
  have hθ'' : θ'' ∈ Icc θ 1 :=
    ⟨by nlinarith [hθ.1, hθ.2, ht.1, ht.2], by nlinarith [hθ.1, hθ.2, ht.1, ht.2]⟩
  have heq : AffineMap.lineMap c (x + θ • (c - x) + e) t = (x + θ'' • (c - x)) + t • e := by
    rw [AffineMap.lineMap_apply_module']
    simp only [θ'']
    module
  have h1 := hΦ θ'' hθ'' y hy
  have h3 : ‖t • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [heq]
  have h4 := dist_triangle (x + θ'' • (c - x)) (x + θ'' • (c - x) + t • e) y
  rw [dist_self_add_right] at h4
  linarith

/-- **The push target for the instantiation** (`q = d − 2`, the straight path): the first frame
column `n s = −S.disp s (cons 1 0)` is, up to relative error `ε`, a positive combination of the
apex direction `c − λ_G s` and, within `s₁` of the ends, the `λ_F` direction (`aX = AFX.linear
(uY − uX)`, `aY = −AFY.linear (uY − uX)`), with total weight in `[1/M, M]`. -/
def PushOK {q d : ℕ} (G : (Fin q → ℝ) → Fin d → ℝ) (vX vY : Fin q → ℝ) (c aX aY : Fin d → ℝ)
    (s₁ ε M : ℝ) (n : ℝ → Fin d → ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ M⁻¹ ≤ a + b ∧ a + b ≤ M ∧
    (a = 0 ∨ s ≤ s₁ ∨ 1 - s₁ ≤ s) ∧
    ‖n s - (a • (if s ≤ 1 / 2 then aX else aY) + b • (c - G (AffineMap.lineMap vX vY s)))‖ ≤
      ε * (a + b)

/-- The pointwise form of `PushOK`: the vector `x` is a good push at `s`. -/
def PushGood {q d : ℕ} (G : (Fin q → ℝ) → Fin d → ℝ) (vX vY : Fin q → ℝ) (c aX aY : Fin d → ℝ)
    (s₁ ε M s : ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ M⁻¹ ≤ a + b ∧ a + b ≤ M ∧
    (a = 0 ∨ s ≤ s₁ ∨ 1 - s₁ ≤ s) ∧
    ‖x - (a • (if s ≤ 1 / 2 then aX else aY) + b • (c - G (AffineMap.lineMap vX vY s)))‖ ≤
      ε * (a + b)

/-- `PushOK` for any selection of good pushes: e.g. `n_μ s = −(first column of some frame in
S.frames s)`, if every frame's first column is good. -/
theorem pushOK_of_good {G : (Fin q → ℝ) → Fin d → ℝ} {vX vY : Fin q → ℝ} {c aX aY : Fin d → ℝ}
    {s₁ ε M : ℝ} {n : ℝ → Fin d → ℝ} {Good : ℝ → Set (Fin d → ℝ)}
    (hgood : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Good s, PushGood G vX vY c aX aY s₁ ε M s x)
    (hn : ∀ s ∈ Set.Icc (0 : ℝ) 1, n s ∈ Good s) : PushOK G vX vY c aX aY s₁ ε M n :=
  fun s hs => hgood s hs (n s) (hn s hs)

end S5

end AdmissiblePrescribable
