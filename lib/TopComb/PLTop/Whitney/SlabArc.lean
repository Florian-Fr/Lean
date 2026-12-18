module

public import TopComb.PLTop.Whitney.RigidCore
public import TopComb.PLTop.Whitney.ThinTube
public import TopComb.PLTop.PLKit.BlockDet
public import TopComb.PLTop.Whitney.EndFrame
public import TopComb.PLTop.Whitney.ProofAux

@[expose] public section

/-!
# The thin slab and the arc of `F`

The hypotheses of `exists_bad_core_inj_slab` (`PLTop/Whitney/RigidCore.lean`) on the slab
`Ψ(x, y) = β x + y N x` along `G` (`β = G ∘ γ`, `N x = Nf x e₀`, `PLTop/Whitney/Slab.lean`) and
on the arc `α` of `F`:

* `exists_thin_slab`: the slab is injective on `[0, 1] × [-M, M]` for small `M`, from the
  injectivity of `β` and the secant margin of `exists_slab` (`exists_injOn_thin_tube`, with exact
  secants);
* `slab_eq_arc`: the arc meets the thin slab only at its planar ends, `α t = Ψ(endR t)`: near `X`
  the points of `F` are on the sheet `X + range P₀`, which meets the plane `X + x g + y n₀` only
  at `x = 0` (`P₀` and the sheet of `G` are transverse), and there `Ψ(0, y) = α(-y)`; in the middle
  the slab stays within `M ‖N‖` of `β`, which keeps a positive distance from the points of `F`.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

/-- **The thin slab is injective.** -/
theorem exists_thin_slab {d p : ℕ} {β : ℝ → Fin d → ℝ} {Nf : ℝ → Matrix (Fin d) (Fin p) ℝ}
    (hβc : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1)) {LN CN : ℝ}
    (hNL : ∀ s s' z, ‖Nf s *ᵥ z - Nf s' *ᵥ z‖ ≤ LN * |s - s'| * ‖z‖)
    (hNb : ∀ s z, ‖Nf s *ᵥ z‖ ≤ CN * ‖z‖) {ρS CS : ℝ} (hρS : 0 < ρS) (hCS : 0 ≤ CS)
    (hsec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < ρS → ∃ g : Fin d → ℝ,
      β s' - β s = (s' - s) • g ∧ ∀ (v : ℝ) (z : Fin p → ℝ), |v| + ‖z‖ ≤ CS * ‖v • g + Nf s' *ᵥ z‖)
    {e : Fin p → ℝ} (he : ‖e‖ = 1) :
    ∃ M > 0, InjOn (fun k : ℝ × ℝ => β k.1 + k.2 • (Nf k.1 *ᵥ e)) (Icc 0 1 ×ˢ Icc (-M) M) := by
  obtain ⟨ε₀, hε₀, hinj⟩ := exists_injOn_thin_tube (E := ℝ) (Z := ℝ) isCompact_Icc hβc hβi
    (box := Icc (-1) 1) (D := fun b z => z • (Nf b *ᵥ e))
    (𝓜 := fun b => {ContinuousLinearMap.toSpanSingleton ℝ (Nf b *ᵥ e)})
    (fun b _ z _ z' _ => ⟨_, rfl, by simp [sub_smul]⟩) (L := LN)
    (fun b _ b' _ z hz => by
      have hz1 : |z| ≤ 1 := abs_le.2 hz
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hNL b b' e
      rw [he, mul_one] at h1
      have h0 : 0 ≤ LN * |b - b'| := (norm_nonneg _).trans h1
      calc |z| * ‖Nf b *ᵥ e - Nf b' *ᵥ e‖ ≤ 1 * (LN * |b - b'|) :=
            mul_le_mul hz1 h1 (norm_nonneg _) zero_le_one
        _ = LN * |b - b'| := one_mul _)
    (C₀ := CN) (fun b _ z hz => by
      have hz1 : |z| ≤ 1 := abs_le.2 hz
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hNb b e
      rw [he, mul_one] at h1
      calc |z| * ‖Nf b *ᵥ e‖ ≤ 1 * CN := mul_le_mul hz1 h1 (norm_nonneg _) zero_le_one
        _ = CN := one_mul _)
    hρS hCS (η := 0) (by rw [mul_zero]; exact one_pos)
    (fun b hb b' hb' hd => by
      obtain ⟨g, hg, hm⟩ := hsec b hb b' hb' (by rwa [← Real.dist_eq])
      refine ⟨ContinuousLinearMap.toSpanSingleton ℝ g, ?_, ?_⟩
      · simp [hg]
      · rintro M rfl z
        have := hm (b' - b) (z • e)
        rw [norm_smul, he, mul_one, mulVec_smul] at this
        simpa [Real.norm_eq_abs] using this)
  refine ⟨ε₀, hε₀, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ he'
  have hy1 : y / ε₀ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hε₀, div_le_iff₀ hε₀]; constructor <;> linarith [hy.1, hy.2]
  have hy1' : y' / ε₀ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hε₀, div_le_iff₀ hε₀]; constructor <;> linarith [hy'.1, hy'.2]
  have h := @hinj ε₀ ⟨hε₀, le_rfl⟩ (x, y / ε₀) ⟨hx, hy1⟩ (x', y' / ε₀) ⟨hx', hy1'⟩ (by
    simp only [smul_smul, mul_div_cancel₀ _ hε₀.ne']
    exact he')
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, by have := h.2; field_simp at this; exact this⟩

/-- **Near a point where it is affine, an injective map is on its sheet.** If `F` is continuous
and injective on a compact `K` and equal to an affine `A` near `u₀ ∈ K`, then the points of `F(K)`
near `F u₀` are `F u₀ + P z`, for any `P = [A] C` with `[P | L]` invertible. -/
theorem exists_sheet {p q d : ℕ} (hpq : p + q = d) {F : (Fin p → ℝ) → Fin d → ℝ}
    {K : Set (Fin p → ℝ)} (hK : IsCompact K) (hFc : ContinuousOn F K) (hFi : InjOn F K)
    {u₀ : Fin p → ℝ} (hu₀ : u₀ ∈ K) {ρ : ℝ} (hρ : 0 < ρ) {A : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hA : ∀ u ∈ ball u₀ ρ, F u = A u) {C : Matrix (Fin p) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} (hdet : (blk hpq (LinearMap.toMatrix' A.linear * C) L).det ≠ 0) :
    ∃ η > 0, ∀ w ∈ F '' K, dist w (F u₀) < η →
      ∃ z, w = F u₀ + (LinearMap.toMatrix' A.linear * C) *ᵥ z := by
  have hC : C.det ≠ 0 := by
    intro h0
    rw [det_blk_mul_right, h0, mul_zero] at hdet
    exact hdet rfl
  obtain ⟨η, hη, hloc⟩ := exists_local_sheet hK hFc hFi hu₀ hρ
  refine ⟨η, hη, ?_⟩
  rintro w ⟨u, hu, rfl⟩ hd
  have hub := hloc u hu hd
  refine ⟨C⁻¹ *ᵥ (u - u₀), ?_⟩
  rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv C (isUnit_iff_ne_zero.2 hC), Matrix.mul_one,
    LinearMap.toMatrix'_mulVec, hA u hub, hA u₀ (mem_ball_self hρ)]
  have := A.linear_apply_vsub u u₀
  rw [vsub_eq_sub, vsub_eq_sub] at this
  rw [this]; abel

/-- **The arc meets the thin slab only at its planar ends.** See the module docstring. -/
theorem slab_eq_arc {d p q : ℕ} (hpq : p + q = d) {α β N : ℝ → Fin d → ℝ}
    {Fset : Set (Fin d → ℝ)} {X Y : Fin d → ℝ} {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ}
    {AG₀ AG₁ : Matrix (Fin d) (Fin q) ℝ} {u₀ u₁ : Fin q → ℝ} {e₀ : Fin p → ℝ}
    {T₀ x₁ M η δ CN : ℝ}
    (hdet₀ : (blk hpq P₀ AG₀).det ≠ 0) (hdet₁ : (blk hpq P₁ AG₁).det ≠ 0) (hu₀ : u₀ ≠ 0)
    (hu₁ : u₁ ≠ 0)
    (hβX : ∀ x ∈ Icc 0 x₁, β x = X + x • (AG₀ *ᵥ u₀) ∧ N x = P₀ *ᵥ e₀)
    (hβY : ∀ x ∈ Icc (1 - x₁) 1, β x = Y + (1 - x) • (AG₁ *ᵥ u₁) ∧ N x = P₁ *ᵥ e₀)
    (hαX : ∀ t ∈ Icc (-T₀) T₀, α t = X + (-t) • (P₀ *ᵥ e₀))
    (hαY : ∀ t ∈ Icc (1 - T₀) (1 + T₀), α t = Y + (t - 1) • (P₁ *ᵥ e₀))
    (hα : InjOn α (Icc (-T₀) (1 + T₀))) (hαF : ∀ t ∈ Icc (-T₀) (1 + T₀), α t ∈ Fset)
    (hFX : ∀ w ∈ Fset, dist w X < η → ∃ z, w = X + P₀ *ᵥ z)
    (hFY : ∀ w ∈ Fset, dist w Y < η → ∃ z, w = Y + P₁ *ᵥ z)
    (hδ : ∀ x ∈ Icc x₁ (1 - x₁), ∀ w ∈ Fset, δ ≤ dist (β x) w)
    (hNb : ∀ x ∈ Icc (0 : ℝ) 1, ‖N x‖ ≤ CN)
    (hηX : x₁ * ‖AG₀ *ᵥ u₀‖ + M * ‖P₀ *ᵥ e₀‖ < η)
    (hηY : x₁ * ‖AG₁ *ᵥ u₁‖ + M * ‖P₁ *ᵥ e₀‖ < η)
    (hMδ : M * CN < δ) (hMT : M ≤ T₀) (hM2 : M < 1 / 2) :
    ∀ t ∈ Icc (-T₀) (1 + T₀), ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-M) M,
      α t = β k.1 + k.2 • N k.1 → k = endR t := by
  rintro t ht ⟨x, y⟩ ⟨hx, hy⟩ he
  simp only at hx hy he ⊢
  have hyM : |y| ≤ M := abs_le.2 hy
  have hM0 : 0 ≤ M := (abs_nonneg y).trans hyM
  rcases le_or_gt x x₁ with h1 | h1
  · -- near `X`
    obtain ⟨hβ, hN⟩ := hβX x ⟨hx.1, h1⟩
    rw [hβ, hN] at he
    have hd : dist (α t) X < η := by
      rw [he, dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hηX
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
      gcongr
    obtain ⟨z, hz⟩ := hFX _ (hαF t ht) hd
    have e1 : P₀ *ᵥ z = x • (AG₀ *ᵥ u₀) + y • (P₀ *ᵥ e₀) := by
      rw [hz, add_assoc] at he; exact add_left_cancel he
    have h0 : P₀ *ᵥ (z - y • e₀) + AG₀ *ᵥ (-(x • u₀)) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_neg, mulVec_smul, e1]; abel
    have hx0 : x = 0 := by
      have := (eq_zero_of_det_blk_ne_zero hpq hdet₀ h0).2
      rw [neg_eq_zero, smul_eq_zero] at this
      exact this.resolve_right hu₀
    have hyT : -y ∈ Icc (-T₀) T₀ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htt : t = -y := hα ht ⟨hyT.1, by linarith [hyT.2]⟩ (by
      rw [he, hαX (-y) hyT, hx0, neg_neg, zero_smul, add_zero])
    have ht2 : -y ≤ 1 / 2 := by linarith [hy.1]
    rw [htt, hx0]
    simp only [endR, ht2, ↓reduceIte, neg_neg]
  rcases le_or_gt (1 - x₁) x with h2 | h2
  · -- near `Y`
    obtain ⟨hβ, hN⟩ := hβY x ⟨h2, hx.2⟩
    rw [hβ, hN] at he
    have hd : dist (α t) Y < η := by
      rw [he, dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hηY
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)]
      gcongr
      linarith
    obtain ⟨z, hz⟩ := hFY _ (hαF t ht) hd
    have e1 : P₁ *ᵥ z = (1 - x) • (AG₁ *ᵥ u₁) + y • (P₁ *ᵥ e₀) := by
      rw [hz, add_assoc] at he; exact add_left_cancel he
    have h0 : P₁ *ᵥ (z - y • e₀) + AG₁ *ᵥ (-((1 - x) • u₁)) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_neg, mulVec_smul, e1]; abel
    have hx0 : 1 - x = 0 := by
      have := (eq_zero_of_det_blk_ne_zero hpq hdet₁ h0).2
      rw [neg_eq_zero, smul_eq_zero] at this
      exact this.resolve_right hu₁
    have hyT : 1 + y ∈ Icc (1 - T₀) (1 + T₀) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have htt : t = 1 + y := hα ht ⟨by linarith [hyT.1], hyT.2⟩ (by
      rw [he, hαY (1 + y) hyT, hx0, zero_smul, add_zero, add_sub_cancel_left])
    have ht2 : ¬ 1 + y ≤ 1 / 2 := by linarith [hy.1]
    rw [htt, show x = 1 by linarith]
    simp only [endR, ht2, ↓reduceIte, add_sub_cancel_left]
  · -- the middle
    have := hδ x ⟨h1.le, h2.le⟩ _ (hαF t ht)
    rw [he, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at this
    have hN := hNb x hx
    nlinarith [abs_nonneg y, norm_nonneg (N x)]

end InjMove

end TopComb
