module

public import AdmissiblePrescribable.PLTop.Whitney.Assemble

@[expose] public section

/-!
# The band cases of the box map (C2♭)

`band_cases`: off the collar (`‖y‖ ≥ 1/4`), the box map is a point of the cone over the polygons
plus the transverse part `yv`, or it is in the linear model at `X` or at `Y`:
`X + N₀ (-τ, ε₁ y)` with `τ ∈ [-T, μ]`, resp. `Y + N_end (τ - 1, ε₁ y)` with `τ ∈ [1 - μ, 1 + T]`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Box

namespace Data

variable {p' d : ℕ} {D : Data p' d} {X Y : Fin d → ℝ} (hD : D.Good X Y)
include hD

theorem le_mu_of_mem {t τ : ℝ} (hτ : τ ∈ uIcc t (D.τb t)) (h : τ < D.μ) : t ≤ D.μ := by
  by_contra ht
  have := hD.hμT; have := hD.hT2
  have h1 : D.μ ≤ D.τb t :=
    le_max_of_le_right (le_min (not_le.1 ht).le ((by linarith : D.μ ≤ 1 - D.μ).trans
      (le_max_left _ _)))
  have h2 : D.μ ≤ min t (D.τb t) := le_min (not_le.1 ht).le h1
  exact absurd (h2.trans hτ.1) (not_le.2 h)

theorem ge_mu_of_mem {t τ : ℝ} (hτ : τ ∈ uIcc t (D.τb t)) (h : 1 - D.μ < τ) :
    1 - D.μ ≤ t := by
  by_contra ht
  have := hD.hμT; have := hD.hT2
  have h1 : D.τb t ≤ 1 - D.μ :=
    max_le ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (not_le.1 ht).le)
  have h2 : max t (D.τb t) ≤ 1 - D.μ := max_le (not_le.1 ht).le h1
  exact absurd (hτ.2.trans h2) (not_le.2 h)

/-- The polygons are the cone's base. -/
def base' (D : Data p' d) : Set (Fin d → ℝ) :=
  polygon D.Na D.ba D.Pa '' Icc 0 1 ∪ polygon D.Nb D.bb D.Pb '' Icc 0 1

theorem α_mem_base' {τ : ℝ} (hτ : τ ∈ Icc D.μ (1 - D.μ)) : D.α τ ∈ base' D :=
  .inl ⟨D.uP τ, uP_mem hD hτ, by rw [← hD.hαt τ hτ]; rfl⟩

theorem βh_mem_base' {τ : ℝ} (hτ : τ ∈ Icc D.μ (1 - D.μ)) : D.βh τ ∈ base' D :=
  .inr ⟨D.uP τ, uP_mem hD hτ, by rw [← hD.hβt τ hτ]; rfl⟩

/-- **The band cases.** -/
theorem band_cases {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) {y : Fin p' → ℝ}
    (hy1 : 1 / 4 ≤ ‖y‖) (hy : ‖y‖ ≤ 1) :
    (∃ w ∈ coneOver D.c (base' D), D.Q t y = w + D.yv t y) ∨
    (∃ τ ∈ Icc (-D.T) D.μ, D.Q t y = X + D.S.N₀ *ᵥ Fin.cons (-τ) (D.ε₁ • y)) ∨
    (∃ τ ∈ Icc (1 - D.μ) (1 + D.T), D.Q t y = Y + D.S.Nend *ᵥ Fin.cons (τ - 1) (D.ε₁ • y)) := by
  have hb := base_mem hD ht hy1
  -- a point `α τ` of the slide
  have hα : ∀ τ ∈ uIcc t (D.τb t), D.base t ‖y‖ = D.α τ →
      (∃ w ∈ coneOver D.c (base' D), D.Q t y = w + D.yv t y) ∨
      (∃ τ ∈ Icc (-D.T) D.μ, D.Q t y = X + D.S.N₀ *ᵥ Fin.cons (-τ) (D.ε₁ • y)) ∨
      (∃ τ ∈ Icc (1 - D.μ) (1 + D.T),
        D.Q t y = Y + D.S.Nend *ᵥ Fin.cons (τ - 1) (D.ε₁ • y)) := by
    intro τ hτ heq
    have hτI := uIcc_τb_subset hD ht hτ
    rcases lt_or_ge τ D.μ with h1 | h1
    · right; left
      have htμ := le_mu_of_mem hD hτ h1
      refine ⟨τ, ⟨hτI.1, h1.le⟩, ?_⟩
      rw [Q, heq, α_of_le_mu hD ⟨hτI.1, h1.le⟩, yv_of_le_mu hD ⟨ht.1, htμ⟩ hy, add_assoc,
        ← mulVec_add, cons_add_cons, add_zero, zero_add]
    rcases le_or_gt τ (1 - D.μ) with h2 | h2
    · left
      exact ⟨D.α τ, subset_coneOver _ _ (α_mem_base' hD ⟨h1, h2⟩), by rw [Q, heq]⟩
    · right; right
      have htμ := ge_mu_of_mem hD hτ h2
      refine ⟨τ, ⟨h2.le, hτI.2⟩, ?_⟩
      rw [Q, heq, α_of_ge_mu hD ⟨h2.le, hτI.2⟩, yv_of_ge_mu hD ⟨htμ, ht.2⟩ hy, add_assoc,
        ← mulVec_add, cons_add_cons, add_zero, zero_add]
  rcases hb with (⟨τ, hτ, heq⟩ | ⟨τ, hτ, heq⟩) | hc
  · exact hα τ hτ heq.symm
  · have hτI := uIcc_τb_subset hD ht hτ
    by_cases hm : τ ∈ Icc D.μ (1 - D.μ)
    · left
      exact ⟨D.βh τ, subset_coneOver _ _ (βh_mem_base' hD hm), by rw [Q, heq]⟩
    · refine hα τ hτ ?_
      rw [← heq]
      refine βh_eq_α_of_out hD ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with h | h
      · exact .inl ⟨hτI.1, h.le⟩
      · exact .inr ⟨h.le, hτI.2⟩
  · exact .inl ⟨_, hc, rfl⟩

/-- The collar coordinate is bounded by `T`. -/
theorem abs_z0_le {t ρ : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) (hρ : 0 ≤ ρ) :
    |D.z0 t ρ| ≤ D.T := by
  have := hD.hμT; have := hD.hT; have := hD.hεT; have := hD.hε; have := hD.hμ
  have hdep1 : D.dep t ≤ D.μ := (min_le_right _ _).trans (min_le_left _ _)
  have hdep2 : -D.T ≤ D.dep t :=
    le_min ht.1 (le_min (by linarith) (by linarith [ht.2]))
  rw [abs_le]
  constructor
  · exact (by linarith : -D.T ≤ -D.dep t).trans (le_max_right _ _)
  · refine max_le ?_ (by linarith)
    nlinarith

omit hD in
theorem z0_pos_of_zero {t : ℝ} (hε : 0 < D.ε) : 0 < D.z0 t 0 := by
  rw [z0, mul_zero, sub_zero]
  exact lt_of_lt_of_le hε (le_max_left _ _)

end Data

end Box

end AdmissiblePrescribable
