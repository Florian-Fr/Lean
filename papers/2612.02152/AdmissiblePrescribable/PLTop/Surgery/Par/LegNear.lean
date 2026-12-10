module

public import AdmissiblePrescribable.PLTop.Surgery.SBox

@[expose] public section

/-!
# The legs of the box map stay near `F` (C1♭, for the field `S8Data.hthin`)

On the legs `t ≤ μ` or `t ≥ 1 − μ` the box map is `Q = GWs + dispS (z₀/εc, (ε₁/εc) z)`, at the
shifted base (`SBox.Data.Q_of_out`). `F ∘ Ψ` is the unshifted form `GW + disp` with `z₀` replaced by
`−dep` (`hFψlin`, `hαβ`). Suppose the chart is affine in its first fibre coordinate there:
`disp (a, w) = disp (0, w) + (εc a) • ν t`. At `X` this is `SPreGood.disp_lo` with `ν = −LFX e`, and
at `Y` it is `disp_hi` with `ν = LFY e`. Then

`Q t m z − Fψ t m z = (GWs − GW) + (z₀ + dep) • ν t`,

with `0 ≤ z₀ + dep ≤ λ · max 0 (τ m)`, since `z₀ = −dep + λ · push` (`leg_sub_eq`,
`norm_leg_sub_le`). Here `GWs` is the shifted chart base (the generic shift for clause 3♭).

So every leg point lies within `(Ls + ‖ν‖) · λ · max 0 (τ m)` of `F(b_F)`.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable.SBox

variable {k nN d : ℕ} {D : Data k nN d} {tlo thi : ℝ}

namespace Data

/-- The push of the collar, `z₀ + dep`, lies in `[0, λ · max 0 (τ m)]` (for `λ ≥ 0`). -/
theorem z0_add_dep_mem (hD : Good D tlo thi) (hlam : 0 ≤ D.lam) (t : ℝ) (m : Fin k → ℝ)
    (ρ : ℝ) : 0 ≤ D.z0 t m ρ + D.dep t ∧ D.z0 t m ρ + D.dep t ≤ D.lam * max 0 (D.τ m) := by
  set P := max 0 (min (D.τ m - D.cc * max 0 (ρ - D.ρ₁))
      (min (D.κ' * max 0 (t + 2 * D.a)) (D.κ' * max 0 (1 + 2 * D.a - t))))
  have he : D.z0 t m ρ + D.dep t = D.lam * P := by rw [z0]; ring
  have hP0 : 0 ≤ P := le_max_left _ _
  have hP1 : P ≤ max 0 (D.τ m) := by
    refine max_le_max le_rfl ((min_le_left _ _).trans ?_)
    have := mul_nonneg hD.hcc (le_max_left (0 : ℝ) (ρ - D.ρ₁))
    linarith
  rw [he]
  exact ⟨mul_nonneg hlam hP0, mul_le_mul_of_nonneg_left hP1 hlam⟩

/-- In the middle, with `λ ≥ 0` and `λ · τ ≤ μ`, the collar coordinate satisfies `|z₀| ≤ μ`. -/
theorem abs_z0_le_of_mid (hD : Good D tlo thi) (hlam : 0 ≤ D.lam) {t : ℝ}
    (ht : t ∈ Icc D.μ (1 - D.μ)) {m : Fin k → ℝ} (hτ : D.lam * D.τ m ≤ D.μ) (ρ : ℝ) :
    |D.z0 t m ρ| ≤ D.μ := by
  have hdep : D.dep t = D.μ := by
    rw [dep, min_eq_left (show D.μ ≤ 1 - t by linarith [ht.2]), min_eq_right ht.1]
  obtain ⟨h0, h1⟩ := z0_add_dep_mem hD hlam t m ρ
  have h2 : D.lam * max 0 (D.τ m) ≤ D.μ := by
    rcases le_total (D.τ m) 0 with h | h
    · rw [max_eq_left h, mul_zero]; exact hD.hμ.le
    · rw [max_eq_right h]; exact hτ
  rw [hdep] at h0 h1
  rw [abs_le]; constructor <;> linarith

/-- **The legs, exactly.** Suppose the chart, unshifted (`disp`) and shifted (`dispS`), is affine in
the first fibre coordinate on the legs with the same direction `ν t` (`hcons`, `hconsS`, for
`|a| ≤ A`). Then `Q − Fψ = (GWs − GW) + (z₀ + dep) • ν t` there. -/
theorem leg_sub_eq (hD : Good D tlo thi) {ν : ℝ → Fin d → ℝ} {A : ℝ}
    (hcons : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
      ∀ (a : ℝ) (w : Fin nN → ℝ), |a| ≤ A → ‖w‖ ≤ 1 →
        D.disp t m (Fin.cons a w) = D.disp t m (Fin.cons 0 w) + (D.εc * a) • ν t)
    (hconsS : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
      ∀ (ρ a : ℝ) (w : Fin nN → ℝ), |a| ≤ A → ‖w‖ ≤ 1 →
        D.dispS t m ρ (Fin.cons a w) = D.dispS t m ρ (Fin.cons 0 w) + (D.εc * a) • ν t)
    {t : ℝ} (htI : t ∈ Icc tlo thi) (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    (hz0 : |D.z0 t m ‖z‖ / D.εc| ≤ A) (hdep : |-D.dep t / D.εc| ≤ A) :
    D.Q t m z - D.Fψ t m z =
      (D.GWs t m ‖z‖ - D.GW t m) + (D.z0 t m ‖z‖ + D.dep t) • ν t := by
  have hεc := hD.hεc.ne'
  set w := (D.ε₁ / D.εc) • z with hw
  have hw1 : ‖w‖ ≤ 1 := by
    have h0 : 0 ≤ D.ε₁ / D.εc := div_nonneg hD.hε₁ hD.hεc.le
    have h1 : D.ε₁ / D.εc ≤ 1 := (div_le_one hD.hεc).2 hD.hε₁c
    rw [hw, norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg z]
  rw [Q_of_out hD htI ht hm hz, hD.hFψlin t htI ht m hm z hz, hD.hαβ t htI ht m hm, βh,
    hconsS t htI ht m hm _ _ w hz0 hw1, hD.hlegS t htI ht m hm _ w hw1,
    hcons t htI ht m hm _ 0 hdep (by simp),
    ← hw, show (Fin.cons 0 (0 : Fin nN → ℝ) : Fin (nN + 1) → ℝ) = 0 from by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,
    disp_zero, mul_div_cancel₀ _ hεc, mul_div_cancel₀ _ hεc, neg_smul, add_smul]
  abel

/-- **The legs stay within `(Ls + ‖ν‖) · λ · max 0 (τ m)` of `F ∘ Ψ`**, given the shift bound
`‖GWs − GW‖ ≤ Ls · (z₀ + dep)` (`G` Lipschitz near the leg, and the shifted base
`W + (z₀ + dep) • v`). -/
theorem norm_leg_sub_le (hD : Good D tlo thi) (hlam : 0 ≤ D.lam) {ν : ℝ → Fin d → ℝ}
    {A Lν Ls : ℝ} (hLs0 : 0 ≤ Ls)
    (hcons : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
      ∀ (a : ℝ) (w : Fin nN → ℝ), |a| ≤ A → ‖w‖ ≤ 1 →
        D.disp t m (Fin.cons a w) = D.disp t m (Fin.cons 0 w) + (D.εc * a) • ν t)
    (hconsS : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
      ∀ (ρ a : ℝ) (w : Fin nN → ℝ), |a| ≤ A → ‖w‖ ≤ 1 →
        D.dispS t m ρ (Fin.cons a w) = D.dispS t m ρ (Fin.cons 0 w) + (D.εc * a) • ν t)
    {t : ℝ} (htI : t ∈ Icc tlo thi) (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) (hν : ‖ν t‖ ≤ Lν)
    {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    (hz0 : |D.z0 t m ‖z‖ / D.εc| ≤ A) (hdep : |-D.dep t / D.εc| ≤ A)
    (hshift : ‖D.GWs t m ‖z‖ - D.GW t m‖ ≤ Ls * (D.z0 t m ‖z‖ + D.dep t)) :
    ‖D.Q t m z - D.Fψ t m z‖ ≤ (Ls + Lν) * (D.lam * max 0 (D.τ m)) := by
  rw [leg_sub_eq hD hcons hconsS htI ht hm hz hz0 hdep]
  obtain ⟨h0, h1⟩ := z0_add_dep_mem hD hlam t m ‖z‖
  have hLν : 0 ≤ Lν := (norm_nonneg _).trans hν
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have hsum : 0 ≤ Ls + Lν := add_nonneg hLs0 hLν
  nlinarith [mul_le_mul_of_nonneg_left h1 hsum, mul_le_mul_of_nonneg_left hν h0]

end Data

end AdmissiblePrescribable.SBox
