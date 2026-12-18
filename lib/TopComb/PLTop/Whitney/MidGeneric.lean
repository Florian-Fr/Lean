module

public import TopComb.PLTop.Whitney.MidCols
public import TopComb.PLTop.Whitney.RailCore

@[expose] public section

/-!
# The pointwise condition in the middle of the core

In the middle of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) the
rails are `A₀ = α` (the arc of `F`), the segment rail `A₁ t = c' + (t - t₃) e'` of a parameter
`π = (c', e')`, and the slab rails `A₂`, `A₃ = A₂ + 2μ ñ` (`midRail`,
`PLTop/Whitney/MidIndep.lean`). The frame is `Mb + κ colMap v`: on the edge `σ = 0` it is the box
frame `D t` of `F`, on the edge `σ = 2` the tail of the slab frame `Nt t`, and the correction
factor `κ` vanishes exactly there.

`exists_generic_mid`: for `π` in any given ball, outside finitely many further given sets of
dimension `< 2 dim V`, and for suitable columns `v`, the pointwise condition of `injOn_railTube`
(`PLTop/Whitney/RailTube.lean`) holds at every point of the open middle `τ₀ < t < τ_N` with
`σ ≤ 2` (the band `[2, 3]` is the slab, `slab_frameMap_eq_zero`). The three cases:
* `σ = 0`: the mixtures of `α`-slopes are transverse to `D t` (`mix_transverse`) and `A₁ - α`
  avoids their span for generic `π` (`exists_bad_rail`, `frameMap_eq_zero_of_notMem`);
* `σ = 2`: the mixtures of `A₂`-slopes are transverse to the slab frame and `A₁ - A₂` avoids
  their span for generic `π` (`exists_bad_rail`, `frameMap_mix_eq_zero`);
* `0 < σ < 2`: the two directions of the core are independent for generic `π`
  (`exists_bad_mid_indep`) and generic columns do the rest (`exists_strata_cols`,
  `PLTop/Whitney/MidCols.lean`).
-/

noncomputable section

open Set Metric Module Matrix
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem finrank_pair (d : ℕ) : finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2 * d := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]; ring

theorem abs_eC_le (j : ℕ) : |eC j| ≤ 1 := by unfold eC; split_ifs <;> norm_num

omit [NormedSpace ℝ V] in
theorem norm_midRho_sub_le {α A₂ A₃ : ℝ → V} {L t t' : ℝ}
    (h : ‖α t - α t'‖ ≤ L * |t - t'| ∧ ‖A₂ t - A₂ t'‖ ≤ L * |t - t'| ∧
      ‖A₃ t - A₃ t'‖ ≤ L * |t - t'|) (j : ℕ) :
    ‖midRho α A₂ A₃ j t - midRho α A₂ A₃ j t'‖ ≤ 2 * L * |t - t'| := by
  obtain ⟨h1, h2, h3⟩ := h
  have : 0 ≤ L * |t - t'| := (norm_nonneg _).trans h1
  unfold midRho
  split_ifs
  · rw [show -α t - -α t' = -(α t - α t') by abel, norm_neg]; linarith
  · linarith
  · rw [show A₃ t - A₂ t - (A₃ t' - A₂ t') = (A₃ t - A₃ t') - (A₂ t - A₂ t') by abel]
    exact (norm_sub_le _ _).trans (by linarith)

omit [NormedSpace ℝ V] in
theorem norm_midRho_le {α A₂ A₃ : ℝ → V} {C t : ℝ} (h : ‖α t‖ ≤ C ∧ ‖A₂ t‖ ≤ C ∧ ‖A₃ t‖ ≤ C)
    (j : ℕ) : ‖midRho α A₂ A₃ j t‖ ≤ 2 * C := by
  obtain ⟨h1, h2, h3⟩ := h
  have : 0 ≤ C := (norm_nonneg _).trans h1
  unfold midRho
  split_ifs
  · rw [norm_neg]; linarith
  · linarith
  · exact (norm_sub_le _ _).trans (by linarith)

theorem tent_neg_one : tent (-1) = 0 := by simp [tent]

theorem tent_one : tent 1 = 0 := by simp [tent]

/-- **The pointwise condition in the middle of the core.** See the module docstring. -/
theorem exists_generic_mid {d p' : ℕ} (hp' : 1 ≤ p') (hdim : p' + 4 ≤ d) {N : ℕ} {τ : ℕ → ℝ}
    {g : ℝ} (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    {α A₂ A₃ : ℝ → Fin d → ℝ} {a : ℕ → ℕ → Fin d → ℝ} {t₃ L C μ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hμ : 0 < μ)
    (hα : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), α x = α (τ k) + (x - τ k) • a k 0)
    (hLip : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ‖α t - α t'‖ ≤ L * |t - t'| ∧
      ‖A₂ t - A₂ t'‖ ≤ L * |t - t'| ∧ ‖A₃ t - A₃ t'‖ ≤ L * |t - t'|)
    (hB : ∀ t ∈ Icc (τ 0) (τ N), ‖α t‖ ≤ C ∧ ‖A₂ t‖ ≤ C ∧ ‖A₃ t‖ ≤ C ∧ |t - t₃| ≤ C)
    (ha : ∀ k < N, ∀ i ≤ 3, ‖a k i‖ ≤ C) (hsep : ∀ t ∈ Icc (τ 0) (τ N), A₂ t ≠ α t)
    {D : ℝ → (Fin p' → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hDL : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ∀ z,
      ‖D t z - D t' z‖ ≤ L * |t - t'| * ‖z‖)
    (hDb : ∀ t ∈ Icc (τ 0) (τ N), ∀ z, ‖D t z‖ ≤ C * ‖z‖) {r : ℝ} (hr : 0 < r)
    (htr : ∀ t ∈ Icc (τ 0) (τ N), ∀ t₁ t₂ : ℝ, |t₁ - t| < r → |t₂ - t| < r → t₁ ≠ t₂ →
      ∀ (v : ℝ) (w : Fin p' → ℝ), v • (α t₂ - α t₁) + D t w = 0 → v = 0 ∧ w = 0)
    {Nt : ℝ → Matrix (Fin d) (Fin (p' + 1)) ℝ}
    (hNL : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ∀ z,
      ‖Nt t *ᵥ z - Nt t' *ᵥ z‖ ≤ L * |t - t'| * ‖z‖)
    (hNb : ∀ t ∈ Icc (τ 0) (τ N), ∀ z, ‖Nt t *ᵥ z‖ ≤ C * ‖z‖)
    (hA₃ : ∀ t ∈ Icc (τ 0) (τ N), A₃ t - A₂ t = (2 * μ) • (Nt t *ᵥ Pi.single 0 1))
    (h2inj : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (z : Fin (p' + 1) → ℝ),
        v • (θ • a k 2 + (1 - θ) • a k' 2) + Nt t *ᵥ z = 0 → v = 0 ∧ z = 0)
    {Mb : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] (Fin d → ℝ)} {κ : ℝ × ℝ → ℝ}
    (hM0 : ∀ t, Mb (t, 0) = D t) (hM2 : ∀ t, Mb (t, 2) = tailFrame (Nt t))
    (hκ0 : ∀ t, κ (t, 0) = 0) (hκ2 : ∀ t, κ (t, 2) = 0)
    (hκne : ∀ t ∈ Ioo (τ 0) (τ N), ∀ σ ∈ Ioo (0 : ℝ) 2, κ (t, σ) ≠ 0)
    (hM : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2,
      ∀ b' ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2, ‖Mb b - Mb b'‖ ≤ L * dist b b')
    (hMb : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2, ‖Mb b‖ ≤ C)
    (hκ : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2,
      ∀ b' ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2, |κ b - κ b'| ≤ L * dist b b')
    (hκb : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) 2, |κ b| ≤ C)
    {ι : Type*} [Finite ι] {Bx : ι → Set ((Fin d → ℝ) × (Fin d → ℝ))}
    (hBx : ∀ i, dimH (Bx i) < (2 * d : ℕ)) (π₀ : (Fin d → ℝ) × (Fin d → ℝ)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ π ∈ ball π₀ ρ, (∀ i, π ∉ Bx i) ∧ ∃ v : Fin p' → Fin d → ℝ,
      ∀ k < N, ∀ k' < N, ∀ j : ℕ, j < 3 → ∀ j' : ℕ, j' < 3 → ¬ (j = 2 ∧ j' = 2) →
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)), t ∈ Ioo (τ 0) (τ N) →
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ w z,
        frameMap (θ • railS 3 (midSlope a π) k σ + (1 - θ) • railS 3 (midSlope a π) k' σ)
          (θ' • railU (midRail α A₂ A₃ t₃ π) j t + (1 - θ') • railU (midRail α A₂ A₃ t₃ π) j' t)
          (Mb (t, σ) + κ (t, σ) • colMap v) w z = 0 → w = 0 ∧ z = 0 := by
  classical
  have hτm : ∀ k ≤ N, τ k ∈ Icc (τ 0) (τ N) := fun k hk =>
    ⟨tau_mono hgap hg (Nat.zero_le k) hk, tau_mono hgap hg hk le_rfl⟩
  have hpI : ∀ k < N, ∀ t ∈ Icc (τ k) (τ (k + 1)), t ∈ Icc (τ 0) (τ N) := fun k hk t ht =>
    ⟨(hτm k hk.le).1.trans ht.1, ht.2.trans (hτm (k + 1) hk).2⟩
  -- the mixtures of `α`-slopes are transverse to the box frame
  have htrans : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (w : Fin p' → ℝ),
        v • (θ • a k 0 + (1 - θ) • a k' 0) + D t w = 0 → v = 0 ∧ w = 0 :=
    fun k hk k' hk' t ht θ hθ v w h =>
      mix_transverse (D := ((D t : (Fin p' → ℝ) →L[ℝ] (Fin d → ℝ)) :
        (Fin p' → ℝ) →ₗ[ℝ] (Fin d → ℝ))) (a := fun k => a k 0) hg hr hgap hα
        (fun t₁ t₂ h1 h2 h3 v w h => htr t (hpI k hk t ht.1) t₁ t₂ h1 h2 h3 v w h)
        hk hk' ht.1 ht.2 hθ v w h
  have hmix0 : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, θ • a k 0 + (1 - θ) • a k' 0 ≠ 0 :=
    fun k hk k' hk' t ht θ hθ h0 => one_ne_zero
      (htrans k hk k' hk' t ht θ hθ 1 0 (by rw [one_smul, h0, map_zero, add_zero])).1
  have hmix2 : ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ θ ∈ Icc (0 : ℝ) 1, θ • a k 2 + (1 - θ) • a k' 2 ≠ 0 :=
    fun k hk k' hk' t ht θ hθ h0 => one_ne_zero
      (h2inj k hk k' hk' t ht θ hθ 1 0 (by rw [one_smul, h0, Matrix.mulVec_zero, add_zero])).1
  -- the bad parameters
  obtain ⟨B₁, hB₁, hπ₁⟩ := exists_bad_mid_indep (t₃ := t₃) hg hgap hL hC hLip hB ha hmix0 hmix2
    hsep
  obtain ⟨B₂, hB₂, hπ₂⟩ := exists_bad_rail (q := α)
    (M := fun t => ((D t : (Fin p' → ℝ) →L[ℝ] (Fin d → ℝ)) : (Fin p' → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
    (c := fun k => a k 0) hg hgap hL hC (fun t ht t' ht' => (hLip t ht t' ht').1) hDL hDb t₃
  obtain ⟨B₃, hB₃, hπ₃⟩ := exists_bad_rail (q := A₂) (M := fun t => Matrix.toLin' (Nt t))
    (c := fun k => a k 2) hg hgap hL hC (fun t ht t' ht' => (hLip t ht t' ht').2.1)
    (fun t ht t' ht' z => by simpa using hNL t ht t' ht' z)
    (fun t ht z => by simpa using hNb t ht z) t₃
  have hfr : finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2 * d := finrank_pair d
  have hfd : finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  let Bs : Fin 3 ⊕ ι → Set ((Fin d → ℝ) × (Fin d → ℝ)) := Sum.elim ![B₁, B₂, B₃] Bx
  obtain ⟨π, hπb, hπB⟩ := exists_mem_ball_notMem (B := Bs) (fun i => by
      rw [hfr]
      rcases i with i | i
      · fin_cases i
        · refine lt_of_le_of_lt hB₁ ?_
          rw [hfd]; exact_mod_cast (show d + 4 < 2 * d by omega)
        · refine lt_of_le_of_lt hB₂ ?_
          rw [hfd, Module.finrank_fin_fun]; exact_mod_cast (show d + p' + 2 < 2 * d by omega)
        · refine lt_of_le_of_lt hB₃ ?_
          rw [hfd, Module.finrank_fin_fun]
          exact_mod_cast (show d + (p' + 1) + 2 < 2 * d by omega)
      · exact hBx i) π₀ hρ
  have hπ1 : π ∉ B₁ := hπB (Sum.inl 0)
  have hπ2 : π ∉ B₂ := hπB (Sum.inl 1)
  have hπ3 : π ∉ B₃ := hπB (Sum.inl 2)
  refine ⟨π, hπb, fun i => hπB (Sum.inr i), ?_⟩
  -- the columns
  set L' := slopeBound 3 N (midSlope a π) + ‖π.2‖ + 3 * L with hL'
  set C' := ‖π.1‖ + (C + 1) * ‖π.2‖ + 3 * C with hC'
  have hsb := slopeBound_nonneg (n := 3) (N := N) (a := midSlope a π)
  have h22 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  obtain ⟨v, hv⟩ := exists_strata_cols (V := Fin d → ℝ) (p' := p') (N := N) (J := 2)
    (by rw [hfd]; omega) hg hgap (sl := fun k σ => railS 3 (midSlope a π) k σ)
    (u := fun j t => railU (midRail α A₂ A₃ t₃ π) j t) (Mb := Mb) (κ := κ) (L := L') (C := C')
    (by positivity) (by positivity)
    (fun k hk σ _ σ' _ => (norm_railS_sub_le (n := 3) (a := midSlope a π) hk σ σ').trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg π.2]) (abs_nonneg _)))
    (fun k hk σ _ => by
      rw [railS_midSlope]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _)]
      have h1 := norm_restS_le (ha k hk) σ
      have h2 := tent_le_one (σ - 1)
      nlinarith [norm_nonneg π.1, norm_nonneg π.2])
    (fun k hk j hj t ht t' ht' => by
      rw [railU_midRail α A₂ A₃ t₃ π (by omega), railU_midRail α A₂ A₃ t₃ π (by omega)]
      have e : eC j • π.1 + (eC j * (t - t₃)) • π.2 + midRho α A₂ A₃ j t -
          (eC j • π.1 + (eC j * (t' - t₃)) • π.2 + midRho α A₂ A₃ j t') =
          (eC j * (t - t')) • π.2 + (midRho α A₂ A₃ j t - midRho α A₂ A₃ j t') := by
        rw [show eC j * (t - t') = eC j * (t - t₃) - eC j * (t' - t₃) by ring, sub_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_midRho_sub_le (hLip t (hpI k hk t ht) t' (hpI k hk t' ht')) j
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h2 := abs_eC_le j
      have h3 : |eC j| * |t - t'| * ‖π.2‖ ≤ |t - t'| * ‖π.2‖ := by
        have := mul_nonneg (abs_nonneg (t - t')) (norm_nonneg π.2)
        nlinarith
      have h4 : L' * |t - t'| = slopeBound 3 N (midSlope a π) * |t - t'| +
          |t - t'| * ‖π.2‖ + 3 * L * |t - t'| := by rw [hL']; ring
      have h5 := mul_nonneg hsb (abs_nonneg (t - t'))
      have h6 := mul_nonneg hL (abs_nonneg (t - t'))
      linarith)
    (fun k hk j hj t ht => by
      rw [railU_midRail α A₂ A₃ t₃ π (by omega)]
      obtain ⟨h1, h2, h3, h4⟩ := hB t (hpI k hk t ht)
      have h5 := norm_midRho_le ⟨h1, h2, h3⟩ j
      have h6 := abs_eC_le j
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have h7 : |eC j| * ‖π.1‖ ≤ ‖π.1‖ := by nlinarith [norm_nonneg π.1]
      have h8 : |eC j| * |t - t₃| ≤ C := by nlinarith [abs_nonneg (eC j), abs_nonneg (t - t₃)]
      have h9 : |eC j| * |t - t₃| * ‖π.2‖ ≤ C * ‖π.2‖ :=
        mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
      have h10 : C' = ‖π.1‖ + C * ‖π.2‖ + ‖π.2‖ + 3 * C := by rw [hC']; ring
      linarith [norm_nonneg π.2])
    (fun k hk b hb b' hb' => by
      rw [h22] at hb hb'
      exact (hM k hk b hb b' hb').trans (mul_le_mul_of_nonneg_right (by
        linarith [norm_nonneg π.2]) dist_nonneg))
    (fun k hk b hb => by
      rw [h22] at hb
      exact (hMb k hk b hb).trans (by nlinarith [norm_nonneg π.1, norm_nonneg π.2]))
    (fun k hk b hb b' hb' => by
      rw [h22] at hb hb'
      exact (hκ k hk b hb b' hb').trans (mul_le_mul_of_nonneg_right (by
        linarith [norm_nonneg π.2]) dist_nonneg))
    (fun k hk b hb => by
      rw [h22] at hb
      exact (hκb k hk b hb).trans (by nlinarith [norm_nonneg π.1, norm_nonneg π.2]))
  refine ⟨v, fun k hk k' hk' j hj j' hj' hjj t ht htI σ hσ θ hθ θ' hθ' w z hwz => ?_⟩
  have hσ0 : 0 ≤ σ := (Nat.cast_nonneg j).trans hσ.1.1
  have hσ2 : σ ≤ 2 := by
    by_cases hj2 : j ≤ 1
    · have : (j : ℝ) ≤ 1 := by exact_mod_cast hj2
      linarith [hσ.1.2]
    · have hj'1 : j' ≤ 1 := by omega
      have : (j' : ℝ) ≤ 1 := by exact_mod_cast hj'1
      linarith [hσ.2.2]
  rcases hσ0.lt_or_eq with hσ0 | hσ0
  · rcases hσ2.lt_or_eq with hσ2 | hσ2
    · -- the open bands: generic columns
      have hjl : j < 2 := by
        have : (j : ℝ) < 2 := lt_of_le_of_lt hσ.1.1 hσ2
        exact_mod_cast this
      have hj'l : j' < 2 := by
        have : (j' : ℝ) < 2 := lt_of_le_of_lt hσ.2.1 hσ2
        exact_mod_cast this
      exact hv k hk k' hk' j hjl j' hj'l t ht σ hσ θ hθ θ' hθ'
        (hπ₁ π hπ1 k hk k' hk' j hjl j' hj'l t ht σ hσ θ hθ θ' hθ')
        (hκne t htI σ ⟨hσ0, hσ2⟩) w z hwz
    · -- the edge `σ = 2`
      subst hσ2
      have hjs : (j = 1 ∧ j' = 1) ∨ (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) := by
        have a1 : (j : ℝ) ≤ 2 := hσ.1.1
        have a2 : (1 : ℝ) ≤ j := by linarith [hσ.1.2]
        have b1 : (j' : ℝ) ≤ 2 := hσ.2.1
        have b2 : (1 : ℝ) ≤ j' := by linarith [hσ.2.2]
        have : j ≤ 2 := by exact_mod_cast a1
        have : 1 ≤ j := by exact_mod_cast a2
        have : j' ≤ 2 := by exact_mod_cast b1
        have : 1 ≤ j' := by exact_mod_cast b2
        omega
      have hS : ∀ k, railS 3 (midSlope a π) k 2 = a k 2 := fun k => by
        rw [railS_midSlope, restS_two, show (2 : ℝ) - 1 = 1 by norm_num, tent_one, zero_smul,
          zero_add]
      have hFr : Mb (t, 2) + κ (t, 2) • colMap v = tailFrame (Nt t) := by
        rw [hM2, hκ2, zero_smul, add_zero]
      rw [hS, hS, hFr] at hwz
      have htI' := hpI k hk t ht.1
      set c := A₂ t - (π.1 + (t - t₃) • π.2) with hc
      set e := (2 * μ) • (Nt t *ᵥ Pi.single 0 1) with he
      have hU1 : railU (midRail α A₂ A₃ t₃ π) 1 t = c := rfl
      have hU2 : railU (midRail α A₂ A₃ t₃ π) 2 t = e := hA₃ t htI'
      have hinj : ∀ v z, frameMap (θ • a k 2 + (1 - θ) • a k' 2) e (tailFrame (Nt t)) v z = 0 →
          v = 0 ∧ z = 0 := by
        intro v z h
        unfold frameMap at h
        rw [tailFrame_apply] at h
        have e1 : v.1 • (θ • a k 2 + (1 - θ) • a k' 2) + v.2 • e + Nt t *ᵥ Fin.cons 0 z =
            v.1 • (θ • a k 2 + (1 - θ) • a k' 2) + Nt t *ᵥ Fin.cons (2 * μ * v.2) z := by
          rw [cons_eq_single_add (2 * μ * v.2) z, Matrix.mulVec_add, Matrix.mulVec_smul, he]
          module
        rw [e1] at h
        obtain ⟨h1, h2⟩ := h2inj k hk k' hk' t ht θ hθ _ _ h
        have h3 : 2 * μ * v.2 = 0 := by simpa using congrFun h2 0
        have h4 : v.2 = 0 := by
          rcases mul_eq_zero.1 h3 with h | h
          · linarith
          · exact h
        refine ⟨Prod.ext h1 h4, funext fun i => by simpa using congrFun h2 i.succ⟩
      have hcne : ∀ (a' b : ℝ) (z : Fin p' → ℝ),
          c ≠ a' • (θ • a k 2 + (1 - θ) • a k' 2) + b • e + tailFrame (Nt t) z := by
        intro a' b z hcz
        apply hπ₃ π hπ3 k hk k' hk' t ht θ hθ (-a') (Fin.cons (-(2 * μ * b)) (-z))
        change π.1 + (t - t₃) • π.2 - A₂ t = -a' • (θ • a k 2 + (1 - θ) • a k' 2) +
          Matrix.toLin' (Nt t) (Fin.cons (-(2 * μ * b)) (-z))
        rw [Matrix.toLin'_apply, cons_eq_single_add, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [tailFrame_apply] at hcz
        have : (Fin.cons 0 (-z) : Fin (p' + 1) → ℝ) = -Fin.cons 0 z := by
          funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
        rw [this, Matrix.mulVec_neg]
        have e2 : π.1 + (t - t₃) • π.2 - A₂ t = -c := by rw [hc]; abel
        rw [e2, hcz, he, smul_smul]
        module
      rcases hjs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hU1, mix_self] at hwz
        exact frameMap_mix_eq_zero hinj hcne 1 (by rwa [one_smul, sub_self, zero_smul, add_zero])
      · rw [hU1, hU2] at hwz
        exact frameMap_mix_eq_zero hinj hcne θ' hwz
      · rw [hU1, hU2] at hwz
        exact frameMap_mix_eq_zero hinj hcne (1 - θ') (by
          rw [sub_sub_cancel]; rwa [add_comm (θ' • e)] at hwz)
  · -- the edge `σ = 0`
    subst hσ0
    have hj0 : j = 0 := by
      have : (j : ℝ) ≤ 0 := hσ.1.1
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le j)
    have hj'0 : j' = 0 := by
      have : (j' : ℝ) ≤ 0 := hσ.2.1
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le j')
    subst hj0; subst hj'0
    have hS : ∀ k, railS 3 (midSlope a π) k 0 = a k 0 := fun k => by
      rw [railS_midSlope, restS_zero, show (0 : ℝ) - 1 = -1 by norm_num, tent_neg_one, zero_smul,
        zero_add]
    have hFr : Mb (t, 0) + κ (t, 0) • colMap v = D t := by
      rw [hM0, hκ0, zero_smul, add_zero]
    rw [hS, hS, hFr, mix_self] at hwz
    exact frameMap_eq_zero_of_notMem (fun v z h => htrans k hk k' hk' t ht θ hθ v z h)
      (fun v z h => hπ₂ π hπ2 k hk k' hk' t ht θ hθ v z h) hwz

end InjMove

end TopComb
