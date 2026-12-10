module

public import AdmissiblePrescribable.PLTop.Surgery.GBase

@[expose] public section

/-!
# The `G`-domain base along the straight segment (C1♭ for `q = d − 2`)

`GBase.exists_gbase` with the straight path `lineMap v_X v_Y` instead of `apexPath v_X c v_Y`:
no bend, `Ψ x = v_X + [Q₀ | d₁] Φ x` with `d₁ = v_Y − v_X` and `Φ` the shear twist from
`Q₀ = [β_X | R₁]` to `[β_Y | R₂]`. The apex conditions of `exists_gbase` are replaced by the
independence of `[β_X | d₁]` and `[β_Y | d₁]`, which follows from
`AGX (v_Y − v_X) ∉ range AFX` (resp. at `Y`), since `AGX ∘ β_X = AFX ∘ α_X`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace GBase

variable {q : ℕ}

/-- **The `G`-domain base along the straight segment.** -/
theorem exists_gbase_straight {n k r : ℕ} (hn : n + 1 = q) (hkr : k + r = n) (hr : 0 < r)
    {vX vY : Fin q → ℝ} {βX βY : Matrix (Fin q) (Fin k) ℝ}
    (hX : ∀ (z : Fin k → ℝ) (a : ℝ), βX *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    (hY : ∀ (z : Fin k → ℝ) (a : ℝ), βY *ᵥ z + a • (vY - vX) = 0 → z = 0 ∧ a = 0)
    {lo hi : ℝ} (hlh : lo < hi) :
    ∃ R₁ R₂ : Matrix (Fin q) (Fin r) ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ Ψ : (Fin q → ℝ) → Fin q → ℝ, TauCeti.IsPiecewiseAffineOn Ψ univ ∧
        Function.Injective Ψ ∧ (∀ s, Ψ (Shear.ι hn s 0) = AffineMap.lineMap vX vY s) ∧
        (∀ s z, ‖z‖ ≤ ε → dist (Ψ (Shear.ι hn s z)) (AffineMap.lineMap vX vY s) ≤ K * ε) ∧
        (∀ s z, s ≤ lo → ‖z‖ ≤ ε →
          Ψ (Shear.ι hn s z) = AffineMap.lineMap vX vY s + catC hkr βX R₁ *ᵥ z) ∧
        ∀ s z, hi ≤ s → ‖z‖ ≤ ε →
          Ψ (Shear.ι hn s z) = AffineMap.lineMap vX vY s + catC hkr βY R₂ *ᵥ z := by
  classical
  set d₁ : Fin q → ℝ := vY - vX
  obtain ⟨R₁, hR₁⟩ := exists_compl_det_pos hkr hn hr (B := βX) (e := d₁) hX
  obtain ⟨R₂, hR₂⟩ := exists_compl_det_pos hkr hn hr (B := βY) (e := d₁) hY
  set Q₀ := catC hkr βX R₁
  set P := catC hkr βY R₂
  have hn0 : 0 < n := by omega
  obtain ⟨ε₁, hε₁, K₁, hK₁, htw⟩ := Shear.exists_twist hn hn0 hR₁ hR₂ hlh
  set M := blk hn Q₀ (colOf d₁)
  have hMdet : M.det ≠ 0 := hR₁.ne'
  obtain ⟨CM, hCM, hCMb⟩ := exists_mulVec_bound M
  have hline : ∀ s : ℝ, AffineMap.lineMap (k := ℝ) vX vY s = vX + s • d₁ := fun s => by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  refine ⟨R₁, R₂, ε₁, hε₁, CM * (K₁ + 1), by positivity, fun ε hε => ?_⟩
  obtain ⟨Φ, hΦpl, hΦbij, hΦd, hΦlo, hΦ0, hΦhi⟩ := htw ε hε
  set Ψ : (Fin q → ℝ) → Fin q → ℝ := fun x => vX + M *ᵥ Φ x
  refine ⟨Ψ, ?_, ?_, fun s => ?_, fun s z hz => ?_, fun s z hs hz => ?_, fun s z hs hz => ?_⟩
  · have hA : TauCeti.IsPiecewiseAffineOn (fun x : Fin q → ℝ => vX + M *ᵥ x) univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ (Fin q → ℝ) vX) univ |>.congr fun x _ => by
            simp [add_comm]
    exact hA.comp hΦpl (mapsTo_univ _ _)
  · have hMinj : Function.Injective M.mulVec :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hMdet))
    intro x x' hxx
    exact hΦbij.1 (hMinj (add_left_cancel hxx))
  · simp only [Ψ, hΦ0, hline, M]
    rw [Shear.blk_mulVec_ι, mulVec_zero, zero_add]
  · rw [hline, dist_eq_norm]
    have h2 : vX + M *ᵥ Φ (Shear.ι hn s z) - (vX + s • d₁) =
        M *ᵥ (Φ (Shear.ι hn s z) - Shear.ι hn s 0) := by
      rw [mulVec_sub, Shear.blk_mulVec_ι, mulVec_zero, zero_add]; abel
    have h3 : ‖Φ (Shear.ι hn s z) - Shear.ι hn s 0‖ ≤ K₁ * ε + ε := by
      have := hΦd (Shear.ι hn s z)
      have := norm_ι_sub_le hn s z
      calc ‖Φ (Shear.ι hn s z) - Shear.ι hn s 0‖
          = ‖(Φ (Shear.ι hn s z) - Shear.ι hn s z) + (Shear.ι hn s z - Shear.ι hn s 0)‖ := by
            congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    calc ‖Ψ (Shear.ι hn s z) - (vX + s • d₁)‖ = ‖M *ᵥ (Φ (Shear.ι hn s z) - Shear.ι hn s 0)‖ := by
          rw [← h2]
      _ ≤ CM * (K₁ * ε + ε) := (hCMb _).trans (mul_le_mul_of_nonneg_left h3 hCM)
      _ = CM * (K₁ + 1) * ε := by ring
  · simp only [Ψ, hΦlo s z hs, hline, M]
    rw [Shear.blk_mulVec_ι]
    abel
  · simp only [Ψ, hline, M]
    rw [hΦhi s z hs hz]
    abel

end GBase

end AdmissiblePrescribable
