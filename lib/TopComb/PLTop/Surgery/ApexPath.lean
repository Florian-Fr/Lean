module

public import TopComb.PLTop.Surgery.ChartPush

@[expose] public section

/-!
# The apex path, avoiding extra hyperplanes (C1♭)

`exists_good_path_avoid` (`PLTop/Whitney/Path.lean`) and `exists_pushoff_margin_avoid`
(`ChartPush.lean`) take an extra finite family of affine functionals `g'` that must not vanish at
the apex `c` (when non-constant). C1♭ uses them for the open conditions of `GBase.exists_gbase`:
the apex off the line `v_X v_Y`, and `c − v_X ∉ span β_X`, `v_Y − c ∉ span β_Y`. This file
provides the functionals: `exists_affine_vanishing'`, `inj_of_not_mem_range`,
`indep_of_not_mem_span`.
-/

noncomputable section

open Set Filter Topology Metric Module Matrix

namespace TopComb

variable {p q d : ℕ}

/-- The affine functional of a proper affine subspace: zero on it, with non-zero linear part. -/
theorem exists_affine_vanishing' {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} (hV : V ≠ ⊤)
    (v : Fin n → ℝ) : ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 ∧
      ∀ x, x - v ∈ V → g x = 0 := by
  obtain ⟨f, hf0, hfV⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hV)
  set g : (Fin n → ℝ) →ᴬ[ℝ] ℝ := (LinearMap.toContinuousLinearMap f).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (-f v) with hg
  have hgx : ∀ x, g x = f x - f v := fun x => by simp [hg, sub_eq_add_neg]
  refine ⟨g, ?_, fun x hx => ?_⟩
  · intro h
    apply hf0
    refine LinearMap.ext fun x => ?_
    have h2 := (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ).linear_apply_vsub x 0
    rw [h] at h2
    have h3 : g x - g 0 = 0 := by simpa using h2.symm
    rw [hgx, hgx, map_zero] at h3
    simpa using h3
  · have := hfV hx
    simp only [LinearMap.mem_ker, map_sub] at this
    rw [hgx, this]

/-- An apex off `v + range β` gives the injectivity hypothesis of `GBase.exists_gbase`. -/
theorem inj_of_not_mem_range {n k : ℕ} {β : Matrix (Fin n) (Fin k) ℝ}
    (hβ : Function.Injective β.mulVec) {w : Fin n → ℝ}
    (hw : w ∉ LinearMap.range (Matrix.mulVecLin β)) :
    ∀ (z : Fin k → ℝ) (a : ℝ), β *ᵥ z + a • w = 0 → z = 0 ∧ a = 0 := by
  intro z a h
  have ha : a = 0 := by
    by_contra ha
    apply hw
    refine ⟨-a⁻¹ • z, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    have : β *ᵥ z = -(a • w) := eq_neg_of_add_eq_zero_left h
    rw [this, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ ha, one_smul]
  subst ha
  refine ⟨hβ (by simpa using h), rfl⟩

/-- An apex off the line through `v_X ≠ v_Y` gives the independence hypothesis of
`GBase.exists_gbase`. -/
theorem indep_of_not_mem_span {n : ℕ} {vX c vY : Fin n → ℝ} (hXY : vX ≠ vY)
    (hc : c - vX ∉ Submodule.span ℝ {vY - vX}) :
    ∀ a b : ℝ, a • (c - vX) + b • (vY - c) = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have e : (a - b) • (c - vX) = -(b • (vY - vX)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← h]; module
  by_cases hab : a - b = 0
  · rw [hab, zero_smul, zero_eq_neg, smul_eq_zero] at e
    rcases e with hb | he
    · exact ⟨by linarith, hb⟩
    · exact absurd (sub_eq_zero.1 he).symm hXY
  · exfalso
    apply hc
    have : c - vX = (a - b)⁻¹ • ((a - b) • (c - vX)) := by
      rw [smul_smul, inv_mul_cancel₀ hab, one_smul]
    rw [this, e]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

end TopComb
