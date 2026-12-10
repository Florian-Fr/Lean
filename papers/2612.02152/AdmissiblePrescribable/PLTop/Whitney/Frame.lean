module

public import AdmissiblePrescribable.PLTop.IntOrient

@[expose] public section

/-!
# Orientation of the push-off frame (C2♭)

The pushed core of the Whitney move is `λ_G(s) + ε n₀(s) + Σ yᵢ nᵢ(s)` for a `p`-frame
`N(s) = [n₀ | … | n_{p-1}]` complementary to `G` along the path. At `X` it must be
`AFX ∘ [-e | H]` (the `F`-sheet behind `X`), and at `Y` it must be `AFY ∘ [e | H]` (beyond `Y`).
Along the path, `sign₂ N L` (`L` the linear part of `G` in force) cannot change. So the two ends
must have the same `sign₂` against `G`.

`sign₂_comp_left`: `sign₂ (A ∘ T) B = sdet T * sign₂ A B`.

`sign₂_ends_eq`: if `sign₂ AFX AGX = - sign₂ AFY AGY` and `sdet T_X = - sdet T_Y`, then
`sign₂ (AFX ∘ T_X) AGX = sign₂ (AFY ∘ T_Y) AGY`. With `T_X = [-e | H]` and `T_Y = [e | H]` this is
exactly where the opposite-sign hypothesis of [AMSW21, Lem. 2.1(b)] enters the Whitney move.
-/

noncomputable section

namespace AdmissiblePrescribable

variable {d : ℕ}

/-- `sign₂` under a change of frame of the first sheet. -/
theorem sign₂_comp_left {p q : ℕ} (A : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (B : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (T : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    sign₂ (A ∘ₗ T) B = sdet T * sign₂ A B := by
  obtain ⟨c, hc, h2⟩ := exists_sheetSign_two (d := d) p q
  have h := sheetSign_comp (d := d) [(⟨q, B⟩ : Block d)] [] A T
  simp only [List.singleton_append] at h
  rw [h2, h2] at h
  rcases hc with rfl | rfl
  · simpa using h
  · have := congrArg Neg.neg h
    simpa [neg_mul, mul_neg] using this

/-- **The ends of the push-off frame are compatible** exactly when the 2-intersection signs at
`X` and `Y` are opposite. -/
theorem sign₂_ends_eq {p q : ℕ} {AFX AFY : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {AGX AGY : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hs : sign₂ AFX AGX = -sign₂ AFY AGY)
    {TX TY : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)} (hT : sdet TX = -sdet TY) :
    sign₂ (AFX ∘ₗ TX) AGX = sign₂ (AFY ∘ₗ TY) AGY := by
  rw [sign₂_comp_left, sign₂_comp_left, hs, hT]
  ring

/-- The reflection of coordinate `i`. -/
def reflectCoord {p : ℕ} (i : Fin p) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (Function.update (1 : Fin p → ℝ) i (-1)))

theorem reflectCoord_apply {p : ℕ} (i : Fin p) (v : Fin p → ℝ) :
    reflectCoord i v = Function.update v i (-v i) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [reflectCoord, Matrix.mulVec_diagonal]
  · simp [reflectCoord, Matrix.mulVec_diagonal, hk]

theorem sdet_comp_reflectCoord {p : ℕ} (T : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (i : Fin p) :
    sdet (T ∘ₗ reflectCoord i) = -sdet T := by
  unfold sdet
  rw [LinearMap.det_comp, reflectCoord, LinearMap.det_toLin', Matrix.det_diagonal,
    Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Pi.one_apply, Finset.prod_const_one, mul_one, mul_neg, Left.sign_neg,
    SignType.coe_neg]

/-- The push-off frames at the two ends: `T_Y = [e | H]` and `T_X = T_Y ∘ (reflect the first
coordinate) = [-e | H]`. Their `sign₂` against `G` agree iff the 2-intersection signs are
opposite. -/
theorem sign₂_pushoff_ends_eq {p q : ℕ} {AFX AFY : (Fin p → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {AGX AGY : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hs : sign₂ AFX AGX = -sign₂ AFY AGY)
    (T : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (i : Fin p) :
    sign₂ (AFX ∘ₗ (T ∘ₗ reflectCoord i)) AGX = sign₂ (AFY ∘ₗ T) AGY :=
  sign₂_ends_eq hs (sdet_comp_reflectCoord T i)

end AdmissiblePrescribable
