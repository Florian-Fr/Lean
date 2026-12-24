module

public import TopComb.TransformationGroups.KnotSpaceRep
public import TopComb.TransformationGroups.KnotSpaceClass
public import TopComb.TransformationGroups.SmoothKnots.GramTheta

/-!
# Equivariant linear maps of `ℂⁿ`

Let `O(n)`, `n ≥ 2`, act on `ℂⁿ = ℝⁿ × ℝⁿ`.

* `TopComb.linearMap_eq_of_basePair`: an equivariant linear map on `ℂⁿ` is determined by its value
  at the pair `(e₀, e₁)`.
* `TopComb.eq_frameRight_of_equivariant`: the equivariant linear maps `ℂⁿ → ℂⁿ` are the maps
  `z ↦ a z + b z̄`, that is, the right multiplications of `n × 2` matrices by `2 × 2` matrices.
* `TopComb.exists_smul_basePair_eq_of_isometry`: an equivariant linear isometry of `ℂⁿ` carries
  `(e₀, e₁)` to a point of its orbit.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-- **The orbit of `(e₀, e₁)` spans `ℂⁿ`.** -/
theorem linearMap_eq_zero_of_basePair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : FramePair n →ₗ[ℝ] V)
    (h : ∀ g : orthogonalGroup (Fin n) ℝ, D (g • basePair hn) = 0) : D = 0 := by
  -- the reflection in the hyperplane orthogonal to `e₁`
  obtain ⟨r, hr⟩ := exists_smul_reflection (n := n) (e := sigmaE1 hn) (norm_sigmaE1 hn)
  have hr0 : r • sigmaE0 hn = sigmaE0 hn := by
    have h1 := hr (sigmaE0 hn)
    rw [inner_sigmaE1_sigmaE0, mul_zero, zero_smul, sub_eq_zero] at h1
    exact h1.symm
  have hr1 : r • sigmaE1 hn = -sigmaE1 hn := by
    have h1 := hr (sigmaE1 hn)
    rw [inner_sigmaE1_self, mul_one, two_smul, sub_eq_iff_eq_add] at h1
    have h2 : sigmaE1 hn + r • sigmaE1 hn = 0 := by
      have h3 : sigmaE1 hn + (sigmaE1 hn + r • sigmaE1 hn) = sigmaE1 hn + 0 := by
        rw [← add_assoc, ← h1, add_zero]
      exact add_left_cancel h3
    exact (neg_eq_of_add_eq_zero_right h2).symm
  have h1 : ∀ g : orthogonalGroup (Fin n) ℝ, D (g • sigmaE0 hn, 0) = 0 := fun g ↦ by
    have h2 : (2 : ℝ) • ((g • sigmaE0 hn, 0) : FramePair n) =
        g • basePair hn + (g * r) • basePair hn := by
      rw [mul_smul, ← smul_add, basePair_eq]
      refine Prod.ext ?_ ?_
      · change (2 : ℝ) • g • sigmaE0 hn = g • (sigmaE0 hn + r • sigmaE0 hn)
        rw [hr0, smul_add, two_smul]
      · change (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) = g • (sigmaE1 hn + r • sigmaE1 hn)
        rw [hr1, add_neg_cancel, smul_zero, smul_zero]
    have h3 := congrArg D h2
    rw [map_smul, map_add, h, h, add_zero] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h2 : ∀ g : orthogonalGroup (Fin n) ℝ, D (0, g • sigmaE1 hn) = 0 := fun g ↦ by
    have h3 : ((0, g • sigmaE1 hn) : FramePair n) = g • basePair hn - (g • sigmaE0 hn, 0) := by
      rw [basePair_eq]
      exact Prod.ext (sub_self _).symm (sub_zero _).symm
    rw [h3, map_sub, h, h1, sub_zero]
  -- `e₁` and `e₀` are on one orbit
  obtain ⟨p, r', hr', hp⟩ := exists_eq_smul_sigmaE0 hn (sigmaE1 hn)
  have hr'1 : r' = 1 := by
    have h3 := congrArg norm hp
    rwa [norm_smul, norm_sigmaE1, norm_orthogonalGroup_smul, norm_sigmaE0, mul_one,
      Real.norm_of_nonneg hr', eq_comm] at h3
  rw [hr'1, one_smul] at hp
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨g, a, -, ha⟩ := exists_eq_smul_sigmaE0 hn z.1
  obtain ⟨g', b, -, hb⟩ := exists_eq_smul_sigmaE0 hn z.2
  have hz : z = a • ((g • sigmaE0 hn, 0) : FramePair n) +
      b • ((0, (g' * p⁻¹) • sigmaE1 hn) : FramePair n) := by
    refine Prod.ext ?_ ?_
    · change z.1 = a • g • sigmaE0 hn + b • (0 : EuclideanSpace ℝ (Fin n))
      rw [smul_zero, add_zero, ha]
    · change z.2 = a • (0 : EuclideanSpace ℝ (Fin n)) + b • (g' * p⁻¹) • sigmaE1 hn
      rw [smul_zero, zero_add, mul_smul]
      rw [show p⁻¹ • sigmaE1 hn = sigmaE0 hn by rw [hp, inv_smul_smul], hb]
  rw [hz, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero,
    LinearMap.zero_apply]

/-- Two linear maps on `ℂⁿ` that agree on the orbit of `(e₀, e₁)` are equal. -/
theorem linearMap_eq_of_basePair {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D D' : FramePair n →ₗ[ℝ] V}
    (h : ∀ g : orthogonalGroup (Fin n) ℝ, D (g • basePair hn) = D' (g • basePair hn)) :
    D = D' :=
  sub_eq_zero.1 (linearMap_eq_zero_of_basePair hn _ fun g ↦ by
    rw [LinearMap.sub_apply, h, sub_self])

/-- The composite of a pair with `z ↦ a z + b z̄`, as a linear map. -/
def frameRightLinear (a b : ℂ) : FramePair n →ₗ[ℝ] FramePair n where
  toFun := frameRight a b
  map_add' M M' := by
    refine Prod.ext ?_ ?_ <;>
    · simp only [frameRight, Prod.fst_add, Prod.snd_add]
      module
  map_smul' t M := by
    refine Prod.ext ?_ ?_ <;>
    · simp only [frameRight, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      module

@[simp] theorem frameRightLinear_apply (a b : ℂ) (M : FramePair n) :
    frameRightLinear a b M = frameRight a b M := rfl

/-- **The equivariant linear maps `ℂⁿ → ℂⁿ`** are the maps `z ↦ a z + b z̄`. -/
theorem eq_frameRight_of_equivariant {C : FramePair n →ₗ[ℝ] FramePair n}
    (hC : ∀ (g : orthogonalGroup (Fin n) ℝ) z, C (g • z) = g • C z) (z : FramePair n) :
    C z = frameRight (planeCoeff hn (C (basePair hn))).1 (planeCoeff hn (C (basePair hn))).2 z := by
  have h1 : ∀ g ∈ orthogonalStabilizer n 2, g • C (basePair hn) = C (basePair hn) := fun g hg ↦ by
    rw [← stabilizer_basePair hn] at hg
    rw [← hC, mem_stabilizer_iff.1 hg]
  refine congrArg (fun D : FramePair n →ₗ[ℝ] FramePair n ↦ D z)
    (linearMap_eq_of_basePair hn (D' := frameRightLinear _ _) fun g ↦ ?_)
  rw [hC, frameRightLinear_apply, frameRight_smul, frameRight_planeCoeff hn h1]

/-- **Equivariant isometries of `ℂⁿ`** are the maps `z ↦ a z + b z̄` with `|a|² + |b|² = 1` and
`a b = 0`. -/
theorem planeCoeff_of_isometry {C : FramePair n →ₗ[ℝ] FramePair n}
    (hC : ∀ (g : orthogonalGroup (Fin n) ℝ) z, C (g • z) = g • C z)
    (hi : ∀ z, (pairGram (C z)).1 = (pairGram z).1) :
    normSq (planeCoeff hn (C (basePair hn))).1 + normSq (planeCoeff hn (C (basePair hn))).2 = 1 ∧
      (planeCoeff hn (C (basePair hn))).1 * (planeCoeff hn (C (basePair hn))).2 = 0 := by
  have hC' := eq_frameRight_of_equivariant hn hC
  set a := (planeCoeff hn (C (basePair hn))).1
  set b := (planeCoeff hn (C (basePair hn))).2
  have h1 : ∀ z, (pairGram z).1 * (normSq a + normSq b) + 2 * (conj (pairGram z).2 * a * b).re =
      (pairGram z).1 := fun z ↦ by
    have h2 := hi z
    rw [hC', pairGram_frameRight] at h2
    exact h2
  have h2 : normSq a + normSq b = 1 := by
    have h3 := h1 (basePair hn)
    rw [pairGram_basePair] at h3
    simp at h3
    linarith
  have hre : (a * b).re = 0 := by
    have h3 := h1 ((sigmaE0 hn, 0) : FramePair n)
    have h4 : pairGram ((sigmaE0 hn, 0) : FramePair n) = (1, 1) :=
      Prod.ext (by simp [pairGram]) (Complex.ext (by simp [pairGram]) (by simp [pairGram]))
    rw [h4, h2, mul_assoc] at h3
    simp only [map_one, one_mul] at h3
    linarith
  have him : (a * b).im = 0 := by
    have h3 := h1 ((sigmaE0 hn, sigmaE0 hn) : FramePair n)
    have h4 : pairGram ((sigmaE0 hn, sigmaE0 hn) : FramePair n) = (2, ⟨0, 2⟩) :=
      Prod.ext (by simp only [pairGram, norm_sigmaE0]; norm_num)
        (Complex.ext (by simp [pairGram])
          (by simp only [pairGram, inner_sigmaE0_self]; norm_num))
    rw [h4, h2, mul_assoc] at h3
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3
    linarith
  exact ⟨h2, Complex.ext hre him⟩

/-- **Equivariant isometries of `ℂⁿ`** carry the orthonormal pair `(e₀, e₁)` to an orthonormal
pair, which lies on the same orbit. -/
theorem exists_smul_basePair_eq_of_isometry {C : FramePair n →ₗ[ℝ] FramePair n}
    (hC : ∀ (g : orthogonalGroup (Fin n) ℝ) z, C (g • z) = g • C z)
    (hi : ∀ z, (pairGram (C z)).1 = (pairGram z).1) :
    ∃ g : orthogonalGroup (Fin n) ℝ, g • basePair hn = C (basePair hn) := by
  have hC' := eq_frameRight_of_equivariant hn hC
  obtain ⟨h2, hab⟩ := planeCoeff_of_isometry hn hC hi
  set a := (planeCoeff hn (C (basePair hn))).1
  set b := (planeCoeff hn (C (basePair hn))).2
  have hab' : conj a * b = 0 := by
    rcases mul_eq_zero.1 hab with h | h
    · rw [h, map_zero, zero_mul]
    · rw [h, mul_zero]
  refine exists_smul_eq_of_pairGram_eq ?_
  rw [hC', pairGram_frameRight, pairGram_basePair, h2]
  refine Prod.ext (by simp) ?_
  simp only [map_zero, zero_mul, add_zero]
  push_cast
  rw [mul_assoc, hab', mul_zero]

/-- `θ₀(a z + b z̄) = 4 (|a|² - |b|²)²` for the pair `z = (e₀, e₁)`. -/
theorem gramTheta_frameRight_basePair (a b : ℂ) :
    (gramTheta (frameRight a b (basePair hn))).1 = 4 * (normSq a - normSq b) ^ 2 := by
  rw [gramTheta_fst, pairGram_frameRight, pairGram_basePair]
  simp only [map_zero, zero_mul, add_zero, Complex.zero_re, mul_zero]
  push_cast
  simp only [map_mul, Complex.normSq_ofNat, Complex.normSq_conj]
  ring

end TopComb
