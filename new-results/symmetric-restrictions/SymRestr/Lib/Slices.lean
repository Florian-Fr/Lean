module

public import SymRestr.Lib.Isometries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Local slices for right multiplication on the space of isometries

Let `U` and `E` be Euclidean spaces of dimensions `k` and `n`, and let `𝔥` be a linear space of skew
operators on `U`, for example the Lie algebra of a group of isometries of `U`. Near a linear
isometry `X₀ : U → E` every linear isometry has the form `exp(C) ∘ X₀ ∘ exp(A)` with `A ∈ 𝔥` and `C`
in a linear space `S` of skew operators on `E`, of dimension at most `kn - k(k+1)/2 - dim 𝔥`
(`SymRestr.exists_slice`). This number is the dimension of the quotient of the space of isometries
by a group with the Lie algebra `𝔥`.
-/

@[expose] public section

noncomputable section

open Set Topology Module NormedSpace

namespace SymRestr

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)
local notation "𝔰(" V ")" => selfAdjoint.submodule ℝ (V →L[ℝ] V)

/-- The exponential of a skew operator is a linear isometry. -/
theorem norm_exp_apply {A : U →L[ℝ] U} (hA : A ∈ 𝔬(U)) (y : U) : ‖exp A y‖ = ‖y‖ := by
  have : NormedAlgebra ℚ (U →L[ℝ] U) := .restrictScalars ℚ ℝ _
  have h := (Unitary.mem_iff.1 (exp_mem_unitary_of_mem_skewAdjoint hA)).1
  have h2 : inner ℝ (exp A y) (exp A y) = inner ℝ y y := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg (fun B : U →L[ℝ] U => inner ℝ (B y) y) h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem hasStrictFDerivAt_exp_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Z →L[ℝ] U →L[ℝ] U) : HasStrictFDerivAt (fun z => exp (L z)) L 0 := by
  have h : HasStrictFDerivAt (exp : (U →L[ℝ] U) → U →L[ℝ] U) (1 : (U →L[ℝ] U) →L[ℝ] _) (L 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  exact h.comp (0 : Z) (L.hasStrictFDerivAt (x := 0))

/-- If `B` is symmetric, `‖B‖ < 1` and `1 + B` is an isometry, then `B = 0`. -/
theorem eq_zero_of_isometry_add {B : U →L[ℝ] U} (hB : B ∈ 𝔰(U)) (hB1 : ‖B‖ < 1)
    (h : ∀ y, ‖(ContinuousLinearMap.id ℝ U + B) y‖ = ‖y‖) : B = 0 := by
  let T : U →ₗᵢ[ℝ] U := ⟨(ContinuousLinearMap.id ℝ U + B).toLinearMap, h⟩
  have hsymm (y z : U) : inner ℝ (B y) z = inner ℝ y (B z) := by
    have : B.adjoint = B := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hB
    nth_rw 1 [← this]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  ext y
  have h2 : B (B y) = -(2 : ℝ) • B y := by
    refine ext_inner_right ℝ fun z => ?_
    have h3 : inner ℝ (y + B y) (z + B z) = inner ℝ y z := T.inner_map_map y z
    rw [inner_add_left, inner_add_right, inner_add_right, ← hsymm y z, ← hsymm (B y) z] at h3
    rw [inner_smul_left]
    simp only [map_neg, conj_trivial]
    linarith
  have h4 : 2 * ‖B y‖ ≤ ‖B‖ * ‖B y‖ := by
    refine le_trans (le_of_eq ?_) (B.le_opNorm (B y))
    rw [h2, norm_smul]
    simp
  have h5 : ‖B y‖ = 0 := by nlinarith [norm_nonneg (B y)]
  simpa using h5

/-- If the derivative `z ↦ L₁ z ∘ x + x ∘ L₂ z + x ∘ L₃ z` is onto, then the operators near `x` have
the form `exp(L₁ z) ∘ x ∘ exp(L₂ z) ∘ (1 + L₃ z)` with `‖L₃ z‖ < 1`. -/
theorem eventually_exists_eq_exp_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (x : U →L[ℝ] E) (L₁ : Z →L[ℝ] E →L[ℝ] E) (L₂ L₃ : Z →L[ℝ] U →L[ℝ] U)
    (h : ∀ Y : U →L[ℝ] E, ∃ z, ∀ y, L₁ z (x y) + x (L₂ z y) + x (L₃ z y) = Y y) :
    ∀ᶠ Y in 𝓝 x, ∃ z, ‖L₃ z‖ < 1 ∧
      ∀ y, exp (L₁ z) (x (exp (L₂ z) (y + L₃ z y))) = Y y := by
  have h2 := HasStrictFDerivAt.clm_comp (hasStrictFDerivAt_const x (0 : Z))
    (hasStrictFDerivAt_exp_comp L₂)
  have h3 : HasStrictFDerivAt (fun z => ContinuousLinearMap.id ℝ U + L₃ z) L₃ 0 :=
    (L₃.hasStrictFDerivAt (x := 0)).const_add _
  have hΨ := HasStrictFDerivAt.clm_comp (hasStrictFDerivAt_exp_comp L₁)
    (HasStrictFDerivAt.clm_comp h2 h3)
  have hmap := hΨ.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun Y => by
    obtain ⟨z, hz⟩ := h Y
    refine ⟨z, ContinuousLinearMap.ext fun y => ?_⟩
    rw [← hz y]
    simp
    abel)
  have hball : ∀ᶠ z in 𝓝 (0 : Z), ‖L₃ z‖ < 1 := by
    have : Filter.Tendsto (fun z => ‖L₃ z‖) (𝓝 0) (𝓝 ‖L₃ 0‖) := (L₃.continuous.norm).tendsto 0
    exact this.eventually_lt_const (by simp)
  have hev := Filter.image_mem_map (m := fun z => (exp (L₁ z)).comp ((x.comp (exp (L₂ z))).comp
    (ContinuousLinearMap.id ℝ U + L₃ z))) hball
  rw [hmap] at hev
  simp only [map_zero, exp_zero] at hev
  have h0 : (1 : E →L[ℝ] E).comp ((x.comp (1 : U →L[ℝ] U)).comp
      (ContinuousLinearMap.id ℝ U + 0)) = x := by
    ext y
    simp
  rw [h0] at hev
  filter_upwards [hev]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz, fun y => rfl⟩

/-- The space of symmetric operators on `U` has dimension `k(k+1)/2`, `k = dim U`. -/
theorem finrank_symmetric :
    finrank ℝ 𝔰(U) = finrank ℝ U * (finrank ℝ U + 1) / 2 := by
  let b := stdOrthonormalBasis ℝ U
  let e : (U →L[ℝ] U) ≃ₗ[ℝ] Matrix (Fin (finrank ℝ U)) (Fin (finrank ℝ U)) ℝ :=
    LinearMap.toContinuousLinearMap.symm.trans
      (LinearMap.toMatrixOrthonormal b).toAlgEquiv.toLinearEquiv
  have he (A : U →L[ℝ] U) : e (star A) = star (e A) := by
    change LinearMap.toMatrixOrthonormal b (star A : U →L[ℝ] U).toLinearMap = _
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine Eq.trans ?_ (map_star (LinearMap.toMatrixOrthonormal b) A.toLinearMap)
    rfl
  have hmap : 𝔰(U).map e.toLinearMap =
      selfAdjoint.submodule ℝ (Matrix (Fin (finrank ℝ U)) (Fin (finrank ℝ U)) ℝ) := by
    ext M
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (he A).symm.trans (congrArg e hA)
    · intro hM
      refine ⟨e.symm M, e.injective ?_, e.apply_symm_apply M⟩
      rw [he, e.apply_symm_apply]
      exact hM
  rw [← TauCeti.finrank_symmetricMatrix, ← hmap]
  exact (LinearEquiv.finrank_map_eq e _).symm

variable (X₀ : U →ₗᵢ[ℝ] E) (𝔥 : Submodule ℝ (U →L[ℝ] U))

/-- The linear map `(A, B) ↦ X₀ ∘ (A + B)` on `𝔥` and the symmetric operators. -/
def innerPart : (𝔥 × 𝔰(U)) →ₗ[ℝ] (U →L[ℝ] E) where
  toFun p := X₀.toContinuousLinearMap ∘L ((p.1 : U →L[ℝ] U) + p.2)
  map_add' p q := by ext y; simp [add_add_add_comm]
  map_smul' c p := by ext y; simp

variable {𝔥}

omit [FiniteDimensional ℝ E] in
theorem innerPart_injective (h𝔥 : 𝔥 ≤ 𝔬(U)) : Function.Injective (innerPart X₀ 𝔥) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨A, B⟩ h
  have h1 : (A : U →L[ℝ] U) + B = 0 := by
    ext y
    exact X₀.injective ((congrArg (fun D : U →L[ℝ] E => D y) h).trans (map_zero X₀).symm)
  have hA : star (A : U →L[ℝ] U) = -A := h𝔥 A.2
  have hB : star (B : U →L[ℝ] U) = B := B.2
  have h2 : -(A : U →L[ℝ] U) + B = 0 := by
    rw [← hA]
    nth_rw 1 [← hB]
    rw [← star_add, h1, star_zero]
  have h3 : (B : U →L[ℝ] U) = 0 := by
    have : (2 : ℝ) • (B : U →L[ℝ] U) = 0 := by
      rw [two_smul]
      calc (B : U →L[ℝ] U) + B = (A + B) + (-A + B) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h4 : (A : U →L[ℝ] U) = 0 := by rwa [h3, add_zero] at h1
  exact Prod.ext (Subtype.ext h4) (Subtype.ext h3)

/-- Every linear map `U → E` is the sum of `C ∘ X₀` for a skew operator `C` on `E` and of `X₀ ∘ B`
for a symmetric operator `B` on `U`. -/
theorem exists_skew_add_symmetric (Y : U →L[ℝ] E) :
    ∃ C ∈ 𝔬(E), ∃ B ∈ 𝔰(U),
      C ∘L X₀.toContinuousLinearMap + X₀.toContinuousLinearMap ∘L B = Y := by
  set x := X₀.toContinuousLinearMap
  have hx (y : U) : x.adjoint (x y) = y := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact X₀.inner_map_map y z
  let D : U →L[ℝ] U := (1 / 2 : ℝ) • (x.adjoint ∘L Y - Y.adjoint ∘L x)
  have hD : D.adjoint = -D := by
    simp only [D, map_smul, map_sub, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rw [← smul_neg, neg_sub]
  refine ⟨Y ∘L x.adjoint - x ∘L Y.adjoint - x ∘L D ∘L x.adjoint, ?_,
    (1 / 2 : ℝ) • (x.adjoint ∘L Y + Y.adjoint ∘L x), ?_, ?_⟩
  · change star _ = -_
    rw [ContinuousLinearMap.star_eq_adjoint]
    simp only [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hD]
    ext y
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      neg_apply, map_neg]
    abel
  · change star _ = _
    rw [ContinuousLinearMap.star_eq_adjoint]
    simp only [map_smul, map_add, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rw [add_comm]
  · ext y
    simp only [D, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, smul_apply, hx, map_smul, map_sub,
      map_add, smul_sub, smul_add]
    have h : x (Y.adjoint (x y)) = (1 / 2 : ℝ) • x (Y.adjoint (x y)) +
        (1 / 2 : ℝ) • x (Y.adjoint (x y)) := by rw [← add_smul]; norm_num
    nth_rw 1 [h]
    abel

/-- **Local slices.** Let `𝔥` be a linear space of skew operators on `U`. Near a linear isometry
`X₀ : U → E`, every linear isometry is `exp(C) ∘ X₀ ∘ exp(A)` with `A ∈ 𝔥` and with `C` in a linear
space `S` of skew operators on `E` of dimension at most `kn - k(k+1)/2 - dim 𝔥`. -/
theorem exists_slice (h𝔥 : 𝔥 ≤ 𝔬(U)) : ∃ S : Submodule ℝ (E →L[ℝ] E), S ≤ 𝔬(E) ∧
    finrank ℝ S + finrank ℝ 𝔥 + finrank ℝ U * (finrank ℝ U + 1) / 2 ≤
      finrank ℝ U * finrank ℝ E ∧
    ∀ᶠ X : U →ₗᵢ[ℝ] E in 𝓝 X₀, ∃ C ∈ S, ∃ A ∈ 𝔥,
      X.toContinuousLinearMap = exp C ∘L X₀.toContinuousLinearMap ∘L exp A := by
  set x := X₀.toContinuousLinearMap
  let W := LinearMap.range (innerPart X₀ 𝔥)
  have hW : finrank ℝ W = finrank ℝ 𝔥 + finrank ℝ U * (finrank ℝ U + 1) / 2 := by
    rw [LinearMap.finrank_range_of_inj (innerPart_injective X₀ h𝔥), finrank_prod, finrank_symmetric]
  -- the action of the skew operators on `E`, modulo `W`
  let δ : 𝔬(E) →ₗ[ℝ] (U →L[ℝ] E) :=
    { toFun := fun C => (C : E →L[ℝ] E) ∘L x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hδ : Function.Surjective (W.mkQ ∘ₗ δ) := by
    intro z
    obtain ⟨Y, rfl⟩ := W.mkQ_surjective z
    obtain ⟨C, hC, B, hB, h⟩ := exists_skew_add_symmetric X₀ Y
    refine ⟨⟨C, hC⟩, (Submodule.Quotient.eq W).2 ⟨(0, ⟨-B, neg_mem hB⟩), ?_⟩⟩
    rw [← h]
    ext y
    change X₀ ((0 : U →L[ℝ] U) y + -B y) = C (X₀ y) - (C (X₀ y) + X₀ (B y))
    rw [zero_apply, zero_add, map_neg]
    abel
  obtain ⟨g, hg⟩ := (W.mkQ ∘ₗ δ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hδ)
  let S : Submodule ℝ (E →L[ℝ] E) := (LinearMap.range g).map 𝔬(E).subtype
  have hS : S ≤ 𝔬(E) := Submodule.map_subtype_le _ _
  refine ⟨S, hS, ?_, ?_⟩
  · have h1 : finrank ℝ S ≤ finrank ℝ ((U →L[ℝ] E) ⧸ W) :=
      (Submodule.finrank_map_le _ _).trans (LinearMap.finrank_range_le g)
    have h2 := W.finrank_quotient_add_finrank
    have h3 : finrank ℝ (U →L[ℝ] E) = finrank ℝ U * finrank ℝ E := by
      rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap]
    omega
  -- the inverse function theorem
  let L₁ : S × 𝔥 × 𝔰(U) →L[ℝ] E →L[ℝ] E := S.subtypeL ∘L .fst ℝ _ _
  let L₂ : S × 𝔥 × 𝔰(U) →L[ℝ] U →L[ℝ] U := 𝔥.subtypeL ∘L .fst ℝ _ _ ∘L .snd ℝ _ _
  let L₃ : S × 𝔥 × 𝔰(U) →L[ℝ] U →L[ℝ] U := 𝔰(U).subtypeL ∘L .snd ℝ _ _ ∘L .snd ℝ _ _
  have hev := eventually_exists_eq_exp_comp (Z := S × 𝔥 × 𝔰(U)) x L₁ L₂ L₃ fun Y => by
    have hC : W.mkQ (δ (g (W.mkQ Y))) = W.mkQ Y := LinearMap.congr_fun hg (W.mkQ Y)
    obtain ⟨⟨A, B⟩, hAB⟩ := (Submodule.Quotient.eq W).1 hC.symm
    refine ⟨(⟨_, Submodule.mem_map_of_mem ⟨W.mkQ Y, rfl⟩⟩, A, B), fun y => ?_⟩
    have h := congrArg (fun D : U →L[ℝ] E => D y) hAB
    change X₀ (A.1 y + B.1 y) = Y y - (g (W.mkQ Y)).1 (X₀ y) at h
    change (g (W.mkQ Y)).1 (X₀ y) + X₀ (A.1 y) + X₀ (B.1 y) = Y y
    rw [add_assoc, ← map_add, h]
    abel
  filter_upwards [continuous_toContinuousLinearMap.continuousAt.preimage_mem_nhds hev]
  rintro X ⟨⟨C, A, B⟩, hp, hX⟩
  replace hp : ‖(B : U →L[ℝ] U)‖ < 1 := hp
  replace hX : ∀ y, exp (C : E →L[ℝ] E) (X₀ (exp (A : U →L[ℝ] U) (y + (B : U →L[ℝ] U) y))) =
    X y := hX
  have hB : (B : U →L[ℝ] U) = 0 := by
    refine eq_zero_of_isometry_add B.2 hp fun y => ?_
    have h := congrArg norm (hX y)
    rw [norm_exp_apply (hS C.2), X₀.norm_map, norm_exp_apply (h𝔥 A.2), X.norm_map] at h
    exact h
  refine ⟨C, C.2, A, A.2, ContinuousLinearMap.ext fun y => ?_⟩
  have h := hX y
  rw [hB, zero_apply, add_zero] at h
  exact h.symm

end SymRestr
