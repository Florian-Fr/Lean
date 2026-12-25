module

public import TopComb.CircleSigns.MinusPart

/-!
# The determinant on the normal coordinates

Let a rotation act on `ℂ^q × F` by the multiplication of the coordinates of `ℂ^q` by numbers `ω_j`
of absolute value one, with `Im ω_j ≥ 0`. An invertible real linear operator `K` that commutes with
the rotation induces an operator of the coordinates with `ω_j ≠ 1`. The sign of its determinant is
the sign of the determinant on the coordinates with `ω_j = -1`, since `K` is complex linear on the
coordinates with `Im ω_j > 0` (`TopComb.GenusLocalization.exists_normal_block`).
-/

@[expose] public section

noncomputable section

open Module Set unitInterval
open TopComb.CircleSigns

namespace TopComb.GenusLocalization

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The space of the coordinates `j` with `ω_j ≠ 1`. -/
abbrev NormalCoord (ω : Fin q → ℂ) : Type := {j // ω j ≠ 1} → ℂ

/-- The projection of `ℂ^q × F` to the coordinates `j` with `ω_j ≠ 1`. -/
def normalProj (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : Fin q → ℂ) :
    ((Fin q → ℂ) × F) →L[ℝ] NormalCoord ω :=
  ContinuousLinearMap.pi fun j ↦ .proj (j : Fin q) ∘L .fst ℝ _ F

@[simp]
theorem normalProj_apply (ω : Fin q → ℂ) (v : (Fin q → ℂ) × F) (j : {j // ω j ≠ 1}) :
    normalProj F ω v j = v.1 j := rfl

/-- The inclusion of the coordinates `j` with `ω_j ≠ 1` in `ℂ^q × F`. -/
def normalIncl (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : Fin q → ℂ) :
    NormalCoord ω →L[ℝ] (Fin q → ℂ) × F :=
  open Classical in
  (ContinuousLinearMap.pi fun j ↦ if h : ω j ≠ 1 then .proj ⟨j, h⟩ else 0).prod 0

theorem normalIncl_fst (ω : Fin q → ℂ) (z : NormalCoord ω) (j : Fin q) :
    (normalIncl F ω z).1 j = open Classical in if h : ω j ≠ 1 then z ⟨j, h⟩ else 0 := by
  classical
  change (if h : ω j ≠ 1 then (.proj ⟨j, h⟩ : NormalCoord ω →L[ℝ] ℂ) else 0) z = _
  split_ifs <;> rfl

theorem normalProj_normalIncl (ω : Fin q → ℂ) (z : NormalCoord ω) :
    normalProj F ω (normalIncl F ω z) = z :=
  funext fun j ↦ (normalIncl_fst (F := F) ω z j).trans (dite_eq_left j.2)

/-- A vector is fixed by the rotation if its coordinates with `ω_j ≠ 1` are zero. -/
theorem diagMap_eq_self_iff (ω : Fin q → ℂ) (v : (Fin q → ℂ) × F) :
    diagMap ω 1 v = v ↔ normalProj F ω v = 0 := by
  constructor
  · refine fun h ↦ funext fun j ↦ ?_
    have h₁ : ω j * v.1 j = v.1 j := congrFun (congrArg Prod.fst h) j
    have h₂ : (ω j - 1) * v.1 j = 0 := by rw [sub_mul, h₁, one_mul, sub_self]
    exact (mul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 j.2)
  · refine fun h ↦ Prod.ext (funext fun j ↦ ?_) (one_smul ℝ v.2)
    change ω j * v.1 j = v.1 j
    by_cases hj : ω j = 1
    · rw [hj, one_mul]
    · rw [show v.1 j = 0 from congrFun h ⟨j, hj⟩, mul_zero]

theorem re_eq_one_iff {z : ℂ} (hz : ‖z‖ = 1) : z.re = 1 ↔ z = 1 := by
  refine ⟨fun h ↦ Complex.ext h ?_, fun h ↦ by rw [h]; rfl⟩
  have h₁ := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, h] at h₁
  simp only [Complex.one_im]
  nlinarith

variable [FiniteDimensional ℝ F]

/-- A path of invertible operators that begins at the identity ends at an operator with a positive
determinant. -/
theorem det_pos_of_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : I → V →L[ℝ] V} (hS : Continuous S) (h0 : S 0 = 1)
    (hu : ∀ t, IsUnit (S t)) : 0 < LinearMap.det (S 1 : V →ₗ[ℝ] V) := by
  let d (t : I) : ℝ := LinearMap.det (S t : V →ₗ[ℝ] V)
  have hd : Continuous d := (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V)).comp hS
  have hne (t : I) : d t ≠ 0 := (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
    (S t : V →ₗ[ℝ] V) (ContinuousLinearMap.isUnit_iff_bijective.1 (hu t)))).ne_zero
  have h1 : d 0 = 1 := by
    change LinearMap.det (S 0 : V →ₗ[ℝ] V) = 1
    rw [h0]
    exact LinearMap.det_id
  by_contra h
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : I)) (mem_univ 0)
    hd.continuousOn (show (0 : ℝ) ∈ Icc (d 1) (d 0) from ⟨not_lt.1 h, by rw [h1]; norm_num⟩)
  exact hne t ht

/-- **The determinant on the normal coordinates.** Let the numbers `ω_j` have absolute value one and
nonnegative imaginary part, and let `K` be an invertible operator of `ℂ^q × F` which commutes with
the multiplication by the `ω_j`. It induces an operator of the coordinates with `ω_j ≠ 1`, whose
determinant has the sign of the determinant of `K` on the coordinates with `ω_j = -1`. -/
theorem exists_normal_block {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1) (him : ∀ j, 0 ≤ (ω j).im)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hK : IsUnit K)
    (hKω : Commute K (diagMap ω 1)) :
    ∃ T : NormalCoord ω →L[ℝ] NormalCoord ω,
      (∀ v, normalProj F ω (K v) = T (normalProj F ω v)) ∧
        LinearMap.det (T : NormalCoord ω →ₗ[ℝ] NormalCoord ω) ≠ 0 ∧
        (0 < LinearMap.det (T : NormalCoord ω →ₗ[ℝ] NormalCoord ω) ↔
          0 < LinearMap.det (blockMap K (minusPart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F))) := by
  classical
  let χ (x : ℝ) : ℝ := if x = 1 ∨ x = -1 then 0 else 1
  let Eₙ : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := normalIncl F ω ∘L normalProj F ω
  let E' : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (χ (ω j).re : ℂ)) 0
  have hre := commute_diagMap_re h1 hKω
  have hE' : Commute K E' := by
    have h := commute_diagMap_comp hre χ
    rwa [show χ 1 = 0 from ite_eq_left (Or.inl rfl)] at h
  have hsum : E' + minusPart ω = Eₙ := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · change (χ (ω j).re : ℂ) * v.1 j + ((if (ω j).re = -1 then 1 else 0 : ℝ) : ℂ) * v.1 j =
        (normalIncl F ω (normalProj F ω v)).1 j
      rw [normalIncl_fst]
      by_cases hj : ω j = 1
      · rw [dite_eq_right (not_not.2 hj), hj]
        norm_num [χ]
      · have h₂ : (ω j).re ≠ 1 := fun h ↦ hj ((re_eq_one_iff (h1 j)).1 h)
        rw [dite_eq_left hj, normalProj_apply]
        by_cases h₃ : (ω j).re = -1 <;> simp [χ, h₂, h₃]
    · change (0 : ℝ) • v.2 + (0 : ℝ) • v.2 = 0
      simp
  have hEₙ : Commute K Eₙ := by
    rw [← hsum]
    exact hE'.add_right (commute_minusPart h1 hKω)
  let T : NormalCoord ω →L[ℝ] NormalCoord ω := normalProj F ω ∘L K ∘L normalIncl F ω
  have hT (v) : normalProj F ω (K v) = T (normalProj F ω v) := by
    have h := congrArg (fun S : ((Fin q → ℂ) × F) →L[ℝ] _ ↦ normalProj F ω (S v)) hEₙ
    change normalProj F ω (K (Eₙ v)) = normalProj F ω (normalIncl F ω (normalProj F ω (K v))) at h
    rw [normalProj_normalIncl] at h
    exact h.symm
  -- the determinant of the induced operator
  have hdet : LinearMap.det (T : NormalCoord ω →ₗ[ℝ] NormalCoord ω) =
      LinearMap.det (blockMap K Eₙ : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
    have h := LinearMap.det_one_add_comp_comm ((K - 1) ∘L normalIncl F ω).toLinearMap
      (normalProj F ω).toLinearMap
    refine Eq.trans ?_ (h.symm.trans ?_) <;> congr 1
    · refine LinearMap.ext fun z ↦ ?_
      change normalProj F ω (K (normalIncl F ω z)) =
        z + normalProj F ω (K (normalIncl F ω z) - normalIncl F ω z)
      rw [map_sub, normalProj_normalIncl, add_sub_cancel]
    · refine LinearMap.ext fun v ↦ ?_
      change v + (K (Eₙ v) - Eₙ v) = K (Eₙ v) + (v - Eₙ v)
      abel
  -- the part of the eigenvalues which are not real
  have hJ : Commute K (diagMap (fun j ↦ (χ (ω j).re : ℂ) * Complex.I) 0) := by
    let g (x : ℝ) : ℝ := if x = 1 ∨ x = -1 then 0 else (√(1 - x ^ 2))⁻¹
    have hg := commute_diagMap_comp hre g
    rw [show g 1 = 0 from ite_eq_left (Or.inl rfl)] at hg
    have h := (hKω.sub_right hre).mul_right hg
    convert h using 1
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · change (χ (ω j).re : ℂ) * Complex.I * v.1 j =
        ω j * ((g (ω j).re : ℂ) * v.1 j) - (((ω j).re : ℝ) : ℂ) * ((g (ω j).re : ℂ) * v.1 j)
      by_cases h₂ : (ω j).re = 1 ∨ (ω j).re = -1
      · simp [χ, g, h₂]
      · have h₃ : √(1 - (ω j).re ^ 2) = (ω j).im := by
          rw [show 1 - (ω j).re ^ 2 = (ω j).im ^ 2 by
            have h₄ := Complex.sq_norm (ω j)
            rw [h1, Complex.normSq_apply] at h₄
            linear_combination h₄, Real.sqrt_sq (him j)]
        have h₄ : (ω j).im ≠ 0 := by
          intro h₄
          have h₅ := Complex.sq_norm (ω j)
          rw [h1, Complex.normSq_apply, h₄] at h₅
          exact h₂ (sq_eq_one_iff.1 (by linear_combination -h₅))
        have h₅ : (((ω j).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₄
        have h₆ : ω j - (((ω j).re : ℝ) : ℂ) = ((ω j).im : ℂ) * Complex.I := by
          linear_combination -(Complex.re_add_im (ω j))
        rw [show χ (ω j).re = 1 from ite_eq_right h₂,
          show g (ω j).re = (ω j).im⁻¹ by rw [← h₃]; exact ite_eq_right h₂, ← sub_mul, h₆]
        push_cast
        field_simp
    · change (0 : ℝ) • v.2 = (1 : ℝ) • (0 : ℝ) • v.2 - (1 : ℝ) • (0 : ℝ) • v.2
      simp
  have hpos : 0 < LinearMap.det (blockMap K E' : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
    obtain ⟨S, hS, hS0, hS1, hSu, -⟩ := exists_path_of_complex_block (χ := fun j ↦ χ (ω j).re)
      (fun j ↦ by by_cases h : (ω j).re = 1 ∨ (ω j).re = -1 <;> simp [χ, h]) hK hE' hJ
    rw [← hS1]
    exact det_pos_of_path hS hS0 hSu
  have hmul : LinearMap.det (blockMap K Eₙ : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) =
      LinearMap.det (blockMap K E' : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) *
        LinearMap.det (blockMap K (minusPart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
    rw [← hsum, ← blockMap_mul_blockMap ?_ (commute_minusPart h1 hKω), ← LinearMap.det_comp]
    · rfl
    · refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
      · change (χ (ω j).re : ℂ) * (((if (ω j).re = -1 then 1 else 0 : ℝ) : ℂ) * v.1 j) = 0
        by_cases h₃ : (ω j).re = -1 <;> simp [χ, h₃]
      · change (0 : ℝ) • (0 : ℝ) • v.2 = 0
        simp
  refine ⟨T, hT, ?_, ?_⟩
  · have hEE : Eₙ * Eₙ = Eₙ := ContinuousLinearMap.ext fun v ↦
      congrArg (normalIncl F ω) (normalProj_normalIncl ω _)
    rw [hdet]
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
      (blockMap K Eₙ : _ →ₗ[ℝ] ((Fin q → ℂ) × F))
      (ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_blockMap hEE hEₙ hK)))).ne_zero
  · rw [hdet, hmul]
    exact mul_pos_iff_of_pos_left hpos

end TopComb.GenusLocalization
