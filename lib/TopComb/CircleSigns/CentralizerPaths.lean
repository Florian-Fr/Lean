module

public import TopComb.CircleSigns.RotationLoops
public import TopComb.MW.LinearFrame.GLPath
public import TopComb.LinAlg.EquivariantIsomorphismHomotopy
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Determinant.Basic

@[expose] public section

/-!
# Paths in the centralizer of a rotation

Let `a` be the linear map of `ℂ^q × F` that multiplies the `j`-th coordinate by `ω_j`, `|ω_j| = 1`,
and is the identity on the real vector space `F`; assume `ω_j = ± 1` or `Im ω_j > 0`. An
invertible linear map `K` that commutes with `a` preserves the eigenspaces of `a` for `1` and for
`-1`. If the determinants of `K` on both of them are positive, then `K` can be joined to the
identity by invertible linear maps that commute with `a`.

* `TopComb.CircleSigns.exists_path_of_idempotent`: the case of one real block;
* `exists_centralizer_path`: the statement above.
-/

noncomputable section

open Module Set unitInterval

namespace TopComb.CircleSigns

section Idempotent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operator `T E + (1 - E)`: it is `T` on the range of the projection `E`, and the identity on
its kernel. -/
def blockMap (T E : V →L[ℝ] V) : V →L[ℝ] V := T * E + (1 - E)

omit [FiniteDimensional ℝ V] in
theorem blockMap_one_left (E : V →L[ℝ] V) : blockMap 1 E = 1 := by
  rw [blockMap, one_mul, add_sub_cancel]

omit [FiniteDimensional ℝ V] in
theorem blockMap_one_right (T : V →L[ℝ] V) : blockMap T 1 = T := by
  rw [blockMap, mul_one, sub_self, add_zero]

omit [FiniteDimensional ℝ V] in
theorem blockMap_mul {S T E : V →L[ℝ] V} (hE : E * E = E) (hT : T * E = E * T) :
    blockMap S E * blockMap T E = blockMap (S * T) E := by
  have h1 : E * blockMap T E = T * E := by
    rw [blockMap, mul_add, mul_sub, mul_one, hE, sub_self, add_zero, ← mul_assoc, ← hT, mul_assoc,
      hE]
  have h2 : (1 - E) * blockMap T E = 1 - E := by
    rw [sub_mul, one_mul, h1, blockMap, add_sub_cancel_left]
  rw [show blockMap S E * blockMap T E = _ from add_mul _ _ _, mul_assoc, h1, h2, blockMap,
    mul_assoc]

omit [FiniteDimensional ℝ V] in
theorem isUnit_blockMap {T E : V →L[ℝ] V} (hE : E * E = E) (hT : Commute T E) (h : IsUnit T) :
    IsUnit (blockMap T E) := by
  obtain ⟨u, rfl⟩ := h
  have h1 : Commute ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) E := hT.units_inv_left
  exact ⟨⟨blockMap u E, blockMap (u⁻¹ : (V →L[ℝ] V)ˣ) E,
    by rw [blockMap_mul hE h1, Units.mul_inv, blockMap_one_left],
    by rw [blockMap_mul hE hT, Units.inv_mul, blockMap_one_left]⟩, rfl⟩

omit [FiniteDimensional ℝ V] in
theorem blockMap_mul_blockMap {T E E' : V →L[ℝ] V} (h1 : E * E' = 0) (hT : T * E' = E' * T) :
    blockMap T E * blockMap T E' = blockMap T (E + E') := by
  have h2 : E * blockMap T E' = E := by
    rw [blockMap, mul_add, hT, ← mul_assoc, h1, zero_mul, mul_sub, h1, mul_one, sub_zero, zero_add]
  have h3 : (1 - E) * blockMap T E' = blockMap T E' - E := by rw [sub_mul, one_mul, h2]
  rw [show blockMap T E * blockMap T E' = _ from add_mul _ _ _, mul_assoc, h2, h3, blockMap,
    blockMap, mul_add]
  abel

omit [FiniteDimensional ℝ V] in
/-- An operator that commutes with a projection `E` and is the identity on its kernel commutes with
every operator that is a multiple of the identity on the range of `E`. -/
theorem commute_of_block {S E a : V →L[ℝ] V} (h1 : S * E = E * S) (h2 : S * (1 - E) = 1 - E)
    (h3 : Commute a E) {ε : V →L[ℝ] V} (hε : Commute ε S) (h4 : a * E = ε * E) : Commute S a := by
  have h5 : (1 - E) * S = 1 - E := by
    rw [sub_mul, one_mul, ← h1, ← h2, mul_sub, mul_one]
  have h6 : a = ε * E + a * (1 - E) := by rw [← h4, ← mul_add, add_sub_cancel, mul_one]
  have h7 : a * (1 - E) = (1 - E) * a := by rw [mul_sub, sub_mul, mul_one, one_mul, h3.eq]
  have h8 : S * (a * (1 - E)) = a * (1 - E) := by rw [h7, ← mul_assoc, h2]
  have h9 : a * (1 - E) * S = a * (1 - E) := by rw [mul_assoc, h5]
  have h10 : S * (ε * E) = ε * E * S := by
    rw [← mul_assoc, ← hε.eq, mul_assoc, mul_assoc, h1]
  change S * a = a * S
  rw [h6, mul_add, add_mul, h8, h9, h10]

/-- **Paths in one block.** Let `E` be a projection and `T` an operator that commutes with `E` and
has positive determinant on the range of `E`. Then `T E + (1 - E)` is joined to the identity by
invertible operators which commute with `E` and are the identity on the kernel of `E`. -/
theorem exists_path_of_idempotent {E T : V →L[ℝ] V} (hE : E * E = E) (hT : T * E = E * T)
    (hd : 0 < LinearMap.det (blockMap T E : V →ₗ[ℝ] V)) :
    ∃ S : I → V →L[ℝ] V, Continuous S ∧ S 0 = 1 ∧ S 1 = blockMap T E ∧
      (∀ t, IsUnit (S t)) ∧ (∀ t, S t * E = E * S t) ∧ ∀ t, S t * (1 - E) = 1 - E := by
  let W := LinearMap.range (E : V →ₗ[ℝ] V)
  let n := finrank ℝ W
  let b : Basis (Fin n) ℝ W := finBasis ℝ W
  let ι : W →L[ℝ] V := W.subtypeL
  let π : V →L[ℝ] W := E.codRestrict W fun v ↦ ⟨v, rfl⟩
  have hιπ : ι ∘L π = E := by ext v; rfl
  have hπι : π ∘L ι = 1 := by
    ext ⟨w, v, rfl⟩
    exact congrArg (fun f : V →L[ℝ] V ↦ f v) hE
  -- the operator of a matrix
  let Λ : Matrix (Fin n) (Fin n) ℝ → V →L[ℝ] V := fun A ↦
    ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π + (1 - E)
  have hEι : E ∘L ι = ι := by rw [← hιπ, ContinuousLinearMap.comp_assoc, hπι]; rfl
  have hπE : π ∘L E = π := by rw [← hιπ, ← ContinuousLinearMap.comp_assoc, hπι]; rfl
  have hEE : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have hEE' : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE, sub_self]
  have hΛl (A) : E * Λ A = ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π := by
    rw [mul_add, hEE, add_zero, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hEι]
  have hΛr (A) : Λ A * E = ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π := by
    rw [add_mul, hEE', add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hπE]
  have hΛ1 : Λ 1 = 1 := by
    have h : (Matrix.toLin b b 1).toContinuousLinearMap = (1 : W →L[ℝ] W) := by
      rw [Matrix.toLin_one]; rfl
    simp only [Λ, h]
    have h2 : ι ∘L (1 : W →L[ℝ] W) ∘L π = E := hιπ
    rw [h2, add_sub_cancel]
  have hΛm (A B) : Λ (A * B) = Λ A * Λ B := by
    have h : (Matrix.toLin b b (A * B)).toContinuousLinearMap =
        (Matrix.toLin b b A).toContinuousLinearMap ∘L
          (Matrix.toLin b b B).toContinuousLinearMap := by
      rw [Matrix.toLin_mul b b b]; rfl
    have h1 : (ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π) * Λ B =
        ι ∘L (Matrix.toLin b b (A * B)).toContinuousLinearMap ∘L π := by
      have h2 : ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π =
        (ι ∘L (Matrix.toLin b b A).toContinuousLinearMap ∘L π) * E := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc, hπE]
      rw [h2, mul_assoc, hΛl, h]
      ext v
      have h3 (w : W) : π (ι w) = w := congrArg (fun f : W →L[ℝ] W ↦ f w) hπι
      simp [h3]
    have h4 : (1 - E) * Λ B = 1 - E := by
      rw [sub_mul, one_mul, hΛl]
      simp only [Λ]
      rw [add_sub_cancel_left]
    rw [show Λ A * Λ B = _ from add_mul _ _ (Λ B), h1, h4]
  have hΛc : Continuous Λ := by
    have h : Continuous fun A ↦ (Matrix.toLin b b A).toContinuousLinearMap :=
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := W)).toLinearMap ∘ₗ
        (Matrix.toLin b b).toLinearMap).continuous_of_finiteDimensional
    exact (continuous_const.clm_comp (h.clm_comp continuous_const)).add continuous_const
  -- the matrix of the block
  let R : W →ₗ[ℝ] W := (π ∘L T ∘L ι : W →L[ℝ] W)
  have hΛT : Λ (LinearMap.toMatrix b b R) = blockMap T E := by
    have h : (Matrix.toLin b b (LinearMap.toMatrix b b R)).toContinuousLinearMap = π ∘L T ∘L ι := by
      rw [Matrix.toLin_toMatrix]; rfl
    simp only [Λ, h, blockMap]
    congr 1
    calc ι ∘L (π ∘L T ∘L ι) ∘L π = (ι ∘L π) * T * (ι ∘L π) := rfl
      _ = T * E := by rw [hιπ, ← hT, mul_assoc, hE]
  have hdet : 0 < (LinearMap.toMatrix b b R).det := by
    rw [LinearMap.det_toMatrix]
    have h1 := LinearMap.det_one_add_comp_comm (ι : W →ₗ[ℝ] V) ((R - 1) ∘ₗ (π : V →ₗ[ℝ] W))
    have h2 : (1 + ((R - 1) ∘ₗ (π : V →ₗ[ℝ] W)) ∘ₗ (ι : W →ₗ[ℝ] V) : W →ₗ[ℝ] W) = R := by
      have h3 : (π : V →ₗ[ℝ] W) ∘ₗ (ι : W →ₗ[ℝ] V) = 1 :=
        congrArg (fun f : W →L[ℝ] W ↦ (f : W →ₗ[ℝ] W)) hπι
      rw [LinearMap.comp_assoc, h3]
      change 1 + (R - 1) = R
      abel
    have h4 : (1 + (ι : W →ₗ[ℝ] V) ∘ₗ ((R - 1) ∘ₗ (π : V →ₗ[ℝ] W)) : V →ₗ[ℝ] V) =
        (blockMap T E : V →ₗ[ℝ] V) := by
      ext v
      have h5 : ι (R (π v)) = T (E v) := by
        change (E * (T * E)) v = (T * E) v
        rw [← mul_assoc, ← hT, mul_assoc, hE]
      change v + ι (R (π v) - π v) = T (E v) + (v - E v)
      rw [map_sub, h5, show ι (π v) = E v from rfl]
      abel
    rw [h4, h2] at h1
    exact hd.trans_eq h1
  obtain ⟨β, hβ, h0, h1, hpos⟩ := MW.LinearFrame.exists_glPos_path hdet
  refine ⟨fun t ↦ Λ (β (1 - t)), hΛc.comp (hβ.comp (by fun_prop)), ?_, ?_, fun t ↦ ?_,
    fun t ↦ by rw [hΛr, hΛl], fun t ↦ ?_⟩
  · simp [h1, hΛ1]
  · simp [h0, hΛT]
  · have h2 : IsUnit (β (1 - t)) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hpos _ ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩).ne')
    obtain ⟨u, hu⟩ := h2
    refine ⟨⟨Λ u, Λ (u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ), ?_, ?_⟩, congrArg Λ hu⟩
    · rw [← hΛm, Units.mul_inv, hΛ1]
    · rw [← hΛm, Units.inv_mul, hΛ1]
  · rw [mul_sub, mul_one, hΛr]
    simp only [Λ]
    rw [add_sub_cancel_left]

end Idempotent

/-! ### Diagonal operators -/

section Diagonal

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator of `ℂ^q × F` that multiplies the `j`-th coordinate by `ω_j` and the vectors of
`F` by the real number `c`. -/
def diagMap (ω : Fin q → ℂ) (c : ℝ) : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
  (ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.mul ℝ ℂ (ω j)) ∘L
    ContinuousLinearMap.proj j).prodMap (c • ContinuousLinearMap.id ℝ F)

@[simp]
theorem diagMap_apply (ω : Fin q → ℂ) (c : ℝ) (v : (Fin q → ℂ) × F) :
    diagMap ω c v = (fun j ↦ ω j * v.1 j, c • v.2) := rfl

theorem diagMap_mul (ω η : Fin q → ℂ) (c d : ℝ) :
    diagMap (F := F) ω c * diagMap η d = diagMap (fun j ↦ ω j * η j) (c * d) := by
  ext v <;> simp [mul_assoc, mul_smul]

theorem diagMap_one : diagMap (F := F) (fun _ : Fin q ↦ 1) 1 = 1 := by ext v <;> simp

theorem diagMap_add (ω η : Fin q → ℂ) (c d : ℝ) :
    diagMap (F := F) ω c + diagMap η d = diagMap (fun j ↦ ω j + η j) (c + d) := by
  ext v <;> simp [add_mul, add_smul]

/-- An operator that commutes with a real diagonal operator commutes with every function of it. -/
theorem commute_diagMap_comp {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} {c : Fin q → ℝ}
    {c₀ : ℝ} (h : Commute K (diagMap (fun j ↦ (c j : ℂ)) c₀)) (f : ℝ → ℝ) :
    Commute K (diagMap (fun j ↦ (f (c j) : ℂ)) (f c₀)) := by
  -- `f(S) y = f(d) y` for `S y = d y`
  have key (y : (Fin q → ℂ) × F) (d : ℝ) (hy : diagMap (fun j ↦ (c j : ℂ)) c₀ y = d • y) :
      diagMap (fun j ↦ (f (c j) : ℂ)) (f c₀) y = f d • y := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · have h1 := congrFun (congrArg Prod.fst hy) j
      simp only [diagMap_apply, Prod.smul_fst, Pi.smul_apply, Complex.real_smul] at h1 ⊢
      rcases mul_eq_mul_right_iff.1 h1 with h2 | h2
      · rw [Complex.ofReal_injective h2]
      · rw [h2, mul_zero, mul_zero]
    · have h1 : c₀ • y.2 = d • y.2 := congrArg Prod.snd hy
      change f c₀ • y.2 = f d • y.2
      by_cases h2 : y.2 = 0
      · rw [h2, smul_zero, smul_zero]
      · rw [smul_left_injective ℝ h2 h1]
  -- the statement for eigenvectors
  have key2 (y : (Fin q → ℂ) × F) (d : ℝ) (hy : diagMap (fun j ↦ (c j : ℂ)) c₀ y = d • y) :
      K (diagMap (fun j ↦ (f (c j) : ℂ)) (f c₀) y) =
        diagMap (fun j ↦ (f (c j) : ℂ)) (f c₀) (K y) := by
    rw [key y d hy, map_smul, key (K y) d]
    rw [← map_smul, ← hy]
    exact (congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) ↦ T y) h).symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = (∑ j, ((Pi.single j (v.1 j), 0) : (Fin q → ℂ) × F)) + (0, v.2) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, add_zero]
      exact (Finset.univ_sum_single v.1).symm
    · rw [Prod.snd_add, Prod.snd_sum]
      simp
  change K (diagMap _ _ v) = diagMap _ _ (K v)
  rw [hv]
  simp only [map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ key2 _ (c j) (Prod.ext (funext fun l ↦ ?_) ?_)
    · rcases eq_or_ne l j with rfl | hl
      · simp
      · simp [hl]
    · simp
  · refine key2 _ c₀ (Prod.ext (funext fun l ↦ ?_) ?_)
    · simp
    · simp

end Diagonal

/-! ### The centralizer of a rotation -/

section Centralizer

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The projection of `ℂ^q × F` onto the eigenspace for `1` of the multiplication by the `ω_j`. -/
def onePart (ω : Fin q → ℂ) : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
  open Classical in diagMap (fun j ↦ (((if (ω j).re = 1 then 1 else 0 : ℝ)) : ℂ)) 1

/-- The projection of `ℂ^q × F` onto the eigenspace for `-1` of the multiplication by the `ω_j`. -/
def minusPart (ω : Fin q → ℂ) : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
  open Classical in diagMap (fun j ↦ (((if (ω j).re = -1 then 1 else 0 : ℝ)) : ℂ)) 0

omit [FiniteDimensional ℝ F] in
/-- An operator that commutes with a rotation commutes with the inverse rotation. -/
theorem commute_diagMap_conj {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hKa : Commute K (diagMap ω 1)) :
    Commute K (diagMap (fun j ↦ (starRingEnd ℂ) (ω j)) 1) := by
  set a : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap ω 1 with ha
  -- the inverse rotation
  let a' : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (starRingEnd ℂ) (ω j)) 1
  have hωc (j : Fin q) : (starRingEnd ℂ) (ω j) * ω j = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1 j]; simp
  have ha'a : a' * a = 1 := by
    simp only [a', ha, diagMap_mul, hωc, mul_one]; exact diagMap_one
  have haa' : a * a' = 1 := by
    simp only [a', ha, diagMap_mul, mul_comm (ω _), hωc, mul_one]; exact diagMap_one
  change K * a' = a' * K
  calc K * a' = a' * a * K * a' := by rw [ha'a, one_mul]
    _ = a' * (K * a) * a' := by rw [hKa.eq]; simp only [mul_assoc]
    _ = a' * K := by rw [mul_assoc, mul_assoc, haa', mul_one]

omit [FiniteDimensional ℝ F] in
/-- An operator that commutes with a rotation commutes with the multiplication by the real parts of
its eigenvalues. -/
theorem commute_diagMap_re {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hKa : Commute K (diagMap ω 1)) :
    Commute K (diagMap (fun j ↦ (((ω j).re : ℝ) : ℂ)) 1) := by
  set a : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap ω 1 with ha
  let a' : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (starRingEnd ℂ) (ω j)) 1
  have hKa' : Commute K a' := commute_diagMap_conj h1 hKa
  have h2 : diagMap (F := F) (fun j ↦ (((ω j).re : ℝ) : ℂ)) 1 = (2⁻¹ : ℝ) • (a + a') := by
    rw [ha, diagMap_add]
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · simp only [diagMap_apply, smul_apply, Prod.smul_fst, Pi.smul_apply,
        Complex.add_conj, Complex.real_smul]
      push_cast
      ring
    · simp only [diagMap_apply, smul_apply, Prod.smul_snd, smul_smul]
      norm_num
  rw [h2]
  have h3 := hKa.add_right hKa'
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change K ((2⁻¹ : ℝ) • (a + a') v) = (2⁻¹ : ℝ) • (a + a') (K v)
  rw [map_smul]
  exact congrArg _ (congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) ↦ T v) h3)

omit [FiniteDimensional ℝ F] in
theorem commute_onePart {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hKa : Commute K (diagMap ω 1)) :
    Commute K (onePart ω) := by
  classical
  have h := commute_diagMap_comp (commute_diagMap_re h1 hKa) fun x ↦ if x = 1 then 1 else 0
  simpa [onePart] using h

omit [FiniteDimensional ℝ F] in
theorem commute_minusPart {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hKa : Commute K (diagMap ω 1)) :
    Commute K (minusPart ω) := by
  classical
  have h := commute_diagMap_comp (commute_diagMap_re h1 hKa) fun x ↦ if x = -1 then 1 else 0
  have h0 : ((1 : ℝ) = -1) = False := by simp; norm_num
  simpa [minusPart, h0] using h

/-- **Paths in a complex block.** Let `E` be the projection of `ℂ^q × F` onto the coordinates `j`
with `χ_j = 1`, where `χ_j` is `0` or `1`, and let `K` be an invertible operator that commutes with
`E` and with the multiplication by `i` on the range of `E`. Then `K E + (1 - E)` is joined to the
identity by invertible operators, which commute with every rotation that commutes with `K`. -/
theorem exists_path_of_complex_block {χ : Fin q → ℝ} (hχ : ∀ j, χ j = 0 ∨ χ j = 1)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hK : IsUnit K)
    (hE : Commute K (diagMap (fun j ↦ (χ j : ℂ)) 0))
    (hJ : Commute K (diagMap (fun j ↦ (χ j : ℂ) * Complex.I) 0)) :
    ∃ S : I → ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F), Continuous S ∧ S 0 = 1 ∧
      S 1 = blockMap K (diagMap (fun j ↦ (χ j : ℂ)) 0) ∧ (∀ t, IsUnit (S t)) ∧
      ∀ ω : Fin q → ℂ, Commute K (diagMap ω 1) → ∀ t, Commute (S t) (diagMap ω 1) := by
  set E : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (χ j : ℂ)) 0 with hEdef
  set J : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
    diagMap (fun j ↦ (χ j : ℂ) * Complex.I) 0 with hJdef
  have hEE : E * E = E := by
    simp only [hEdef, diagMap_mul]
    congr 1 <;> [(ext j; rcases hχ j with h | h <;> simp [h]); norm_num]
  let P : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := (K - 1) * E
  have hP1 : P = E * (K - 1) := by
    change (K - 1) * E = _
    rw [sub_mul, mul_sub, hE.eq, one_mul, mul_one]
  have hP2 (v) : (P v).2 = 0 := by
    rw [hP1]
    change (0 : ℝ) • _ = (0 : F)
    rw [zero_smul]
  have hPv (v : (Fin q → ℂ) × F) : P v = P (v.1, 0) := by
    change (K - 1) (E v) = (K - 1) (E (v.1, 0))
    congr 1
    simp [hEdef]
  have hPJ : P * J = J * P := by
    have h1 : E * J = J * E := by
      simp only [hEdef, hJdef, diagMap_mul, mul_comm]
    change (K - 1) * E * J = J * ((K - 1) * E)
    rw [mul_assoc, h1, ← mul_assoc, ← mul_assoc, sub_mul, mul_sub, hJ.eq, one_mul, mul_one]
  have hEP : E * P = P := by rw [hP1, ← mul_assoc, hEE]
  have hPE : P * E = P := by
    change (K - 1) * E * E = _
    rw [mul_assoc, hEE]
  have hPI (u : Fin q → ℂ) : (P (Complex.I • u, 0)).1 = Complex.I • (P (u, 0)).1 := by
    have h1 : E (Complex.I • u, 0) = J (u, 0) := by
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · simp [hEdef, hJdef, mul_assoc]
      · simp [hEdef, hJdef]
    have h2 : P (Complex.I • u, 0) = J (P (u, 0)) := by
      rw [← hPE]
      change P (E (Complex.I • u, 0)) = J ((P * E) (u, 0))
      rw [h1, hPE]
      exact congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) ↦ T (u, 0)) hPJ
    have h3 (y : (Fin q → ℂ) × F) : (J y).1 = Complex.I • (E y).1 := by
      funext j
      simp only [hEdef, hJdef, diagMap_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2, h3]
    exact congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) ↦
      Complex.I • (T (u, 0)).1) hEP
  let N : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
    { toFun := fun u ↦ (P (u, 0)).1
      map_add' := fun u v ↦ by
        rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun z u ↦ by
        have h1 : ((z • u, 0) : (Fin q → ℂ) × F) =
            z.re • (u, 0) + z.im • (Complex.I • u, 0) := by
          refine Prod.ext (funext fun j ↦ ?_) (by simp)
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul]
          conv_lhs => rw [← Complex.re_add_im z]
          ring
        rw [h1, map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hPI]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
        conv_rhs => rw [← Complex.re_add_im z]
        ring }
  have hN (u) : N u = (P (u, 0)).1 := rfl
  let D : ℂ → ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := fun z ↦ 1 + diagMap (fun _ ↦ z) 0 * P
  let C : ℂ → (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) := fun z ↦ LinearMap.id + z • N
  have hD (z v) : D z v = (C z v.1, v.2) := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · change v.1 j + z * (P v).1 j = v.1 j + z * (P (v.1, 0)).1 j
      rw [hPv]
    · change v.2 + (0 : ℝ) • (P v).2 = v.2
      rw [zero_smul, add_zero]
  have hDunit {z : ℂ} (hz : LinearMap.det (C z) ≠ 0) : IsUnit (D z) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have h1 : Function.Bijective (C z) :=
      (LinearMap.equivOfDetNeZero _ hz).bijective
    have h2 : (D z : ((Fin q → ℂ) × F) → ((Fin q → ℂ) × F)) =
        Prod.map (C z) id := funext fun v ↦ hD z v
    rw [h2]
    exact h1.prodMap Function.bijective_id
  have hD1 : D 1 = blockMap K E := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : diagMap (F := F) (fun _ : Fin q ↦ (1 : ℂ)) 0 (P v) = P v :=
      Prod.ext (by simp) (by simp [hP2])
    change v + diagMap (fun _ ↦ 1) 0 (P v) = K (E v) + (v - E v)
    rw [h1]
    change v + (K (E v) - E v) = _
    abel
  have hdet1 : LinearMap.det (C 1) ≠ 0 := by
    have h1 := isUnit_blockMap hEE hE hK
    rw [← hD1, ContinuousLinearMap.isUnit_iff_bijective] at h1
    have h2 : Function.Injective (C 1) := by
      intro u v huv
      have h3 : D 1 (u, 0) = D 1 (v, 0) := by rw [hD, hD, huv]
      exact congrArg Prod.fst (h1.1 h3)
    have h4 := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ h2)
    exact h4.ne_zero
  have hS := (countable_setOf_det_one_add_smul_eq_zero N).isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])
  obtain ⟨γ, hγ⟩ := hS.joinedIn 0 (by simp) 1 hdet1
  refine ⟨fun t ↦ D (γ t), ?_, ?_, ?_, fun t ↦ hDunit (hγ t), fun ω h t ↦ ?_⟩
  · have h1 : D = fun z ↦ 1 + (z.re • diagMap (F := F) (fun _ : Fin q ↦ (1 : ℂ)) 0 +
        z.im • diagMap (fun _ ↦ Complex.I) 0) * P := by
      funext z
      simp only [D]
      congr 2
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) (by simp)
      simp only [diagMap_apply, add_apply, smul_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    have h2 : Continuous D := by
      rw [h1]
      exact continuous_const.add (((Complex.continuous_re.smul continuous_const).add
        (Complex.continuous_im.smul continuous_const)).mul continuous_const)
    exact h2.comp γ.continuous
  · simp only [γ.source]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hD]
    simp [C]
  · simp only [γ.target, hD1]
  · have h1 (η : Fin q → ℂ) (c : ℝ) :
        Commute (diagMap (F := F) η c) (diagMap ω 1) := by
      change _ * _ = _ * _
      simp only [diagMap_mul, mul_comm]
    exact (Commute.one_left _).add_left
      ((h1 _ _).mul_left ((h.sub_left (Commute.one_left _)).mul_left (h1 _ _)))

/-- **Paths in the centralizer of a rotation.** Let `a` multiply the `j`-th coordinate of `ℂ^q × F`
by `ω_j`, where `ω_j = ± 1` or `Im ω_j > 0`. An invertible operator `K` that commutes with `a` and
has positive determinants on the eigenspaces of `a` for `1` and `-1` is joined to the identity by
invertible operators that commute with `a`. -/
theorem exists_centralizer_path {ω : Fin q → ℂ} (h1 : ∀ j, ‖ω j‖ = 1)
    (hω : ∀ j, ω j = 1 ∨ ω j = -1 ∨ 0 < (ω j).im)
    {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hK : IsUnit K)
    (hKa : Commute K (diagMap ω 1))
    (hd1 : 0 < LinearMap.det (blockMap K (onePart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F)))
    (hd2 : 0 < LinearMap.det (blockMap K (minusPart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F))) :
    ∃ S : I → ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F), Continuous S ∧ S 0 = 1 ∧ S 1 = K ∧
      (∀ t, IsUnit (S t)) ∧ ∀ t, Commute (S t) (diagMap ω 1) := by
  classical
  set a : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap ω 1 with ha
  have hω2 (j : Fin q) : (ω j).re ^ 2 + (ω j).im ^ 2 = 1 := by
    have h2 := Complex.sq_norm (ω j)
    rw [h1 j, Complex.normSq_apply] at h2
    linarith
  have him (j : Fin q) : 0 ≤ (ω j).im := by
    rcases hω j with h | h | h
    · simp [h]
    · simp [h]
    · exact h.le
  let a' : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (starRingEnd ℂ) (ω j)) 1
  have hKa' : Commute K a' := commute_diagMap_conj h1 hKa
  have hKc : Commute K (diagMap (fun j ↦ (((ω j).re : ℝ) : ℂ)) 1) := commute_diagMap_re h1 hKa
  -- the projections
  set E₁ := onePart (F := F) ω with hE₁
  set E₂ := minusPart (F := F) ω with hE₂
  let χ : ℝ → ℝ := fun x ↦ if x = 1 ∨ x = -1 then 0 else 1
  let E₃ : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) := diagMap (fun j ↦ (χ (ω j).re : ℂ)) 0
  have hc₁ : Commute K E₁ := commute_onePart h1 hKa
  have hc₂ : Commute K E₂ := commute_minusPart h1 hKa
  have hc₃ : Commute K E₃ := by
    have h := commute_diagMap_comp hKc χ
    simpa [E₃, χ] using h
  have hs₁ : E₁ * E₁ = E₁ := by
    simp only [hE₁, onePart, diagMap_mul]
    congr 1 <;> [(ext j; split_ifs <;> simp); norm_num]
  have hs₂ : E₂ * E₂ = E₂ := by
    simp only [hE₂, minusPart, diagMap_mul]
    congr 1 <;> [(ext j; split_ifs <;> simp); norm_num]
  have hs₃ : E₃ * E₃ = E₃ := by
    simp only [E₃, χ, diagMap_mul]
    congr 1 <;> [(ext j; split_ifs <;> simp); norm_num]
  have hneg (x : ℝ) (h : x = 1) : ¬ x = -1 := by rw [h]; norm_num
  have h12 : E₁ * E₂ = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : (ω j).re = 1 <;> simp [hE₁, hE₂, onePart, minusPart, h, hneg]
    · simp [hE₁, hE₂, onePart, minusPart]
  have h23 : (E₁ + E₂) * E₃ = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : (ω j).re = 1 <;> by_cases h' : (ω j).re = -1 <;>
        simp [hE₁, hE₂, onePart, minusPart, E₃, χ, h, h']
    · simp [hE₁, hE₂, onePart, minusPart, E₃]
  have hsum : E₁ + E₂ + E₃ = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : (ω j).re = 1 <;> by_cases h' : (ω j).re = -1 <;>
        simp [hE₁, hE₂, onePart, minusPart, E₃, χ, h, h']
      all_goals first | exact absurd h' (hneg _ h) | (left; norm_num)
    · simp [hE₁, hE₂, onePart, minusPart, E₃]
  -- the multiplication by `i` on the third block
  let κ : ℝ → ℝ := fun x ↦ (2 * √(1 - x ^ 2))⁻¹
  have hκ (j) : ((κ (ω j).re : ℝ) : ℂ) * (ω j - (starRingEnd ℂ) (ω j)) =
      (χ (ω j).re : ℂ) * Complex.I := by
    have h2 : √(1 - (ω j).re ^ 2) = (ω j).im := by
      rw [show 1 - (ω j).re ^ 2 = (ω j).im ^ 2 by linarith [hω2 j], Real.sqrt_sq (him j)]
    rw [Complex.sub_conj]
    simp only [κ, h2, χ]
    by_cases h : (ω j).im = 0
    · have h3 : (ω j).re = 1 ∨ (ω j).re = -1 := by
        have h4 := hω2 j
        rw [h, zero_pow two_ne_zero, add_zero] at h4
        exact sq_eq_one_iff.1 h4
      simp [h, h3]
    · have h3 : ¬ ((ω j).re = 1 ∨ (ω j).re = -1) := by
        intro h4
        have h5 := hω2 j
        apply h
        rcases h4 with h4 | h4 <;> rw [h4] at h5 <;> nlinarith
      rw [ite_eq_right h3]
      have h4 : ((ω j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      push_cast
      field_simp
  have hJ : Commute K (diagMap (fun j ↦ (χ (ω j).re : ℂ) * Complex.I) 0) := by
    have h2 : diagMap (F := F) (fun j ↦ (χ (ω j).re : ℂ) * Complex.I) 0 =
        diagMap (fun j ↦ ((κ (ω j).re : ℝ) : ℂ)) (κ 1) * (a - a') := by
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
      · change _ * v.1 j = _ * (ω j * v.1 j - (starRingEnd ℂ) (ω j) * v.1 j)
        rw [← sub_mul, ← mul_assoc, hκ]
      · change (0 : ℝ) • v.2 = κ 1 • ((1 : ℝ) • v.2 - (1 : ℝ) • v.2)
        rw [zero_smul, sub_self, smul_zero]
    rw [h2]
    exact (commute_diagMap_comp hKc κ).mul_right (hKa.sub_right hKa')
  obtain ⟨S₁, hS₁, h10, h11, hu₁, hb₁, hk₁⟩ := exists_path_of_idempotent hs₁ hc₁ hd1
  obtain ⟨S₂, hS₂, h20, h21, hu₂, hb₂, hk₂⟩ := exists_path_of_idempotent hs₂ hc₂ hd2
  obtain ⟨S₃, hS₃, h30, h31, hu₃, hb₃⟩ := exists_path_of_complex_block
    (fun j ↦ by simp only [χ]; split_ifs <;> simp) hK hc₃ hJ
  have haE (η : Fin q → ℂ) (c : ℝ) : Commute a (diagMap η c) := by
    change _ * _ = _ * _
    simp only [ha, diagMap_mul, mul_comm]
  refine ⟨fun t ↦ S₁ t * S₂ t * S₃ t, (hS₁.mul hS₂).mul hS₃, by simp [h10, h20, h30], ?_,
    fun t ↦ ((hu₁ t).mul (hu₂ t)).mul (hu₃ t), fun t ↦ Commute.mul_left (Commute.mul_left ?_ ?_)
      (hb₃ ω hKa t)⟩
  · have h2 : blockMap K (diagMap (fun j ↦ (χ (ω j).re : ℂ)) 0) = blockMap K E₃ := rfl
    simp only [h11, h21, h31]
    rw [h2, blockMap_mul_blockMap h12 hc₂, blockMap_mul_blockMap h23 hc₃, hsum, blockMap_one_right]
  · refine commute_of_block (hb₁ t) (hk₁ t) (haE _ _) (Commute.one_left _) ?_
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : (ω j).re = 1
      · have h2 : ω j = 1 := by
          rcases hω j with h3 | h3 | h3
          · exact h3
          · rw [h3] at h; norm_num at h
          · have h5 := hω2 j
            rw [h] at h5
            nlinarith
        simp [ha, hE₁, onePart, h2]
      · simp [ha, hE₁, onePart, h]
    · simp [ha, hE₁, onePart]
  · refine commute_of_block (hb₂ t) (hk₂ t) (haE _ _) (ε := -1)
      ((Commute.one_left _).neg_left) ?_
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : (ω j).re = -1
      · have h2 : ω j = -1 := by
          rcases hω j with h3 | h3 | h3
          · rw [h3] at h; norm_num at h
          · exact h3
          · have h5 := hω2 j
            rw [h] at h5
            nlinarith
        simp [ha, hE₂, minusPart, h2]
      · simp [ha, hE₂, minusPart, h]
    · simp [ha, hE₂, minusPart]

end Centralizer

end TopComb.CircleSigns
