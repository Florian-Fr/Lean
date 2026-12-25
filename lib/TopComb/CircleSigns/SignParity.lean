module

public import TopComb.CircleSigns.CentralizerPaths
public import Mathlib.LinearAlgebra.Complex.Determinant

@[expose] public section

/-!
# The parity of the change of the weights

Let `w = exp(2 π i u / r)` with `u` odd, and let `m` and `m'` be two families of integers with
`m'_j - m_j = r n_j`. The path `exp(2 π i u t / r)` from `1` to `w` acts on `ℂ^q × F` through the
weights `m`, and through the weights `m'`; at `w` the two operators coincide. Suppose that the two
paths of operators are joined, up to a stable summand `V`, by a homotopy which is constant at `1`
and at `w`, and that at the end of the homotopy the coordinates are changed by an operator `K`,
which commutes with `w`.

* `TopComb.CircleSigns.even_sum_iff_of_square`: `∑ n_j` is even if and only if `K` has positive
  determinant on the eigenspace of `w` for the eigenvalue `-1`.

The determinant on the eigenspace for `1` plays no role: a reflection in this eigenspace changes
`m_j` to `-m_j` for some `m_j` divisible by `r`, which changes the sum of the `n_j` by an even
number.
-/

noncomputable section

open Module Set unitInterval

namespace TopComb.CircleSigns

variable {q : ℕ} {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operator of `exp(2 π i x)` on `ℂ^q × F` for the weights `m_j` on the coordinates of `ℂ^q`
and the weight `0` on `F`. -/
def weightRot (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Fin q → ℤ) (x : ℝ) :
    ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
  diagMap (fun j ↦ (Circle.exp (2 * Real.pi * (m j * x)) : ℂ)) 1

omit [FiniteDimensional ℝ F] in
theorem weightRot_add (m : Fin q → ℤ) (x y : ℝ) :
    weightRot F m (x + y) = weightRot F m x * weightRot F m y := by
  rw [weightRot, weightRot, weightRot, diagMap_mul, mul_one]
  congr 1
  funext j
  rw [← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  ring

omit [FiniteDimensional ℝ F] in
theorem weightRot_zero (m : Fin q → ℤ) : weightRot F m 0 = 1 := by
  simp only [weightRot, mul_zero, Circle.exp_zero, Circle.coe_one]
  exact diagMap_one

omit [FiniteDimensional ℝ F] in
theorem isUnit_weightRot (m : Fin q → ℤ) (x : ℝ) : IsUnit (weightRot F m x) :=
  ⟨⟨weightRot F m x, weightRot F m (-x), by rw [← weightRot_add, add_neg_cancel, weightRot_zero],
    by rw [← weightRot_add, neg_add_cancel, weightRot_zero]⟩, rfl⟩

/-- An operator of `ℂ^q × F` extended to `ℂ^q × F × V` by the identity of `V`. -/
def stab (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (E →L[ℝ] E) →* ((E × V) →L[ℝ] (E × V)) where
  toFun T := T.prodMap (.id ℝ V)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [FiniteDimensional ℝ V] in
theorem continuous_stab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (stab V (E := E)) :=
  (ContinuousLinearMap.prodMapL ℝ E E V V).continuous.comp
    (continuous_id.prodMk (continuous_const (y := ContinuousLinearMap.id ℝ V)))

/-- The parity for homotopies without a change of coordinates on the eigenspaces for `± 1`. -/
theorem even_sum_of_square {r : ℕ} (hr : 0 < r) {u : ℤ} (hu : Odd u) {m m' n : Fin q → ℤ}
    (hn : ∀ j, m' j - m j = r * n j)
    {U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)} (hU : Continuous U)
    (hu' : ∀ x, IsUnit (U x)) (h0 : ∀ s, U (s, 0) = 1)
    (h1 : ∀ s, U (s, 1) = stab V (weightRot F m (u / r)))
    (h2 : ∀ t : I, U (0, t) = stab V (weightRot F m (u / r * t)))
    (h3 : ∀ t : I, U (1, t) = stab V (weightRot F m' (u / r * t))) :
    Even (∑ j, n j) := by
  let α : (((Fin q → ℂ) × F) × V) ≃L[ℝ] ((Fin q → ℂ) × (F × V)) :=
    ContinuousLinearEquiv.prodAssoc ℝ (Fin q → ℂ) F V
  let L₀ : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V) := fun x ↦
    U x * stab V (weightRot F m (-(u / r * x.2)))
  have hw : Continuous fun x : ℝ ↦ weightRot F m x := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    simp only [weightRot, diagMap_apply]
    fun_prop
  have hL₀ : Continuous L₀ := hU.mul (continuous_stab.comp (hw.comp (by fun_prop)))
  have hL₀u (x) : IsUnit (L₀ x) := (hu' x).mul ((isUnit_weightRot _ _).map _)
  have hself (x y : ℝ) (m₁ : Fin q → ℤ) (h : y = -x) :
      (stab V (weightRot F m₁ x) * stab V (weightRot F m₁ y) :
        (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)) = 1 := by
    rw [← map_mul, ← weightRot_add, h, add_neg_cancel, weightRot_zero, map_one]
  have key := even_sum_of_rotation_homotopy (F := F × V) (fun j ↦ u * n j)
    (fun x ↦ α.toContinuousLinearMap ∘L L₀ x ∘L α.symm.toContinuousLinearMap)
    (continuous_const.clm_comp (hL₀.clm_comp continuous_const))
    (fun x ↦ α.bijective.comp (((ContinuousLinearMap.isUnit_iff_bijective).1 (hL₀u x)).comp
      α.symm.bijective))
    (fun t ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun t v ↦ ?_)
  · rw [← Finset.mul_sum] at key
    exact (Int.even_mul.1 key).resolve_left (Int.not_even_iff_odd.2 hu)
  · have h : L₀ (0, t) = 1 := by
      simp only [L₀, h2]
      exact hself _ _ _ rfl
    simp only [h]
    exact ContinuousLinearMap.ext fun v ↦ α.apply_symm_apply v
  · have h : L₀ (s, 0) = 1 := by
      simp only [L₀, h0, one_mul, Icc.coe_zero, mul_zero, neg_zero, weightRot_zero, map_one]
    simp only [h]
    exact ContinuousLinearMap.ext fun v ↦ α.apply_symm_apply v
  · have h : L₀ (s, 1) = 1 := by
      simp only [L₀, h1]
      exact hself _ _ _ (by simp)
    simp only [h]
    exact ContinuousLinearMap.ext fun v ↦ α.apply_symm_apply v
  · have h : weightRot F m' (u / r * t) * weightRot F m (-(u / r * t)) =
        diagMap (fun j ↦ (turns (fun j ↦ u * n j) t j : ℂ)) 1 := by
      rw [weightRot, weightRot, diagMap_mul, mul_one]
      congr 1
      funext j
      rw [← Circle.coe_mul, ← Circle.exp_add, turns]
      congr 2
      have h4 : (m' j : ℝ) = m j + r * n j := by
        have := hn j
        exact_mod_cast eq_add_of_sub_eq' this
      have h5 : (r : ℝ) ≠ 0 := by positivity
      rw [h4]
      push_cast
      field_simp
      ring
    have h5 : L₀ (1, t) = stab V (diagMap (fun j ↦ (turns (fun j ↦ u * n j) t j : ℂ)) 1) := by
      simp only [L₀, h3]
      rw [← map_mul, h]
    simp only [h5]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact one_smul ℝ v.2.1

/-! ### Reflections -/

/-- The operator of `ℂ^q × F` that conjugates the coordinates `j` with `b j = true` and is `τ` on
`F`. -/
def flipMap (b : Fin q → Bool) (τ : F →L[ℝ] F) : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
  (ContinuousLinearMap.pi fun j ↦
    (if b j then Complex.conjCLE.toContinuousLinearMap else .id ℝ ℂ) ∘L
      ContinuousLinearMap.proj j).prodMap τ

omit [FiniteDimensional ℝ F] in
@[simp]
theorem flipMap_apply (b : Fin q → Bool) (τ : F →L[ℝ] F) (v : (Fin q → ℂ) × F) :
    flipMap b τ v = (fun j ↦ if b j then (starRingEnd ℂ) (v.1 j) else v.1 j, τ v.2) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change (if b j then Complex.conjCLE.toContinuousLinearMap else .id ℝ ℂ) (v.1 j) = _
  split_ifs with hb <;> simp [hb]

omit [FiniteDimensional ℝ F] in
theorem flipMap_mul_diagMap (b : Fin q → Bool) (τ : F →L[ℝ] F) (ω : Fin q → ℂ) (c : ℝ) :
    flipMap b τ * diagMap ω c =
      diagMap (fun j ↦ if b j then (starRingEnd ℂ) (ω j) else ω j) c * flipMap b τ := by
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
  · simp only [mul_apply_eq_comp, flipMap_apply, diagMap_apply]
    split_ifs <;> simp
  · simp

omit [FiniteDimensional ℝ F] in
theorem flipMap_mul_flipMap (b : Fin q → Bool) {τ : F →L[ℝ] F} (hτ : τ * τ = 1) :
    flipMap b τ * flipMap b τ = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
  · simp only [mul_apply_eq_comp, flipMap_apply]
    split_ifs <;> simp
  · simp only [mul_apply_eq_comp, flipMap_apply]
    exact congrArg (fun T : F →L[ℝ] F ↦ T v.2) hτ

/-- The weights in the coordinates changed by a reflection. -/
def flipWeight (b : Fin q → Bool) (m : Fin q → ℤ) (j : Fin q) : ℤ := if b j then -m j else m j

omit [FiniteDimensional ℝ F] in
theorem flipMap_mul_weightRot (b : Fin q → Bool) (τ : F →L[ℝ] F) (m : Fin q → ℤ) (x : ℝ) :
    flipMap b τ * weightRot F m x = weightRot F (flipWeight b m) x * flipMap b τ := by
  rw [weightRot, flipMap_mul_diagMap, weightRot]
  congr 3
  funext j
  rw [flipWeight]
  split_ifs
  · rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    congr 2
    push_cast
    ring
  · rfl

theorem det_flipMap_single (j : Fin q) :
    LinearMap.det (flipMap (F := F) (fun l ↦ decide (l = j)) 1 : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) =
      -1 := by
  have h : (flipMap (F := F) (fun l ↦ decide (l = j)) 1 : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) =
      LinearMap.prodMap (LinearMap.pi fun l ↦
        ((if l = j then Complex.conjAe.toLinearEquiv.toLinearMap else LinearMap.id :
          ℂ →ₗ[ℝ] ℂ)).comp (LinearMap.proj l)) LinearMap.id := by
    refine LinearMap.ext fun v ↦ Prod.ext (funext fun l ↦ ?_) rfl
    change (flipMap (F := F) (fun l ↦ decide (l = j)) 1 v).1 l =
      (if l = j then Complex.conjAe.toLinearEquiv.toLinearMap else LinearMap.id : ℂ →ₗ[ℝ] ℂ) (v.1 l)
    rw [flipMap_apply]
    by_cases hl : l = j <;> simp [hl]
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_pi]
  rw [Finset.prod_eq_single j]
  · simp only [ite_true]
    exact Complex.det_conjAe
  · intro l _ hl
    rw [ite_eq_right hl, LinearMap.det_id]
  · simp

/-- A real vector space of positive dimension has a reflection. -/
theorem exists_reflection (hF : 0 < finrank ℝ F) :
    ∃ τ : F →L[ℝ] F, τ * τ = 1 ∧ LinearMap.det (τ : F →ₗ[ℝ] F) = -1 := by
  let b := finBasis ℝ F
  let i : Fin (finrank ℝ F) := ⟨0, hF⟩
  let d : Fin (finrank ℝ F) → ℝ := fun l ↦ if l = i then -1 else 1
  let S : F →ₗ[ℝ] F := Matrix.toLin b b (Matrix.diagonal d)
  have hS : S ∘ₗ S = LinearMap.id := by
    rw [← Matrix.toLin_mul b b b, Matrix.diagonal_mul_diagonal, ← Matrix.toLin_one b,
      ← Matrix.diagonal_one]
    congr 2
    funext l
    simp only [d]
    split_ifs <;> norm_num
  refine ⟨S.toContinuousLinearMap, ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hS v, ?_⟩
  change LinearMap.det S = -1
  rw [LinearMap.det_toLin, Matrix.det_diagonal]
  simp [d]

/-! ### The blocks of a reflection -/

section Blocks

omit [FiniteDimensional ℝ F]

theorem flipMap_mul_real (b : Fin q → Bool) (τ : F →L[ℝ] F) (c : Fin q → ℝ) (c₀ : ℝ) :
    flipMap b τ * diagMap (fun j ↦ (c j : ℂ)) c₀ =
      diagMap (fun j ↦ (c j : ℂ)) c₀ * flipMap b τ := by
  rw [flipMap_mul_diagMap]
  congr 2
  funext j
  split_ifs <;> simp

theorem blockMap_flipMap_of_one {b : Fin q → Bool} {τ : F →L[ℝ] F} {c : Fin q → ℝ} {c₀ : ℝ}
    (h : ∀ j, b j = true → c j = 1) (h₀ : τ = 1 ∨ c₀ = 1) :
    blockMap (flipMap b τ) (diagMap (fun j ↦ (c j : ℂ)) c₀) = flipMap b τ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change flipMap b τ (diagMap _ c₀ v) + (v - diagMap _ c₀ v) = _
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases hb : b j = true
    · simp [hb, h j hb]
    · simp [hb]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

theorem blockMap_flipMap_of_zero {b : Fin q → Bool} {τ : F →L[ℝ] F} {c : Fin q → ℝ} {c₀ : ℝ}
    (h : ∀ j, b j = true → c j = 0) (h₀ : τ = 1 ∨ c₀ = 0) :
    blockMap (flipMap b τ) (diagMap (fun j ↦ (c j : ℂ)) c₀) = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change flipMap b τ (diagMap _ c₀ v) + (v - diagMap _ c₀ v) = v
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases hb : b j = true
    · simp [hb, h j hb]
    · simp [hb]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

end Blocks

/-- The values of `exp(2 π i x)` on the coordinates of `ℂ^q`, for the weights `m_j`. -/
def weightVal (m : Fin q → ℤ) (x : ℝ) (j : Fin q) : ℂ :=
  (Circle.exp (2 * Real.pi * (m j * x)) : ℂ)

/-- **A homotopy between two families of weights.** For `w = exp(2 π i u / r)`, with `u` odd and
prime to `r`, a homotopy `U` between the paths of operators of `exp(2 π i u t / r)`, `0 ≤ t ≤ 1`, on
`ℂ^q × F × V` for two families of weights `m` and `m' = m + r n`; at the end of the homotopy the
coordinates are changed by the operators `K` of `ℂ^q × F` and `K'` of `V`. -/
structure IsWeightSquare (r : ℕ) (u : ℤ) (m m' n : Fin q → ℤ)
    (K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) (K' : V →L[ℝ] V)
    (U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)) : Prop where
  r_pos : 0 < r
  odd_u : Odd u
  isCoprime : IsCoprime u r
  weight_sub : ∀ j, m' j - m j = r * n j
  continuous : Continuous U
  isUnit : ∀ x, IsUnit (U x)
  isUnit_left : IsUnit K
  isUnit_right : IsUnit K'
  commute : Commute K (weightRot F m (u / r))
  apply_zero : ∀ s, U (s, 0) = 1
  apply_one : ∀ s, U (s, 1) = stab V (weightRot F m (u / r))
  zero_apply : ∀ t : I, U (0, t) = stab V (weightRot F m (u / r * t))
  one_apply : ∀ t : I, K.prodMap K' * U (1, t) =
    stab V (weightRot F m' (u / r * t)) * K.prodMap K'

namespace IsWeightSquare

variable {r : ℕ} {u : ℤ} {m m' n : Fin q → ℤ}
  {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} {K' : V →L[ℝ] V}
  {U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem weightVal_eq (h : IsWeightSquare r u m m' n K K' U) (j : Fin q) :
    weightVal m' (u / r) j = weightVal m (u / r) j := by
  have h1 : (r : ℝ) ≠ 0 := by exact_mod_cast h.r_pos.ne'
  have h2 : (m' j : ℝ) = m j + r * n j := by exact_mod_cast eq_add_of_sub_eq' (h.weight_sub j)
  rw [weightVal, weightVal, show 2 * Real.pi * (m' j * (u / r : ℝ)) =
    2 * Real.pi * (m j * (u / r)) + ((n j * u : ℤ) : ℝ) * (2 * Real.pi) by
      rw [h2]; push_cast; field_simp]
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The parity if the determinants on both eigenspaces are positive and all other eigenvalues lie in
the upper half plane. -/
theorem even_sum_of_pos (h : IsWeightSquare r u m m' n K K' U)
    (hω : ∀ j, weightVal m (u / r) j = 1 ∨ weightVal m (u / r) j = -1 ∨
      0 < (weightVal m (u / r) j).im)
    (hd1 : 0 < LinearMap.det (blockMap K (onePart (weightVal m (u / r))) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F)))
    (hd2 : 0 < LinearMap.det (blockMap K (minusPart (weightVal m (u / r))) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F))) :
    Even (∑ j, n j) := by
  obtain ⟨S, hS, hS0, hS1, hSu, hSa⟩ := exists_centralizer_path (F := F)
    (fun j ↦ Circle.norm_coe _) hω h.isUnit_left h.commute hd1 hd2
  have hScont : Continuous fun s ↦ stab V (S s) := continuous_stab.comp hS
  have hTu (s) : IsUnit (stab V (S s) : (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)) :=
    (hSu s).map _
  have hTc : Continuous fun s ↦
      Ring.inverse (stab V (S s) : (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    obtain ⟨x, hx⟩ := hTu s
    have h1 : ContinuousAt Ring.inverse (stab V (S s)) := hx ▸ NormedRing.inverse_continuousAt x
    exact h1.comp (f := fun s ↦ stab V (S s)) hScont.continuousAt
  refine even_sum_of_square (V := V) h.r_pos h.odd_u h.weight_sub
    (U := fun x ↦ stab V (S x.1) * U x * Ring.inverse (stab V (S x.1)))
    (((hScont.comp continuous_fst).mul h.continuous).mul
      (hTc.comp continuous_fst)) (fun x ↦ ((hTu _).mul (h.isUnit x)).mul (hTu _).ringInverse)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [h.apply_zero, mul_one]
    exact Ring.mul_inverse_cancel _ (hTu s)
  · simp only [h.apply_one]
    rw [← map_mul, (show S s * weightRot F m (u / r) = weightRot F m (u / r) * S s from hSa s),
      map_mul, mul_assoc, Ring.mul_inverse_cancel _ (hTu s), mul_one]
  · simp only [h.zero_apply, hS0, map_one, one_mul, Ring.inverse_one, mul_one]
  · simp only [hS1]
    have h1 := h.one_apply t
    obtain ⟨k, hk⟩ := h.isUnit_right
    let Q : (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V) :=
      (ContinuousLinearMap.id ℝ _).prodMap (k⁻¹ : (V →L[ℝ] V)ˣ)
    have h2 : Q * K.prodMap K' = stab V K := by
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
      change ((k⁻¹ : (V →L[ℝ] V)ˣ) * K' : V →L[ℝ] V) v.2 = v.2
      rw [← hk, Units.inv_mul]
      rfl
    have h3 (T : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) : Q * stab V T = stab V T * Q := rfl
    have h4 := congrArg (Q * ·) h1
    simp only [← mul_assoc, h2, h3] at h4
    rw [mul_assoc (stab V _) Q, h2] at h4
    have hKu : IsUnit (stab V K) := h.isUnit_left.map _
    rw [h4, mul_assoc, Ring.mul_inverse_cancel _ hKu, mul_one]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- The square in the coordinates changed by a reflection at both ends. -/
theorem flip_both (h : IsWeightSquare r u m m' n K K' U) (b : Fin q → Bool) :
    IsWeightSquare r u (flipWeight b m) (flipWeight b m') (flipWeight b n)
      (flipMap b 1 * K * flipMap b 1) K'
      (fun x ↦ stab V (flipMap b 1) * U x * stab V (flipMap b 1)) := by
  have hT : flipMap (F := F) b 1 * flipMap b 1 = 1 := flipMap_mul_flipMap b (mul_one 1)
  have hTu : IsUnit (flipMap (F := F) b 1) := ⟨⟨_, _, hT, hT⟩, rfl⟩
  have hT' : (stab V (flipMap (F := F) b 1) * stab V (flipMap b 1) :
      (((Fin q → ℂ) × F) × V) →L[ℝ] _) = 1 := by rw [← map_mul, hT, map_one]
  have hTw (m₁ : Fin q → ℤ) (x : ℝ) : flipMap b 1 * weightRot F m₁ x * flipMap b 1 =
      weightRot F (flipWeight b m₁) x := by rw [flipMap_mul_weightRot, mul_assoc, hT, mul_one]
  have hTw' (m₁ : Fin q → ℤ) (x : ℝ) : (stab V (flipMap b 1) * stab V (weightRot F m₁ x) *
      stab V (flipMap b 1) : (((Fin q → ℂ) × F) × V) →L[ℝ] _) =
      stab V (weightRot F (flipWeight b m₁) x) := by rw [← map_mul, ← map_mul, hTw]
  refine ⟨h.r_pos, h.odd_u, h.isCoprime, fun j ↦ ?_,
    (continuous_const.mul h.continuous).mul continuous_const,
    fun x ↦ ((hTu.map _).mul (h.isUnit x)).mul (hTu.map _), (hTu.mul h.isUnit_left).mul hTu,
    h.isUnit_right, ?_, fun s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 := h.weight_sub j
    simp only [flipWeight]
    split_ifs
    · rw [mul_neg, ← h1]; ring
    · exact h1
  · rw [← hTw]
    change _ * _ = _ * _
    calc flipMap b 1 * K * flipMap b 1 * (flipMap b 1 * weightRot F m (u / r) * flipMap b 1)
        = flipMap b 1 * K * (flipMap b 1 * flipMap b 1) * weightRot F m (u / r) *
          flipMap b 1 := by simp only [mul_assoc]
      _ = flipMap b 1 * (K * weightRot F m (u / r)) * flipMap b 1 := by
          rw [hT, mul_one]; simp only [mul_assoc]
      _ = flipMap b 1 * weightRot F m (u / r) * (flipMap b 1 * flipMap b 1) * K *
          flipMap b 1 := by rw [h.commute.eq, hT, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  · simp only [h.apply_zero, mul_one, hT']
  · simp only [h.apply_one, hTw']
  · simp only [h.zero_apply, hTw']
  · have h1 : (flipMap b 1 * K * flipMap b 1).prodMap K' =
      stab V (flipMap b 1) * K.prodMap K' * stab V (flipMap b 1) := rfl
    have h2 (X : (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V)) :
        stab V (flipMap b 1) * (stab V (flipMap b 1) * X) = X := by
      rw [← mul_assoc, hT', one_mul]
    rw [h1, ← hTw']
    simp only [mul_assoc, h2]
    rw [← mul_assoc (K.prodMap K'), h.one_apply, mul_assoc]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- The square with a reflection at the end `1`, in coordinates on which `w` is real. -/
theorem flip_end (h : IsWeightSquare r u m m' n K K' U) {b : Fin q → Bool} {τ : F →L[ℝ] F}
    (hτ : τ * τ = 1) {n' : Fin q → ℤ} (hn' : ∀ j, flipWeight b m' j - m j = r * n' j)
    (hb : ∀ j, b j = true → (starRingEnd ℂ) (weightVal m (u / r) j) = weightVal m (u / r) j) :
    IsWeightSquare r u m (flipWeight b m') n' (flipMap b τ * K) K' U := by
  have hT : flipMap (F := F) b τ * flipMap b τ = 1 := flipMap_mul_flipMap b hτ
  have hTu : IsUnit (flipMap (F := F) b τ) := ⟨⟨_, _, hT, hT⟩, rfl⟩
  have h1 : Commute (flipMap (F := F) b τ) (weightRot F m (u / r)) := by
    change flipMap b τ * diagMap (weightVal m (u / r)) 1 =
      diagMap (weightVal m (u / r)) 1 * flipMap b τ
    rw [flipMap_mul_diagMap]
    congr 2
    funext j
    split_ifs with h2
    · exact hb j h2
    · rfl
  refine ⟨h.r_pos, h.odd_u, h.isCoprime, hn', h.continuous, h.isUnit, hTu.mul h.isUnit_left,
    h.isUnit_right, h1.mul_left h.commute, h.apply_zero, h.apply_one, h.zero_apply, fun t ↦ ?_⟩
  have h2 : (flipMap b τ * K).prodMap K' = stab V (flipMap b τ) * K.prodMap K' := rfl
  rw [h2, mul_assoc, h.one_apply, ← mul_assoc, ← map_mul, flipMap_mul_weightRot, map_mul, mul_assoc]

omit [FiniteDimensional ℝ F] in
theorem isIdempotent_onePart (ω : Fin q → ℂ) : onePart (F := F) ω * onePart ω = onePart ω := by
  simp only [onePart, diagMap_mul]
  congr 1 <;> [(ext j; split_ifs <;> simp); norm_num]

omit [FiniteDimensional ℝ F] in
theorem isIdempotent_minusPart (ω : Fin q → ℂ) :
    minusPart (F := F) ω * minusPart ω = minusPart ω := by
  simp only [minusPart, diagMap_mul]
  congr 1 <;> [(ext j; split_ifs <;> simp); norm_num]

/-- The parity if the determinants on both eigenspaces are positive. -/
theorem even_sum_of_pos' (h : IsWeightSquare r u m m' n K K' U)
    (hd1 : 0 < LinearMap.det (blockMap K (onePart (weightVal m (u / r))) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F)))
    (hd2 : 0 < LinearMap.det (blockMap K (minusPart (weightVal m (u / r))) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F))) :
    Even (∑ j, n j) := by
  classical
  let b : Fin q → Bool := fun j ↦ decide ((weightVal m (u / r) j).im < 0)
  have hT : flipMap (F := F) b 1 * flipMap b 1 = 1 := flipMap_mul_flipMap b (mul_one 1)
  have hval (j) : weightVal (flipWeight b m) (u / r) j =
      if b j then (starRingEnd ℂ) (weightVal m (u / r) j) else weightVal m (u / r) j := by
    simp only [weightVal, flipWeight]
    split_ifs
    · rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
      congr 2
      push_cast
      ring
    · rfl
  have hre (j) : (weightVal (flipWeight b m) (u / r) j).re = (weightVal m (u / r) j).re := by
    rw [hval]
    split_ifs <;> simp
  have hdet {E : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hE : flipMap b 1 * E = E * flipMap b 1)
      (hd : 0 < LinearMap.det (blockMap K E : _ →ₗ[ℝ] ((Fin q → ℂ) × F))) :
      0 < LinearMap.det (blockMap (flipMap b 1 * K * flipMap b 1) E :
        _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
    have h1 : blockMap (flipMap b 1 * K * flipMap b 1) E =
        flipMap b 1 * blockMap K E * flipMap b 1 := by
      rw [blockMap, blockMap, mul_add, add_mul, mul_assoc _ _ E, hE, mul_sub, mul_one, hE, sub_mul,
        hT, mul_assoc E, hT, mul_one]
      simp only [mul_assoc]
    have h2 : LinearMap.det (flipMap (F := F) b 1 : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) *
        LinearMap.det (flipMap (F := F) b 1 : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = 1 := by
      rw [← LinearMap.det_comp]
      exact (congrArg (fun T : ((Fin q → ℂ) × F) →L[ℝ] _ ↦
        LinearMap.det (T : _ →ₗ[ℝ] ((Fin q → ℂ) × F))) hT).trans LinearMap.det_id
    rw [h1]
    change 0 < LinearMap.det (((flipMap b 1 : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)).toLinearMap
      ∘ₗ (blockMap K E).toLinearMap) ∘ₗ
        (flipMap b 1 : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)).toLinearMap)
    rw [LinearMap.det_comp, LinearMap.det_comp, mul_right_comm, h2, one_mul]
    exact hd
  have key := (h.flip_both b).even_sum_of_pos (fun j ↦ ?_) ?_ ?_
  · have h1 : ∑ j, n j = ∑ j, flipWeight b n j + 2 * ∑ j, if b j then n j else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [flipWeight]
      split_ifs <;> ring
    rw [h1]
    exact key.add (even_two_mul _)
  · have h1 : (weightVal m (u / r) j).re ^ 2 + (weightVal m (u / r) j).im ^ 2 = 1 := by
      have h2 := Complex.sq_norm (weightVal m (u / r) j)
      rw [weightVal, Circle.norm_coe, Complex.normSq_apply] at h2
      rw [weightVal]
      linarith
    rw [hval]
    by_cases h2 : (weightVal m (u / r) j).im < 0
    · refine Or.inr (Or.inr ?_)
      simp only [b, h2, decide_true, ite_true, Complex.conj_im]
      linarith
    · simp only [b, h2, decide_false, Bool.false_eq_true, ite_false]
      rcases (not_lt.1 h2).eq_or_lt with h3 | h3
      · rw [← h3, zero_pow two_ne_zero, add_zero] at h1
        rcases sq_eq_one_iff.1 h1 with h4 | h4
        · exact Or.inl (Complex.ext h4 h3.symm)
        · exact Or.inr (Or.inl (Complex.ext h4 (by simp [← h3])))
      · exact Or.inr (Or.inr h3)
  · have h1 : onePart (F := F) (weightVal (flipWeight b m) (u / r)) =
        onePart (weightVal m (u / r)) := by simp only [onePart, hre]
    rw [h1]
    exact hdet (flipMap_mul_real _ _ _ _) hd1
  · have h1 : minusPart (F := F) (weightVal (flipWeight b m) (u / r)) =
        minusPart (weightVal m (u / r)) := by simp only [minusPart, hre]
    rw [h1]
    exact hdet (flipMap_mul_real _ _ _ _) hd2

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
theorem exists_two_mul_weight (h : IsWeightSquare r u m m' n K K' U) {j : Fin q}
    (hj : weightVal m (u / r) j = 1 ∨ weightVal m (u / r) j = -1) :
    ∃ k : ℤ, 2 * m j = r * k ∧ (weightVal m (u / r) j = 1 → Even k) ∧
      (weightVal m (u / r) j = -1 → Odd k) := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast h.r_pos.ne'
  have h1 : Circle.exp (2 * Real.pi * (m j * (u / r)) + 2 * Real.pi * (m j * (u / r))) = 1 := by
    refine Circle.ext ?_
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_one]
    change weightVal m (u / r) j * weightVal m (u / r) j = 1
    rcases hj with hj | hj <;> rw [hj] <;> norm_num
  obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 h1
  have h2 : 2 * m j * u = l * r := by
    have h3 : (2 * m j * u : ℝ) = l * r := by
      have hpi := Real.pi_ne_zero
      field_simp at hl
      linarith
    exact_mod_cast h3
  obtain ⟨k, hk⟩ : (r : ℤ) ∣ 2 * m j :=
    h.isCoprime.symm.dvd_of_dvd_mul_right ⟨l, by rw [h2, mul_comm]⟩
  have hk' : (2 * m j : ℝ) = r * k := by exact_mod_cast hk
  have h4 : weightVal m (u / r) j = (Circle.exp ((k * u : ℤ) * Real.pi) : ℂ) := by
    rw [weightVal]
    congr 2
    push_cast
    field_simp
    linear_combination (u : ℝ) * hk'
  have h5 (a : ℤ) (ha : Even a) : (Circle.exp (a * Real.pi) : ℂ) = 1 := by
    obtain ⟨c, rfl⟩ := ha
    rw [show ((c + c : ℤ) : ℝ) * Real.pi = c * (2 * Real.pi) by push_cast; ring,
      Circle.exp_int_mul_two_pi, Circle.coe_one]
  have h6 (a : ℤ) (ha : Odd a) : (Circle.exp (a * Real.pi) : ℂ) = -1 := by
    obtain ⟨c, rfl⟩ := ha
    rw [show ((2 * c + 1 : ℤ) : ℝ) * Real.pi = c * (2 * Real.pi) + Real.pi by push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul]
    simp
  refine ⟨k, hk, fun h7 ↦ ?_, fun h7 ↦ ?_⟩
  · by_contra h8
    rw [h4, h6 _ ((Int.not_even_iff_odd.1 h8).mul h.odd_u)] at h7
    norm_num at h7
  · by_contra h8
    rw [h4, h5 _ ((Int.not_odd_iff_even.1 h8).mul_right u)] at h7
    norm_num at h7

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- The square with a reflection of one coordinate at the end `1`. -/
theorem exists_flip_single (h : IsWeightSquare r u m m' n K K' U) {j : Fin q}
    (hj : weightVal m (u / r) j = 1 ∨ weightVal m (u / r) j = -1) :
    ∃ m'' n'' : Fin q → ℤ, ∃ k : ℤ,
      IsWeightSquare r u m m'' n'' (flipMap (fun l ↦ decide (l = j)) 1 * K) K' U ∧
      ∑ l, n'' l = ∑ l, n l - 2 * n j - k ∧ (weightVal m (u / r) j = 1 → Even k) ∧
      (weightVal m (u / r) j = -1 → Odd k) := by
  obtain ⟨k, hk, h1, h2⟩ := h.exists_two_mul_weight hj
  refine ⟨_, fun l ↦ n l + if l = j then -2 * n j - k else 0, k,
    h.flip_end (mul_one 1) (fun l ↦ ?_) (fun l hl ↦ ?_), ?_, h1, h2⟩
  · have h3 := h.weight_sub l
    simp only [flipWeight, decide_eq_true_eq]
    split_ifs with hl
    · subst hl
      linear_combination -h3 - hk
    · rw [add_zero, h3]
  · obtain rfl : l = j := by simpa using hl
    rcases hj with hj | hj <;> rw [hj] <;> simp
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ite_true]
    ring

/-- **The parity of the change of the weights.** At the end of a homotopy between two families of
weights `m` and `m' = m + r n` let the coordinates be changed by the operator `K`. The sum of the
integers `n_j` is even if and only if the determinant of `K` on the eigenspace of `w` for the
eigenvalue `-1` is positive. -/
theorem even_sum_iff (h : IsWeightSquare r u m m' n K K' U) :
    Even (∑ j, n j) ↔ 0 < LinearMap.det (blockMap K (minusPart (weightVal m (u / r))) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
  classical
  -- the determinants of the blocks
  have hne {m' n : Fin q → ℤ} {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)}
      (h : IsWeightSquare r u m m' n K K' U) {E : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)}
      (hE : E * E = E) (hKE : Commute K E) :
      LinearMap.det (blockMap K E : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) ≠ 0 := by
    have h1 := (ContinuousLinearMap.isUnit_iff_bijective).1 (isUnit_blockMap hE hKE h.isUnit_left)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
      (blockMap K E : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) h1)).ne_zero
  have hmul {T K E : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)} (hE : E * E = E)
      (hKE : Commute K E) : LinearMap.det (blockMap (T * K) E : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) =
        LinearMap.det (blockMap T E : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) *
          LinearMap.det (blockMap K E : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) := by
    rw [← blockMap_mul hE hKE, ← LinearMap.det_comp]
    rfl
  have hone : LinearMap.det ((1 : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) :
      _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = 1 := LinearMap.det_id
  set ω := weightVal m (u / r) with hω
  have hω1 (j) : ‖ω j‖ = 1 := Circle.norm_coe _
  have hreal (j) (hj : (ω j).re = 1 ∨ (ω j).re = -1) : ω j = 1 ∨ ω j = -1 := by
    have h2 := Complex.sq_norm (ω j)
    rw [hω1, Complex.normSq_apply] at h2
    have h3 : (ω j).im = 0 := by
      rcases hj with hj | hj <;> rw [hj] at h2 <;> nlinarith
    exact hj.imp (fun hj ↦ Complex.ext hj h3) fun hj ↦ Complex.ext hj (by simp [h3])
  have hneg : (1 : ℝ) ≠ -1 := by norm_num
  -- a positive determinant for the eigenvalue `-1`
  have step1 {m' n : Fin q → ℤ} {K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)}
      (h : IsWeightSquare r u m m' n K K' U)
      (hd : 0 < LinearMap.det (blockMap K (minusPart ω) : _ →ₗ[ℝ] ((Fin q → ℂ) × F))) :
      Even (∑ j, n j) := by
    have hc1 : Commute K (onePart ω) := commute_onePart hω1 h.commute
    have hc2 : Commute K (minusPart ω) := commute_minusPart hω1 h.commute
    rcases (hne h (isIdempotent_onePart ω) hc1).lt_or_gt with h1 | h1
    · by_cases hj : ∃ j, (ω j).re = 1
      · obtain ⟨j, hj⟩ := hj
        have hj1 : ω j = 1 := (hreal j (Or.inl hj)).resolve_right fun h2 ↦ by
          rw [h2] at hj; norm_num at hj
        obtain ⟨m'', n'', k, h2, h3, h4, -⟩ := h.exists_flip_single (Or.inl hj1)
        have h5 := h2.even_sum_of_pos' ?_ ?_
        · rw [h3] at h5
          have h6 := (h5.add (h4 hj1)).add (even_two_mul (n j))
          rwa [show ∑ l, n l - 2 * n j - k + k + 2 * n j = ∑ l, n l by ring] at h6
        · rw [hmul (isIdempotent_onePart ω) hc1, onePart, blockMap_flipMap_of_one
            (fun l hl ↦ by obtain rfl : l = j := by simpa using hl
                           simp [hj]) (Or.inl rfl), det_flipMap_single]
          rw [onePart] at h1
          linarith
        · rw [hmul (isIdempotent_minusPart ω) hc2, minusPart, blockMap_flipMap_of_zero
            (fun l hl ↦ by obtain rfl : l = j := by simpa using hl
                           simp [hj, hneg]) (Or.inl rfl), hone, one_mul]
          exact hd
      · push Not at hj
        rcases (finrank ℝ F).eq_zero_or_pos with hF | hF
        · have : Subsingleton F := finrank_zero_iff.1 hF
          have h2 : onePart (F := F) ω = 0 := ContinuousLinearMap.ext fun v ↦
            Prod.ext (funext fun j ↦ by simp [onePart, hj j]) (Subsingleton.elim _ _)
          rw [h2, blockMap, mul_zero, zero_add, sub_zero, hone] at h1
          norm_num at h1
        · obtain ⟨τ, hτ, hτd⟩ := exists_reflection hF
          have h2 := h.flip_end (b := fun _ ↦ false) hτ (n' := n)
            (fun j ↦ by simpa [flipWeight] using h.weight_sub j) (fun j hj ↦ by simp at hj)
          refine h2.even_sum_of_pos' ?_ ?_
          · rw [hmul (isIdempotent_onePart ω) hc1, onePart, blockMap_flipMap_of_one
              (fun l hl ↦ by simp at hl) (Or.inr rfl)]
            have h3 : LinearMap.det (flipMap (fun _ : Fin q ↦ false) τ :
                _ →ₗ[ℝ] ((Fin q → ℂ) × F)) = -1 := by
              have h4 : (flipMap (fun _ : Fin q ↦ false) τ : _ →ₗ[ℝ] ((Fin q → ℂ) × F)) =
                  LinearMap.prodMap LinearMap.id (τ : F →ₗ[ℝ] F) :=
                LinearMap.ext fun v ↦ flipMap_apply _ _ v
              rw [h4, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hτd]
            rw [h3]
            rw [onePart] at h1
            linarith
          · rw [hmul (isIdempotent_minusPart ω) hc2, minusPart, blockMap_flipMap_of_zero
              (fun l hl ↦ by simp at hl) (Or.inr rfl), hone, one_mul]
            exact hd
    · exact h.even_sum_of_pos' h1 hd
  refine ⟨fun h1 ↦ ?_, step1 h⟩
  have hc2 : Commute K (minusPart ω) := commute_minusPart hω1 h.commute
  refine (hne h (isIdempotent_minusPart ω) hc2).lt_or_gt.resolve_left fun h2 ↦ ?_
  by_cases hj : ∃ j, (ω j).re = -1
  · obtain ⟨j, hj⟩ := hj
    have hj1 : ω j = -1 := (hreal j (Or.inr hj)).resolve_left fun h2 ↦ by
      rw [h2] at hj; norm_num at hj
    obtain ⟨m'', n'', k, h3, h4, -, h5⟩ := h.exists_flip_single (Or.inr hj1)
    have h6 := step1 h3 ?_
    · rw [h4] at h6
      have h7 := (h1.sub (even_two_mul (n j))).sub h6
      rw [sub_sub_cancel] at h7
      exact Int.not_even_iff_odd.2 (h5 hj1) h7
    · rw [hmul (isIdempotent_minusPart ω) hc2, minusPart, blockMap_flipMap_of_one
        (fun l hl ↦ by obtain rfl : l = j := by simpa using hl
                       simp [hj]) (Or.inl rfl), det_flipMap_single]
      rw [minusPart] at h2
      linarith
  · push Not at hj
    have h3 : minusPart (F := F) ω = 0 := ContinuousLinearMap.ext fun v ↦
      Prod.ext (funext fun j ↦ by simp [minusPart, hj j]) (by simp [minusPart])
    rw [h3, blockMap, mul_zero, zero_add, sub_zero, hone] at h2
    norm_num at h2

end IsWeightSquare

end TopComb.CircleSigns
