module

public import SymRestr.RealSubspaces.Transversal
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Bilinear equations for the vectors of a frame

For a linear isometry `X : ℂˢ → ℝⁿ` let `z_j = (X e_j - i X (i e_j)) / √2`. We compute the products
`∑_k z_{jk} w_k` and `∑_k z̄_{jk} w_k` for the vectors `w = X a + i X b` of the complexification of
the image of `X`:

`z_j · X a = \bar a_j / √2` and `\bar z_j · X a = a_j / √2`.

* `SymRestr.dotB`, `SymRestr.conjV`: the bilinear product of `ℂⁿ` and the complex conjugation;
* `SymRestr.dotB_frameVec`, `SymRestr.dotB_conjV_frameVec`: the formulas above;
* `SymRestr.eq_zero_of_dotB`: if both products of `z_j` with `X a + i X b` vanish, then
  `a_j = b_j = 0`;
* `SymRestr.hasFDerivAt_dotAt`: derivatives of the products `z_i · z_j` and `\bar z_i · z_j`.
-/

@[expose] public section

noncomputable section

open Set Topology Module ComplexConjugate
open scoped InnerProductSpace

namespace SymRestr

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {s n p : ℕ}

/-- The bilinear product `∑_k z_k w_k` of `ℂⁿ`. -/
def dotB (n : ℕ) : (𝔼 n) →ₗ[ℂ] (𝔼 n) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun z w => ∑ k, z k * w k)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])

theorem dotB_apply (z w : 𝔼 n) : dotB n z w = ∑ k, z k * w k := rfl

theorem dotB_comm (z w : 𝔼 n) : dotB n z w = dotB n w z := by
  simp only [dotB_apply, mul_comm]

/-- The complex conjugation of `ℂⁿ`. -/
def conjV (n : ℕ) : (𝔼 n) →ₗ[ℝ] 𝔼 n where
  toFun z := WithLp.toLp 2 fun k => conj (z k)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem conjV_apply (z : 𝔼 n) (k : Fin n) : conjV n z k = conj (z k) := rfl

theorem inner_eq_dotB (z w : 𝔼 n) : ⟪z, w⟫_ℂ = dotB n (conjV n z) w := by
  rw [PiLp.inner_apply, dotB_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem conjV_smul (c : ℂ) (z : 𝔼 n) : conjV n (c • z) = conj c • conjV n z := by
  ext k
  simp

/-- The inclusion `ℝⁿ → ℂⁿ`. -/
def realV (n : ℕ) : (ℝ^n) →ₗ[ℝ] 𝔼 n where
  toFun x := WithLp.toLp 2 fun k => (x k : ℂ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem realV_apply (x : ℝ^n) (k : Fin n) : realV n x k = (x k : ℂ) := rfl

theorem dotB_realV (x y : ℝ^n) : dotB n (realV n x) (realV n y) = (⟪x, y⟫_ℝ : ℂ) := by
  rw [dotB_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem conjV_realV (x : ℝ^n) : conjV n (realV n x) = realV n x := by ext; simp

/-- The real and the imaginary part of a vector of `ℂᵖ`. -/
theorem exists_realV_add (w : 𝔼 p) : ∃ x y : ℝ^p, w = realV p x + Complex.I • realV p y :=
  ⟨WithLp.toLp 2 fun k => (w k).re, WithLp.toLp 2 fun k => (w k).im, by
    ext k
    simpa [mul_comm] using (Complex.re_add_im (w k)).symm⟩

theorem complexify_realV (Z : (ℝ^p) →L[ℝ] ℝ^n) (x : ℝ^p) :
    complexify Z (realV p x) = realV n (Z x) := by
  ext k
  rw [complexify_apply, realV_apply, apply_eq_sum_single]
  simp

/-! ### The vectors of a frame -/

theorem frameVec_eq (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) : frameVec X j =
    ((√2 : ℝ) : ℂ)⁻¹ •
      (realV n (X (coordVec j 1)) - Complex.I • realV n (X (coordVec j Complex.I))) := by
  ext k
  rw [frameVec_apply]
  simp [div_eq_inv_mul]

theorem inner_coordVec (j : Fin s) (c : ℂ) (a : CSpace s) :
    ⟪(coordVec j c : CSpace s), a⟫_ℝ = ⟪c, a j⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- `z_j · X a = \bar a_j / √2`. -/
theorem dotB_frameVec (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) (a : CSpace s) :
    dotB n (frameVec X j) (realV n (X a)) = ((√2 : ℝ) : ℂ)⁻¹ * conj (a j) := by
  rw [frameVec_eq, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, dotB_realV, dotB_realV, X.inner_map_map, X.inner_map_map, inner_coordVec,
    inner_coordVec, smul_eq_mul]
  congr 1
  apply Complex.ext <;> simp [Complex.inner]

/-- `\bar z_j · X a = a_j / √2`. -/
theorem dotB_conjV_frameVec (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) (a : CSpace s) :
    dotB n (conjV n (frameVec X j)) (realV n (X a)) = ((√2 : ℝ) : ℂ)⁻¹ * a j := by
  have h : conj (dotB n (frameVec X j) (realV n (X a))) =
      dotB n (conjV n (frameVec X j)) (realV n (X a)) := by
    simp [dotB_apply]
  rw [← h, dotB_frameVec]
  simp

theorem inv_sqrt_two_ne_zero : ((√2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (by positivity : √2 ≠ 0))

/-- The equations of the Stiefel manifold for a frame. -/
theorem dotB_frameVec_frameVec (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (i j : Fin s) :
    dotB n (frameVec X i) (frameVec X j) = 0 := by
  rw [frameVec_eq X j, map_smul, map_sub, map_smul, dotB_frameVec, dotB_frameVec]
  by_cases h : i = j
  · subst h
    simp only [PiLp.single_apply, ite_true, map_one, Complex.conj_I, smul_eq_mul]
    linear_combination (((√2 : ℝ) : ℂ)⁻¹) ^ 2 * Complex.I_mul_I
  · simp [h]

theorem dotB_conjV_frameVec_frameVec (X : CSpace s →ₗᵢ[ℝ] ℝ^n) {i j : Fin s} (h : i ≠ j) :
    dotB n (conjV n (frameVec X i)) (frameVec X j) = 0 := by
  rw [frameVec_eq X j, map_smul, map_sub, map_smul, dotB_conjV_frameVec, dotB_conjV_frameVec]
  simp [h]

/-- Unit vectors with the equations of the Stiefel manifold come from an isometry. -/
theorem exists_frameVec_eq {z : Fin s → 𝔼 n} (hz : z ∈ unitSpheres (Fin s) n)
    (h₁ : ∀ i j, dotB n (z i) (z j) = 0)
    (h₂ : ∀ i j, i ≠ j → dotB n (conjV n (z i)) (z j) = 0) :
    ∃ X : CSpace s →ₗᵢ[ℝ] ℝ^n, frameVec X = z := by
  obtain ⟨X, hX⟩ := exists_isometryFrame_eq (fun j => ⟨z j, mem_sphere_zero_iff_norm.2 (hz j)⟩) h₁
    fun i j hij => by
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (h₂ j i hij.symm)
      exact mul_comm _ _
  exact ⟨X, funext fun j => congrArg Subtype.val (congrFun hX j)⟩

/-- A vector of the complexification of the image of an isometry. -/
theorem exists_complexify_eq {X : CSpace s →ₗᵢ[ℝ] ℝ^n} {Z : (ℝ^p) →ₗᵢ[ℝ] ℝ^n}
    (hZ : LinearMap.range Z.toLinearMap = LinearMap.range X.toLinearMap) (w : 𝔼 p) :
    ∃ a b : CSpace s, complexify Z.toContinuousLinearMap w =
      realV n (X a) + Complex.I • realV n (X b) ∧ (a = 0 → b = 0 → w = 0) := by
  obtain ⟨x, y, rfl⟩ := exists_realV_add w
  obtain ⟨c, hc⟩ := exists_isometryEquiv_of_range_eq hZ
  refine ⟨c x, c y, ?_, fun hx hy => ?_⟩
  · rw [map_add, map_smul, complexify_realV, complexify_realV, hc]
    rfl
  · rw [LinearIsometryEquiv.map_eq_zero_iff] at hx hy
    rw [hx, hy]
    simp

theorem dotB_frameVec_add (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) (a b : CSpace s) :
    dotB n (frameVec X j) (realV n (X a) + Complex.I • realV n (X b)) =
      ((√2 : ℝ) : ℂ)⁻¹ * (conj (a j) + Complex.I * conj (b j)) := by
  rw [map_add, map_smul, dotB_frameVec, dotB_frameVec, smul_eq_mul]
  ring

theorem dotB_conjV_frameVec_add (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) (a b : CSpace s) :
    dotB n (conjV n (frameVec X j)) (realV n (X a) + Complex.I • realV n (X b)) =
      ((√2 : ℝ) : ℂ)⁻¹ * (a j + Complex.I * b j) := by
  rw [map_add, map_smul, dotB_conjV_frameVec, dotB_conjV_frameVec, smul_eq_mul]
  ring

/-- If both products of `z_j` with `X a + i X b` vanish, then `a_j = b_j = 0`. -/
theorem eq_zero_of_dotB {X : CSpace s →ₗᵢ[ℝ] ℝ^n} {j : Fin s} {a b : CSpace s}
    (h₁ : dotB n (frameVec X j) (realV n (X a) + Complex.I • realV n (X b)) = 0)
    (h₂ : dotB n (conjV n (frameVec X j)) (realV n (X a) + Complex.I • realV n (X b)) = 0) :
    a j = 0 ∧ b j = 0 := by
  rw [dotB_frameVec_add] at h₁
  rw [dotB_conjV_frameVec_add] at h₂
  have h3 := (mul_eq_zero.1 h₁).resolve_left inv_sqrt_two_ne_zero
  have h4 := (mul_eq_zero.1 h₂).resolve_left inv_sqrt_two_ne_zero
  have h5 := Complex.ext_iff.1 h3
  have h6 := Complex.ext_iff.1 h4
  simp at h5 h6
  constructor <;> apply Complex.ext <;> simp <;> linarith [h5.1, h5.2, h6.1, h6.2]

theorem dotB_realV_add (x : ℝ^n) (y y' : ℝ^n) :
    dotB n (realV n x) (realV n y + Complex.I • realV n y') = 0 ↔ ⟪x, y⟫_ℝ = 0 ∧ ⟪x, y'⟫_ℝ = 0 := by
  rw [map_add, map_smul, dotB_realV, dotB_realV, Complex.ext_iff]
  simp

/-- A real vector is orthogonal to `z_j` if and only if it is orthogonal to `X (ℂ e_j)`. -/
theorem dotB_realV_frameVec (x : ℝ^n) (X : CSpace s →ₗᵢ[ℝ] ℝ^n) (j : Fin s) :
    dotB n (realV n x) (frameVec X j) = 0 ↔ ∀ c, ⟪x, X (coordVec j c)⟫_ℝ = 0 := by
  rw [frameVec_eq, map_smul, smul_eq_zero_iff_right inv_sqrt_two_ne_zero, sub_eq_add_neg,
    ← smul_neg, ← map_neg, dotB_realV_add, inner_neg_right, neg_eq_zero]
  refine ⟨fun h c => ?_, fun h => ⟨h 1, h Complex.I⟩⟩
  rw [isometry_coordVec, inner_add_right, inner_smul_right, inner_smul_right, h.1, h.2]
  simp

/-! ### Derivatives -/

theorem hasFDerivAt_bilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (β : F →ₗ[ℝ] F →ₗ[ℝ] ℂ) (z : F) :
    HasFDerivAt (fun z => β z z) (LinearMap.toContinuousLinearMap (β z + β.flip z)) z := by
  refine (β.toContinuousBilinearMap.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) z)
    (hasFDerivAt_id (𝕜 := ℝ) z)).congr_fderiv ?_
  ext v
  simp

/-- The real bilinear form `(z, w) ↦ (T z_i) · w_j` on `(ℂⁿ)ˢ`. -/
def dotAt (T : (𝔼 n) →ₗ[ℝ] 𝔼 n) (i j : Fin s) :
    (Fin s → 𝔼 n) →ₗ[ℝ] (Fin s → 𝔼 n) →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun z w => dotB n (T (z i)) (w j)) (fun _ _ _ => by simp)
    (fun c z w => by
      rw [Pi.smul_apply, map_smul, ← Complex.coe_smul, map_smul]
      rfl) (fun _ _ _ => by simp)
    (fun c z w => by simp [← Complex.coe_smul])

theorem hasFDerivAt_dotAt (T : (𝔼 n) →ₗ[ℝ] 𝔼 n) (i j : Fin s) (z : Fin s → 𝔼 n) :
    HasFDerivAt (fun z : Fin s → 𝔼 n => dotB n (T (z i)) (z j))
      (LinearMap.toContinuousLinearMap (dotAt T i j z + (dotAt T i j).flip z)) z :=
  hasFDerivAt_bilinear (dotAt T i j) z

/-- The derivative of a linear function of `z_j`. -/
theorem hasFDerivAt_dotB_const (x : 𝔼 n) (j : Fin s) (z : Fin s → 𝔼 n) :
    HasFDerivAt (fun z : Fin s → 𝔼 n => dotB n x (z j)) (LinearMap.toContinuousLinearMap
      ((dotB n x ∘ₗ LinearMap.proj j : (Fin s → 𝔼 n) →ₗ[ℂ] ℂ).restrictScalars ℝ)) z :=
  (LinearMap.toContinuousLinearMap
    ((dotB n x ∘ₗ LinearMap.proj j : (Fin s → 𝔼 n) →ₗ[ℂ] ℂ).restrictScalars ℝ)).hasFDerivAt

end SymRestr
