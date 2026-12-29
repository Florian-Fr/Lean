module

public import SymRestr.Lib.Isometries
public import SymRestr.Lib.Torus.Spheres
public import SymRestr.Lib.Torus.Extension
public import Mathlib.Analysis.Complex.Isometry

/-!
# Zeros of torus-equivariant maps on the Stiefel manifold

The space `ℂˢ`, with its real inner product, is `ℝ^{2s}`, and the torus `T = (S¹)ˢ` acts on it by
rotations of the coordinates. So `T` acts on the space of linear isometries `X : ℂˢ → ℝⁿ`, the
Stiefel manifold `V_{2s}(ℝⁿ)`, by composition. The unit vectors
`z_j = (X e_j - i X (i e_j)) / √2 ∈ ℂⁿ`, `j = 1, …, s`, identify this space with the closed subset
of `(S^{2n-1})ˢ` where

`∑_k z_{i k} z_{j k} = 0` for `i ≤ j` and `∑_k z_{i k} \bar z_{j k} = 0` for `i < j`,

equations of the weights `e_i + e_j` and `e_i - e_j`. An equivariant map on the Stiefel manifold
extends to `(S^{2n-1})ˢ`, and the zeros of the extension that satisfy the equations are zeros of the
map. This reduces zeros on the Stiefel manifold to zeros on products of spheres.

* `SymRestr.torusRotation`: the action of `T` on `ℂˢ` by linear isometries;
* `SymRestr.isometryFrame`: the unit vectors `z_j`;
* `SymRestr.exists_isometryFrame_eq`: the description of the image by equations;
* `SymRestr.exists_zero_torus_isometries`: the criterion for zeros.
-/

@[expose] public section

noncomputable section

open Topology ComplexConjugate TopComb.TorusWeights

namespace SymRestr

variable {s n : ℕ}

/-! ### The action of the torus -/

/-- The action of the torus on `ℂˢ`: the coordinate `j` is multiplied by `t_j`. -/
def torusRotation (s : ℕ) :
    (Fin s → Circle) →* (PiLp 2 (fun _ : Fin s ↦ ℂ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin s ↦ ℂ)) where
  toFun t := LinearIsometryEquiv.piLpCongrRight 2 fun j ↦ rotation (t j)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem torusRotation_apply (t : Fin s → Circle) (u : PiLp 2 fun _ : Fin s ↦ ℂ)
    (j : Fin s) : torusRotation s t u j = t j * u j := by
  simp [torusRotation]

/-! ### Isometries as tuples of unit vectors -/

/-- The vector of `ℂˢ` with the entry `c` in the coordinate `j` and zeros elsewhere. -/
abbrev coordVec (j : Fin s) (c : ℂ) : PiLp 2 (fun _ : Fin s ↦ ℂ) := PiLp.single 2 j c

theorem norm_coordVec (j : Fin s) (c : ℂ) : ‖coordVec j c‖ = ‖c‖ := PiLp.norm_single ..

theorem torusRotation_coordVec (t : Fin s → Circle) (j : Fin s) (c : ℂ) :
    torusRotation s t (coordVec j c) = coordVec j (t j * c) := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem sum_coordVec (u : PiLp 2 fun _ : Fin s ↦ ℂ) : ∑ j, coordVec j (u j) = u := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

variable (X : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

theorem isometry_coordVec (j : Fin s) (c : ℂ) :
    X (coordVec j c) = c.re • X (coordVec j 1) + c.im • X (coordVec j Complex.I) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The vector `(X e_j - i X (i e_j)) / √2` of `ℂⁿ`. -/
def frameVec (j : Fin s) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    ((X (coordVec j 1) k : ℂ) - Complex.I * X (coordVec j Complex.I) k) / (√2 : ℝ)

theorem frameVec_apply (j : Fin s) (k : Fin n) : frameVec X j k =
    ((X (coordVec j 1) k : ℂ) - Complex.I * X (coordVec j Complex.I) k) / (√2 : ℝ) := rfl

theorem norm_frameVec (j : Fin s) : ‖frameVec X j‖ = 1 := by
  have h (c : ℂ) (hc : ‖c‖ = 1) : ∑ k, X (coordVec j c) k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, X.norm_map, norm_coordVec, hc, one_pow]
  have h₁ : ‖frameVec X j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h₂ (k : Fin n) : ‖frameVec X j k‖ ^ 2 =
        (X (coordVec j 1) k ^ 2 + X (coordVec j Complex.I) k ^ 2) / 2 := by
      rw [frameVec_apply, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    simp_rw [h₂]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h 1 norm_one, h _ Complex.norm_I]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₁

/-- The tuple of unit vectors `z_j = (X e_j - i X (i e_j)) / √2` of `ℂⁿ` of a linear isometry
`X : ℂˢ → ℝⁿ`. -/
def isometryFrame (j : Fin s) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨frameVec X j, mem_sphere_zero_iff_norm.2 (norm_frameVec X j)⟩

theorem coe_isometryFrame (j : Fin s) (k : Fin n) : (isometryFrame X j).1 k =
    ((X (coordVec j 1) k : ℂ) - Complex.I * X (coordVec j Complex.I) k) / (√2 : ℝ) := rfl

/-- The isometry in terms of its unit vectors. -/
theorem isometry_apply_eq (u : PiLp 2 fun _ : Fin s ↦ ℂ) (k : Fin n) :
    X u k = √2 * (∑ j, u j * (isometryFrame X j).1 k).re := by
  have h2 : √2 ≠ 0 := by positivity
  conv_lhs => rw [← sum_coordVec u, map_sum]
  rw [Complex.re_sum, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [isometry_coordVec, coe_isometryFrame, mul_div_assoc', Complex.div_ofReal_re]
  simp
  field_simp

theorem injective_isometryFrame : Function.Injective
    (isometryFrame : (PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → _) :=
  fun X Y h ↦ LinearIsometry.ext fun u ↦ by
    ext k
    rw [isometry_apply_eq, isometry_apply_eq, h]

theorem continuous_isometryFrame : Continuous
    (isometryFrame : (PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → _) := by
  refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  have h (c : ℂ) : Continuous fun X : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) ↦ ((X (coordVec j c) k : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj k).continuous.comp
      (continuous_isometry_apply_const _))
  exact ((h 1).sub (continuous_const.mul (h _))).div_const _

theorem isClosedEmbedding_isometryFrame : IsClosedEmbedding
    (isometryFrame : (PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → _) :=
  continuous_isometryFrame.isClosedEmbedding injective_isometryFrame

/-- The unit vectors of `X ∘ t` are `t_j z_j`. -/
theorem isometryFrame_comp_rotation (t : Fin s → Circle) :
    isometryFrame (X.comp (torusRotation s t).toLinearIsometry) = t • isometryFrame X := by
  refine funext fun j ↦ Subtype.ext ?_
  ext k
  have h (c : ℂ) : (X.comp (torusRotation s t).toLinearIsometry) (coordVec j c) =
      X (coordVec j (t j * c)) := congrArg X (torusRotation_coordVec t j c)
  rw [coe_isometryFrame, h, h, isometry_coordVec X j (t j * 1),
    isometry_coordVec X j (t j * Complex.I)]
  change _ = (t j : ℂ) * (isometryFrame X j).1 k
  rw [coe_isometryFrame, mul_div_assoc']
  congr 1
  apply Complex.ext <;> simp

/-! ### The equations of the Stiefel manifold -/

/-- **The equations of the Stiefel manifold.** Unit vectors `z₁, …, z_s ∈ ℂⁿ` with
`∑_k z_{i k} z_{j k} = 0` for all `i, j` and `∑_k z_{i k} \bar z_{j k} = 0` for `i ≠ j` are the
vectors `(X e_j - i X (i e_j)) / √2` of a linear isometry `X : ℂˢ → ℝⁿ`. -/
theorem exists_isometryFrame_eq (z : Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    (h₁ : ∀ i j, ∑ k, (z i).1 k * (z j).1 k = 0)
    (h₂ : ∀ i j, i ≠ j → ∑ k, (z i).1 k * conj ((z j).1 k) = 0) :
    ∃ X : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), isometryFrame X = z := by
  have h₃ (i : Fin s) : ∑ k, (z i).1 k * conj ((z i).1 k) = 1 := by
    have h := EuclideanSpace.norm_sq_eq (z i).1
    rw [norm_eq_of_mem_sphere, one_pow] at h
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h.symm
  let c (u : PiLp 2 fun _ : Fin s ↦ ℂ) (k : Fin n) : ℂ := ∑ j, u j * (z j).1 k
  let L : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun k ↦ √2 * (c u k).re
      map_add' := fun u v ↦ by
        ext k
        simp [c, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a u ↦ by
        ext k
        simp [c, mul_assoc, ← Finset.mul_sum, mul_left_comm] }
  have hL (u k) : L u k = √2 * (c u k).re := rfl
  have hc (u) : ∑ k, c u k * c u k = 0 := by
    simp only [c, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, h₁, mul_zero]
  have hc' (u) : ∑ k, c u k * conj (c u k) = ∑ j, u j * conj (u j) := by
    simp only [c, map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum, h₃, mul_one]
    · intro j _ hj
      rw [Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _, ← Finset.mul_sum,
        h₂ i j hj.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hn (u) : ‖L u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    have h (k) : L u k ^ 2 = (c u k * conj (c u k) + c u k * c u k).re := by
      rw [hL, mul_pow, Real.sq_sqrt zero_le_two]
      simp
      ring
    simp_rw [h]
    rw [← Complex.re_sum, Finset.sum_add_distrib, hc, hc', add_zero, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  refine ⟨⟨L, hn⟩, funext fun j ↦ Subtype.ext ?_⟩
  ext k
  have hv (a : ℂ) : c (coordVec j a) k = a * (z j).1 k := by
    refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_) fun h ↦ absurd (Finset.mem_univ j) h).trans ?_
    · simp [hi]
    · simp
  have hX (a : ℂ) : (⟨L, hn⟩ : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (coordVec j a) k = √2 * (a * (z j).1 k).re := by rw [← hv]; rfl
  have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √2 ≠ 0)
  rw [coe_isometryFrame, hX, hX, div_eq_iff (by exact_mod_cast h2)]
  apply Complex.ext <;> simp <;> ring

/-! ### The criterion for zeros -/

/-- A single weight gives a variable. -/
theorem sum_single_smul_X (i : Fin s) :
    ∑ j, ((Pi.single i 1 : Fin s → ℤ) j : ℚ) • (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) =
      MvPolynomial.X i := by
  simp [Pi.single_apply]

theorem prod_zpow_single (t : Fin s → Circle) (i : Fin s) :
    ∏ j, (t j : ℂ) ^ (Pi.single i 1 : Fin s → ℤ) j = t i := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) fun h ↦ absurd (Finset.mem_univ i) h]
  simp

/-- The pairs `i < j`. -/
abbrev IncreasingPairs (s : ℕ) : Type := Σ i : Fin s, ↥(Finset.Ioi i)

/-- The weights of the equations of the Stiefel manifold: `2 e_i`, and `e_i + e_j`, `e_i - e_j`
for `i < j`. -/
def equationWeight (s : ℕ) : Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → Fin s → ℤ :=
  Sum.elim (fun i ↦ Pi.single i 1 + Pi.single i 1)
    (Sum.elim (fun p ↦ Pi.single p.1 1 + Pi.single p.2.1 1)
      fun p ↦ Pi.single p.1 1 - Pi.single p.2.1 1)

/-- The product of the weights of the equations is `2ˢ ∏_i x_i ∏_{i<j} (x_i² - x_j²)`. -/
theorem prod_equationWeight : ∏ q, ∑ j, (equationWeight s q j : ℚ) •
    (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) = MvPolynomial.C (2 ^ s) * stiefelProd s ℚ := by
  have ha (i i' : Fin s) : ∑ j, (((Pi.single i 1 + Pi.single i' 1 : Fin s → ℤ) j : ℤ) : ℚ) •
      (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) = MvPolynomial.X i + MvPolynomial.X i' := by
    rw [← sum_single_smul_X i, ← sum_single_smul_X i', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, Int.cast_add, add_smul]
  have hb (i i' : Fin s) : ∑ j, (((Pi.single i 1 - Pi.single i' 1 : Fin s → ℤ) j : ℤ) : ℚ) •
      (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) = MvPolynomial.X i - MvPolynomial.X i' := by
    rw [← sum_single_smul_X i, ← sum_single_smul_X i', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, Int.cast_sub, sub_smul]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [equationWeight, Sum.elim_inl, Sum.elim_inr, ha, hb]
  rw [← Finset.prod_mul_distrib, Fintype.prod_sigma, stiefelProd, ← mul_assoc]
  congr 1
  · simp_rw [← two_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_coe_sort (Finset.Ioi i)]
    exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- The equations of the Stiefel manifold in `(S^{2n-1})ˢ`: `∑_k z_{i k}²`, and
`∑_k z_{i k} z_{j k}`, `∑_k z_{i k} \bar z_{j k}` for `i < j`. -/
def stiefelEquation (z : Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → ℂ :=
  Sum.elim (fun i ↦ ∑ k, (z i).1 k * (z i).1 k)
    (Sum.elim (fun p ↦ ∑ k, (z p.1).1 k * (z p.2.1).1 k)
      fun p ↦ ∑ k, (z p.1).1 k * conj ((z p.2.1).1 k))

theorem continuous_stiefelEquation : Continuous (stiefelEquation (s := s) (n := n)) := by
  have h (i : Fin s) (k : Fin n) : Continuous
      fun z : Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ (z i).1 k :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp
      (continuous_subtype_val.comp (continuous_apply i))
  refine continuous_pi fun q ↦ ?_
  rcases q with i | p | p <;> simp only [stiefelEquation, Sum.elim_inl, Sum.elim_inr] <;>
    refine continuous_finsetSum _ fun k _ ↦ ?_
  · exact (h i k).mul (h i k)
  · exact (h p.1 k).mul (h p.2.1 k)
  · exact (h p.1 k).mul (Complex.continuous_conj.comp (h p.2.1 k))

theorem stiefelEquation_smul (t : Fin s → Circle)
    (z : Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (q) :
    stiefelEquation (t • z) q = (∏ j, (t j : ℂ) ^ equationWeight s q j) * stiefelEquation z q := by
  have ha (i i' : Fin s) : ∏ j, (t j : ℂ) ^ (Pi.single i 1 + Pi.single i' 1 : Fin s → ℤ) j =
      t i * t i' := by
    rw [← prod_zpow_single t i, ← prod_zpow_single t i', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (Circle.coe_ne_zero _) _ _
  have hb (i i' : Fin s) : ∏ j, (t j : ℂ) ^ (Pi.single i 1 - Pi.single i' 1 : Fin s → ℤ) j =
      t i * conj (t i' : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← div_eq_mul_inv]
    conv_rhs => rw [← prod_zpow_single t i, ← prod_zpow_single t i', ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ zpow_sub₀ (Circle.coe_ne_zero _) _ _
  have hz (i : Fin s) (k : Fin n) : ((t • z) i).1 k = t i * (z i).1 k := rfl
  rcases q with i | p | p <;>
    simp only [stiefelEquation, equationWeight, Sum.elim_inl, Sum.elim_inr, ha, hb, hz,
      Finset.mul_sum, map_mul] <;> exact Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _

/-- A tuple of unit vectors that satisfies the equations comes from an isometry. -/
theorem exists_isometryFrame_of_stiefelEquation
    (z : Fin s → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (hz : stiefelEquation z = 0) :
    ∃ X : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), isometryFrame X = z := by
  have h₁ (i : Fin s) : ∑ k, (z i).1 k * (z i).1 k = 0 := congrFun hz (.inl i)
  have h₂ (i j : Fin s) (h : i < j) : ∑ k, (z i).1 k * (z j).1 k = 0 :=
    congrFun hz (.inr (.inl ⟨i, j, Finset.mem_Ioi.2 h⟩))
  have h₃ (i j : Fin s) (h : i < j) : ∑ k, (z i).1 k * conj ((z j).1 k) = 0 :=
    congrFun hz (.inr (.inr ⟨i, j, Finset.mem_Ioi.2 h⟩))
  refine exists_isometryFrame_eq z (fun i j ↦ ?_) fun i j hij ↦ ?_
  · rcases lt_trichotomy i j with h | rfl | h
    · exact h₂ i j h
    · exact h₁ i
    · simpa only [mul_comm] using h₂ j i h
  · rcases lt_or_gt_of_ne hij with h | h
    · exact h₃ i j h
    · have h' := congrArg conj (h₃ j i h)
      simpa only [map_sum, map_mul, Complex.conj_conj, map_zero, mul_comm] using h'

/-- **Zeros on the Stiefel manifold.** Let the torus `T = (S¹)ˢ` act on the space of linear
isometries `X : ℂˢ → ℝⁿ` by rotations of the coordinates of `ℂˢ`, and let `f` be a continuous map
from this space to `ℂ^ι` with `f_l (X ∘ t) = t^{w_l} f_l (X)` for weights `w_l ∈ ℤˢ`. If

`∏_l ∑_j w_{l j} x_j · ∏_i x_i · ∏_{i<j} (x_i² - x_j²)`

is not in the ideal `(x₁ⁿ, …, x_sⁿ)` of `ℚ[x₁, …, x_s]`, then `f` has a zero. -/
theorem exists_zero_torus_isometries {ι : Type*} [Fintype ι] (w : ι → Fin s → ℤ)
    (hw : (∏ l, ∑ j, (w l j : ℚ) • MvPolynomial.X j) * stiefelProd s ℚ ∉
      Ideal.span (Set.range fun j : Fin s ↦ (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) ^ n))
    (f : (PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ι → ℂ)
    (hf : Continuous f)
    (hfw : ∀ (t : Fin s → Circle) X l, f (X.comp (torusRotation s t).toLinearIsometry) l =
      (∏ j, (t j : ℂ) ^ w l j) * f X l) :
    ∃ X, f X = 0 := by
  -- the equivariant extension of `f` to the product of spheres
  choose F hF hFf using fun l ↦ exists_extension_character (char (w l)).toMonoidHom
    (char (w l)).continuous_toFun (isClosedEmbedding_isometryFrame (s := s) (n := n))
    ⟨fun X ↦ f X l, (continuous_apply l).comp hf⟩ fun t X ↦
      ⟨_, isometryFrame_comp_rotation X t,
        (hfw t X l).trans (congrArg (· * f X l) (coe_char (w l) t).symm)⟩
  have hw' : ∏ q, ∑ j, ((Sum.elim w (equationWeight s) q j : ℤ) : ℚ) • MvPolynomial.X j ∉
      Ideal.span (Set.range fun j : Fin s ↦ (MvPolynomial.X j : MvPolynomial (Fin s) ℚ) ^ n) := by
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [prod_equationWeight, mul_left_comm]
    intro h
    refine hw ?_
    have h' := Ideal.mul_mem_left _ (MvPolynomial.C ((2 ^ s)⁻¹ : ℚ)) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul] at h'
  obtain ⟨z, hz⟩ := exists_zero_torus_spheres (Sum.elim w (equationWeight s)) hw'
    (fun z ↦ Sum.elim (fun l ↦ F l z) (stiefelEquation z))
    (continuous_pi fun q ↦ by
      rcases q with l | q
      · exact (F l).continuous
      · exact (continuous_apply q).comp continuous_stiefelEquation)
    fun t z q ↦ by
      rcases q with l | q
      · exact (hF l t z).trans (congrArg (· * F l z) (coe_char (w l) t))
      · exact stiefelEquation_smul t z q
  obtain ⟨X, rfl⟩ := exists_isometryFrame_of_stiefelEquation z
    (funext fun q ↦ congrFun hz (Sum.inr q))
  exact ⟨X, funext fun l ↦ (hFf l X).symm.trans (congrFun hz (Sum.inl l))⟩

end SymRestr
