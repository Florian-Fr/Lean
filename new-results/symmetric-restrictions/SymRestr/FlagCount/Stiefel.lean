module

public import SymRestr.Lib.Torus.Isometries
public import SymRestr.Lib.SignedCount.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Stiefel manifold as a set of tuples of complex unit vectors

An orthonormal frame `(p₁, q₁, …, p_s, q_s)` of `ℝⁿ` corresponds to the tuple of the unit vectors
`z_j = (p_j - i q_j) / √2` of `ℂⁿ`. So the Stiefel manifold `V_{2s}(ℝⁿ)` is the set of all
`z ∈ (ℂⁿ)ˢ` with `|z_j| = 1`, `∑_k z_{i k} z_{j k} = 0` for all `i, j`, and `⟨z_i, z_j⟩ = 0` for
`i ≠ j`. The torus `(S¹)ˢ` acts on it by `(t z)_j = t_j z_j`.

* `SymRestr.stiefelFrames s n`: this set;
* `SymRestr.range_isometryFrame`: it is the image of the space of linear isometries `ℂˢ → ℝⁿ`;
* `SymRestr.stiefelRelation`: its equations in the product of the unit spheres, in an order in
  which they have the weights `2 e_i`, and `e_i + e_j`, `e_j - e_i` for `i < j`;
* `SymRestr.stiefelTangent z`: the tangent space at `z`, given by the linearized equations;
* `SymRestr.mem_stiefelTangent_iff_exists_curve`: it consists of the velocities of the curves in
  the Stiefel manifold;
* `SymRestr.stiefelHorizontal z`: the tangent vectors which are orthogonal to the torus orbit,
  that is, the tangent space of the manifold `Fl_{n,s} = V_{2s}(ℝⁿ) / (S¹)ˢ` at the class of `z`.
-/

@[expose] public section

noncomputable section

open Module Matrix
open scoped InnerProductSpace ComplexConjugate

namespace SymRestr

variable {s n : ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-! ### The set and its equations -/

/-- The **Stiefel manifold** `V_{2s}(ℝⁿ)` as the set of all tuples `z ∈ (ℂⁿ)ˢ` of unit vectors with
`∑_k z_{i k} z_{j k} = 0` for all `i, j` and `⟨z_i, z_j⟩ = 0` for `i ≠ j`. -/
def stiefelFrames (s n : ℕ) : Set (Fin s → EuclideanSpace ℂ (Fin n)) :=
  {z | (∀ j, ‖z j‖ = 1) ∧ (∀ i j, ∑ k, z i k * z j k = 0) ∧ ∀ i j, i ≠ j → ⟪z i, z j⟫_ℂ = 0}

theorem inner_eq_sum (x y : 𝔼 n) : ⟪x, y⟫_ℂ = ∑ k, y k * conj (x k) := by
  simp [PiLp.inner_apply]

/-- The set `stiefelFrames s n` is the image of the space of linear isometries `X : ℂˢ → ℝⁿ` under
the map `X ↦ (z_j)_j`, `z_j = (X e_j - i X (i e_j)) / √2`. -/
theorem range_isometryFrame :
    (Set.range fun (X : PiLp 2 (fun _ : Fin s ↦ ℂ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (j : Fin s) ↦
      ((isometryFrame X j : Metric.sphere (0 : 𝔼 n) 1) : 𝔼 n)) = stiefelFrames s n := by
  ext z
  constructor
  · rintro ⟨X, rfl⟩
    have hp (u v : PiLp 2 fun _ : Fin s ↦ ℂ) :
        ∑ k, X u k * X v k = ⟪u, v⟫_ℝ := by
      rw [← X.inner_map_map, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h2 : (√2 : ℂ) * √2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    have hc (i j : Fin s) (a b : ℂ) : ⟪coordVec i a, coordVec j b⟫_ℝ =
        if i = j then ⟪a, b⟫_ℝ else 0 := by
      rw [PiLp.inner_apply]
      split_ifs with h
      · subst h
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = i
        · subst hk
          simp [h]
        · simp [hk]
    refine ⟨fun j ↦ norm_frameVec X j, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · have h (k : Fin n) : (isometryFrame X i).1 k * (isometryFrame X j).1 k =
          ((X (coordVec i 1) k * X (coordVec j 1) k -
            X (coordVec i Complex.I) k * X (coordVec j Complex.I) k : ℝ) -
          Complex.I * (X (coordVec i 1) k * X (coordVec j Complex.I) k +
            X (coordVec i Complex.I) k * X (coordVec j 1) k : ℝ)) / 2 := by
        rw [coe_isometryFrame, coe_isometryFrame, div_mul_div_comm, h2]
        congr 1
        push_cast
        linear_combination (X (coordVec i Complex.I) k * X (coordVec j Complex.I) k : ℂ) *
          Complex.I_mul_I
      simp only [h]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
        ← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hp, hp, hp]
      simp [hc]
    · have h (k : Fin n) : (isometryFrame X j).1 k * conj ((isometryFrame X i).1 k) =
          ((X (coordVec i 1) k * X (coordVec j 1) k +
            X (coordVec i Complex.I) k * X (coordVec j Complex.I) k : ℝ) +
          Complex.I * (X (coordVec i Complex.I) k * X (coordVec j 1) k -
            X (coordVec i 1) k * X (coordVec j Complex.I) k : ℝ)) / 2 := by
        rw [coe_isometryFrame, coe_isometryFrame, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
          h2]
        congr 1
        simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        linear_combination -(X (coordVec i Complex.I) k * X (coordVec j Complex.I) k : ℂ) *
          Complex.I_mul_I
      rw [inner_eq_sum]
      simp only [h]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
        ← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hp, hp, hp]
      simp [hc, hij]
  · rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨X, hX⟩ := exists_isometryFrame_eq (fun j ↦ ⟨z j, mem_sphere_zero_iff_norm.2 (h₀ j)⟩) h₁
      fun i j hij ↦ by rw [← inner_eq_sum]; exact h₂ j i hij.symm
    exact ⟨X, funext fun j ↦ congrArg Subtype.val (congrFun hX j)⟩

/-- The equations of the Stiefel manifold in the product of the unit spheres of `(ℂⁿ)ˢ`:
`∑_k z_{i k}²`, and `∑_k z_{i k} z_{j k}` and `⟨z_i, z_j⟩` for `i < j`. -/
def stiefelRelation (z : Fin s → EuclideanSpace ℂ (Fin n)) :
    Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → ℂ :=
  Sum.elim (fun i ↦ ∑ k, z i k * z i k)
    (Sum.elim (fun p ↦ ∑ k, z p.1 k * z p.2.1 k) fun p ↦ ⟪z p.1, z p.2.1⟫_ℂ)

/-- The weights of the equations: `2 e_i`, and `e_i + e_j`, `e_j - e_i` for `i < j`. -/
def relationWeight (s : ℕ) : Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → Fin s → ℤ :=
  Sum.elim (fun i ↦ Pi.single i 1 + Pi.single i 1)
    (Sum.elim (fun p ↦ Pi.single p.1 1 + Pi.single p.2.1 1)
      fun p ↦ Pi.single p.2.1 1 - Pi.single p.1 1)

theorem mem_stiefelFrames_iff {z : Fin s → 𝔼 n} :
    z ∈ stiefelFrames s n ↔ z ∈ unitSpheres (Fin s) n ∧ stiefelRelation z = 0 := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨h₀, funext fun q ↦ ?_⟩
    rcases q with i | p | p
    exacts [h₁ i i, h₁ _ _, h₂ _ _ (Finset.mem_Ioi.1 p.2.2).ne]
  · rintro ⟨h₀, h⟩
    have h₂ (i j : Fin s) (h' : i < j) : ⟪z i, z j⟫_ℂ = 0 :=
      congrFun h (.inr (.inr ⟨i, j, Finset.mem_Ioi.2 h'⟩))
    refine ⟨h₀, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases lt_trichotomy i j with h' | rfl | h'
      · exact congrFun h (.inr (.inl ⟨i, j, Finset.mem_Ioi.2 h'⟩))
      · exact congrFun h (.inl i)
      · exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans
          (congrFun h (.inr (.inl ⟨j, i, Finset.mem_Ioi.2 h'⟩)))
    · rcases lt_or_gt_of_ne hij with h' | h'
      · exact h₂ i j h'
      · exact inner_eq_zero_symm.1 (h₂ j i h')

theorem stiefelRelation_smul (t : Fin s → Circle) (z : Fin s → 𝔼 n) (q) :
    stiefelRelation (t • z) q = (∏ j, (t j : ℂ) ^ relationWeight s q j) * stiefelRelation z q := by
  have ha (i i' : Fin s) : ∏ j, (t j : ℂ) ^ (Pi.single i 1 + Pi.single i' 1 : Fin s → ℤ) j =
      t i * t i' := by
    rw [← prod_zpow_single t i, ← prod_zpow_single t i', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (Circle.coe_ne_zero _) _ _
  have hb (i i' : Fin s) : ∏ j, (t j : ℂ) ^ (Pi.single i 1 - Pi.single i' 1 : Fin s → ℤ) j =
      t i * conj (t i' : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← div_eq_mul_inv]
    conv_rhs => rw [← prod_zpow_single t i, ← prod_zpow_single t i', ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ zpow_sub₀ (Circle.coe_ne_zero _) _ _
  have hz (i : Fin s) (k : Fin n) : (t • z) i k = t i * z i k := rfl
  rcases q with i | p | p <;>
    simp only [stiefelRelation, relationWeight, Sum.elim_inl, Sum.elim_inr, ha, hb, hz,
      inner_eq_sum, Finset.mul_sum, map_mul] <;>
    exact Finset.sum_congr rfl fun k _ ↦ mul_mul_mul_comm _ _ _ _

theorem isTorusEquivariant_stiefelRelation :
    IsTorusEquivariant (relationWeight s) (stiefelRelation (s := s) (n := n)) :=
  fun t z _ q ↦ stiefelRelation_smul t z q

theorem smul_mem_stiefelFrames (t : Fin s → Circle) {z : Fin s → 𝔼 n}
    (hz : z ∈ stiefelFrames s n) : t • z ∈ stiefelFrames s n := by
  rw [mem_stiefelFrames_iff] at hz ⊢
  refine ⟨fun j ↦ ?_, funext fun q ↦ ?_⟩
  · change ‖(t j : ℂ) • z j‖ = 1
    rw [norm_smul, Circle.norm_coe, one_mul, hz.1 j]
  · rw [stiefelRelation_smul, hz.2, Pi.zero_apply, mul_zero]

theorem continuous_stiefelRelation : Continuous (stiefelRelation (s := s) (n := n)) := by
  refine continuous_pi fun q ↦ ?_
  rcases q with i | p | p <;> simp only [stiefelRelation, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

theorem isClosed_stiefelFrames : IsClosed (stiefelFrames s n) := by
  have h : stiefelFrames s n = (⋂ j, {z | ‖z j‖ = 1}) ∩ {z | stiefelRelation z = 0} := by
    ext z
    rw [mem_stiefelFrames_iff]
    simp [unitSpheres]
  rw [h]
  exact (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq continuous_stiefelRelation continuous_const)

/-- The derivative of the equations. -/
theorem hasFDerivAt_stiefelRelation (z : Fin s → 𝔼 n) :
    ∃ A : (Fin s → 𝔼 n) →L[ℝ] (Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → ℂ),
      HasFDerivAt stiefelRelation A z ∧ ∀ v, A v =
        Sum.elim (fun i ↦ ∑ k, (z i k * v i k + v i k * z i k))
          (Sum.elim (fun p ↦ ∑ k, (z p.1 k * v p.2.1 k + v p.1 k * z p.2.1 k))
            fun p ↦ ⟪z p.1, v p.2.1⟫_ℂ + ⟪v p.1, z p.2.1⟫_ℂ) := by
  let π (i : Fin s) : (Fin s → 𝔼 n) →L[ℝ] 𝔼 n := .proj i
  let π' (i : Fin s) (k : Fin n) : (Fin s → 𝔼 n) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj k : (𝔼 n) →L[ℂ] ℂ).restrictScalars ℝ) ∘L π i
  have h₁ (i j : Fin s) : HasFDerivAt (𝕜 := ℝ) (fun y : Fin s → 𝔼 n ↦ ∑ k, y i k * y j k)
      (∑ k, (z i k • π' j k + z j k • π' i k)) z :=
    HasFDerivAt.fun_sum fun k _ ↦ (π' i k).hasFDerivAt.mul (π' j k).hasFDerivAt
  have h₂ (i j : Fin s) := (π i).hasFDerivAt.inner ℂ (π j).hasFDerivAt (x := z)
  let B : Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → (Fin s → 𝔼 n) →L[ℝ] ℂ :=
    Sum.elim (fun i ↦ ∑ k, (z i k • π' i k + z i k • π' i k))
      (Sum.elim (fun p ↦ ∑ k, (z p.1 k • π' p.2.1 k + z p.2.1 k • π' p.1 k))
        fun p ↦ (fderivInnerCLM ℂ (z p.1, z p.2.1)) ∘L (π p.1).prod (π p.2.1))
  refine ⟨.pi B, hasFDerivAt_pi.2 fun q ↦ ?_, fun v ↦ funext fun q ↦ ?_⟩
  · rcases q with i | p | p
    exacts [h₁ i i, h₁ _ _, h₂ _ _]
  · rcases q with i | p | p <;> simp [B, π, π', mul_comm]

/-! ### Tangent vectors -/

/-- The **tangent space of the Stiefel manifold** at `z`: the solutions `v` of the linearized
equations `∑_k (z_{i k} v_{j k} + v_{i k} z_{j k}) = 0` and `⟨z_i, v_j⟩ + ⟨v_i, z_j⟩ = 0` for all
`i, j`. For `i = j` the last equation is the derivative of `|z_i|² = 1`. -/
def stiefelTangent (z : Fin s → EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (Fin s → EuclideanSpace ℂ (Fin n)) where
  carrier := {v | (∀ i j, ∑ k, (z i k * v j k + v i k * z j k) = 0) ∧
    ∀ i j, ⟪z i, v j⟫_ℂ + ⟪v i, z j⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := congrArg₂ (· + ·) (hu.1 i j) (hv.1 i j)
      simp only [← Finset.sum_add_distrib, add_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.add_apply, PiLp.add_apply]; ring
    · have h := congrArg₂ (· + ·) (hu.2 i j) (hv.2 i j)
      simp only [add_zero] at h
      rw [← h, Pi.add_apply, Pi.add_apply, inner_add_left, inner_add_right]
      ring
  smul_mem' c v hv := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := congrArg ((c : ℂ) * ·) (hv.1 i j)
      simp only [Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
      ring
    · have h := congrArg ((c : ℂ) * ·) (hv.2 i j)
      simp only [mul_zero] at h
      rw [← h, Pi.smul_apply, Pi.smul_apply, ← Complex.coe_smul c (v j), ← Complex.coe_smul c (v i),
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      ring

/-- The **horizontal space** at `z`: the tangent vectors `v` of the Stiefel manifold with
`⟨z_j, v_j⟩ = 0` for all `j`. By `SymRestr.mem_stiefelHorizontal_iff` these are the tangent vectors
which are orthogonal to the torus orbit of `z`, so the projection to
`Fl_{n,s} = V_{2s}(ℝⁿ) / (S¹)ˢ` identifies this space with the tangent space of `Fl_{n,s}` at the
class of `z`. -/
def stiefelHorizontal (z : Fin s → EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (Fin s → EuclideanSpace ℂ (Fin n)) :=
  stiefelTangent z ⊓ LinearMap.ker ((radialMap z).restrictScalars ℝ)

theorem mem_stiefelHorizontal {z v : Fin s → 𝔼 n} :
    v ∈ stiefelHorizontal z ↔ v ∈ stiefelTangent z ∧ ∀ j, ⟪z j, v j⟫_ℂ = 0 := by
  rw [stiefelHorizontal, Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
  rfl

/-- The horizontal vectors are the tangent vectors which are orthogonal to the velocities
`(i θ_j z_j)_j` of the torus orbit, for the real inner product. -/
theorem mem_stiefelHorizontal_iff {z v : Fin s → 𝔼 n} :
    v ∈ stiefelHorizontal z ↔ v ∈ stiefelTangent z ∧
      ∀ θ : Fin s → ℝ, ∑ j, (⟪(Complex.I * θ j) • z j, v j⟫_ℂ).re = 0 := by
  rw [mem_stiefelHorizontal]
  refine and_congr_right fun hv ↦ ⟨fun h θ ↦ by simp [inner_smul_left, h], fun h j ↦ ?_⟩
  refine Complex.ext ?_ ?_
  · have h1 := congrArg Complex.re (hv.2 j j)
    rw [Complex.add_re, ← inner_conj_symm (v j), Complex.conj_re, Complex.zero_re] at h1
    simpa using (by linarith : (⟪z j, v j⟫_ℂ).re = 0)
  · have h1 := h (Pi.single j 1)
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)] at h1
    simpa [inner_smul_left] using h1

/-! ### Curves in the Stiefel manifold -/

/-- The real matrix with the columns `√2 Re z_j` and `√2 Im z_j`. -/
def frameMatrix (z : Fin s → EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin s ⊕ Fin s) ℝ :=
  .of fun k ↦ Sum.elim (fun j ↦ √2 * (z j k).re) fun j ↦ √2 * (z j k).im

theorem transpose_frameMatrix_mul (z v : Fin s → 𝔼 n) : (frameMatrix z)ᵀ * frameMatrix v =
    .fromBlocks
      (.of fun i j ↦ (∑ k, z i k * v j k).re + (⟪z i, v j⟫_ℂ).re)
      (.of fun i j ↦ (∑ k, z i k * v j k).im + (⟪z i, v j⟫_ℂ).im)
      (.of fun i j ↦ (∑ k, z i k * v j k).im - (⟪z i, v j⟫_ℂ).im)
      (.of fun i j ↦ (⟪z i, v j⟫_ℂ).re - (∑ k, z i k * v j k).re) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrix, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, inner_eq_sum, Complex.re_sum,
      Complex.im_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
  · linear_combination (z i k).re * (v j k).re * h2
  · linear_combination (z i k).re * (v j k).im * h2
  · linear_combination (z i k).im * (v j k).re * h2
  · linear_combination (z i k).im * (v j k).im * h2

theorem transpose_frameMatrix_mul_self {z : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n) :
    (frameMatrix z)ᵀ * frameMatrix z = 1 := by
  have h (i j : Fin s) : ⟪z i, z j⟫_ℂ = if i = j then 1 else 0 := by
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, hz.1 j]
      simp
    · exact hz.2.2 i j h
  rw [transpose_frameMatrix_mul, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;> simp only [Matrix.of_apply, hz.2.1 i j, h, Matrix.one_apply] <;>
    split_ifs <;> simp

theorem transpose_frameMatrix_mul_tangent {z v : Fin s → 𝔼 n} (hv : v ∈ stiefelTangent z) :
    (frameMatrix v)ᵀ * frameMatrix z = -((frameMatrix z)ᵀ * frameMatrix v) := by
  have h₁ (i j : Fin s) : ∑ k, v i k * z j k = -∑ k, z i k * v j k := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← Finset.sum_add_distrib]
    exact hv.1 i j
  have h₂ (i j : Fin s) : ⟪v i, z j⟫_ℂ = -⟪z i, v j⟫_ℂ := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hv.2 i j
  rw [transpose_frameMatrix_mul, transpose_frameMatrix_mul, Matrix.fromBlocks_neg]
  congr 1 <;> ext i j <;> simp only [Matrix.of_apply, h₁, h₂, Matrix.neg_apply, Complex.neg_re,
    Complex.neg_im] <;> ring

/-- The action of real matrices on tuples of vectors of `ℂⁿ`. -/
def matrixAct (g : Matrix (Fin n) (Fin n) ℝ) (z : Fin s → EuclideanSpace ℂ (Fin n)) (j : Fin s) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ ∑ l, (g k l : ℂ) * z j l

theorem sum_matrixAct (g : Matrix (Fin n) (Fin n) ℝ) (hg : gᵀ * g = 1) (x y : Fin n → ℂ) :
    ∑ k, (∑ l, (g k l : ℂ) * x l) * (∑ l, (g k l : ℂ) * y l) = ∑ k, x k * y k := by
  let G : Matrix (Fin n) (Fin n) ℂ := g.map (algebraMap ℝ ℂ)
  have hG : Gᵀ * G = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hg, Matrix.map_one _ (map_zero _) (map_one _)]
  change (G *ᵥ x) ⬝ᵥ (G *ᵥ y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hG,
    Matrix.one_mulVec]

/-- Orthogonal matrices preserve the Stiefel manifold. -/
theorem matrixAct_mem (g : Matrix (Fin n) (Fin n) ℝ) (hg : gᵀ * g = 1) {z : Fin s → 𝔼 n}
    (hz : z ∈ stiefelFrames s n) : matrixAct g z ∈ stiefelFrames s n := by
  have h (i j : Fin s) : ⟪matrixAct g z i, matrixAct g z j⟫_ℂ = ⟪z i, z j⟫_ℂ := by
    rw [inner_eq_sum, inner_eq_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      (sum_matrixAct g hg (z j) fun k ↦ conj (z i k))
    simp [matrixAct]
  refine ⟨fun j ↦ ?_, fun i j ↦ (sum_matrixAct g hg _ _).trans (hz.2.1 i j), fun i j hij ↦
    (h i j).trans (hz.2.2 i j hij)⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hz.1 j]
  have h1 := h j j
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

/-- A tangent vector of the Stiefel manifold is given by a skew-symmetric matrix. -/
theorem exists_skew_matrixAct {z v : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n)
    (hv : v ∈ stiefelTangent z) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = -A ∧ matrixAct A z = v := by
  let X := frameMatrix z
  let Y := frameMatrix v
  have hX : Xᵀ * X = 1 := transpose_frameMatrix_mul_self hz
  have hY : Yᵀ * X = -(Xᵀ * Y) := transpose_frameMatrix_mul_tangent hv
  have hA : (Y * Xᵀ - X * Yᵀ + X * (Yᵀ * X) * Xᵀ) * X = Y := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc Y, Matrix.mul_assoc (X * (Yᵀ * X)), hX,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc X, sub_add_cancel]
  refine ⟨Y * Xᵀ - X * Yᵀ + X * (Yᵀ * X) * Xᵀ, ?_, funext fun j ↦ PiLp.ext fun k ↦ ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose]
    rw [hY]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · have h2 : √2 ≠ 0 := by positivity
    have h1 (c) := congrFun (congrFun hA k) c
    simp only [Matrix.mul_apply (N := X)] at h1
    refine Complex.ext (mul_left_cancel₀ h2 ?_) (mul_left_cancel₀ h2 ?_)
    · refine Eq.trans ?_ (h1 (.inl j))
      simp [matrixAct, X, frameMatrix, Finset.mul_sum, mul_left_comm]
    · refine Eq.trans ?_ (h1 (.inr j))
      simp [matrixAct, X, frameMatrix, Finset.mul_sum, mul_left_comm]

open scoped Matrix.Norms.Operator in
/-- Every tangent vector is the velocity of a curve in the Stiefel manifold. -/
theorem exists_curve_of_mem_stiefelTangent {z v : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n)
    (hv : v ∈ stiefelTangent z) : ∃ γ : ℝ → Fin s → 𝔼 n,
      γ 0 = z ∧ HasDerivAt γ v 0 ∧ ∀ t, γ t ∈ stiefelFrames s n := by
  obtain ⟨A, hA, rfl⟩ := exists_skew_matrixAct hz hv
  refine ⟨fun t ↦ matrixAct (NormedSpace.exp (t • A)) z, ?_, ?_, fun t ↦ matrixAct_mem _ ?_ hz⟩
  · refine funext fun j ↦ PiLp.ext fun k ↦ ?_
    simp only [matrixAct, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
    simp
  · have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    refine hasDerivAt_pi.2 fun j ↦ ?_
    have h1 (k l : Fin n) :
        HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) k l) (A k l) 0 :=
      ((Matrix.entryLinearMap ℝ ℝ k l).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h)
    have h2 : HasDerivAt (fun t : ℝ ↦ fun k ↦ ∑ l, ((NormedSpace.exp (t • A) k l : ℝ) : ℂ) * z j l)
        (fun k ↦ ∑ l, (A k l : ℂ) * z j l) 0 :=
      hasDerivAt_pi.2 fun k ↦ HasDerivAt.fun_sum fun l _ ↦ (h1 k l).ofReal_comp.mul_const _
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).symm.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h2)
  · rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

/-- **Tangent vectors as velocities.** The tangent space of the Stiefel manifold at `z` consists of
the velocities of the curves in the Stiefel manifold through `z`. -/
theorem mem_stiefelTangent_iff_exists_curve {z v : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n) :
    v ∈ stiefelTangent z ↔ ∃ γ : ℝ → Fin s → 𝔼 n,
      γ 0 = z ∧ HasDerivAt γ v 0 ∧ ∀ t, γ t ∈ stiefelFrames s n := by
  refine ⟨exists_curve_of_mem_stiefelTangent hz, ?_⟩
  rintro ⟨γ, rfl, hγ, hV⟩
  have h₁ (i : Fin s) : HasDerivAt (fun t ↦ γ t i) (v i) 0 := hasDerivAt_pi.1 hγ i
  have h₂ (i : Fin s) (k : Fin n) : HasDerivAt (fun t ↦ γ t i k) (v i k) 0 :=
    ((EuclideanSpace.proj k : (𝔼 n) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (h₁ i)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (h₂ i k).mul (h₂ j k)
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ add_comm _ _) (h3.unique ?_)
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (hV t).2.1 i j
  · refine ((h₁ i).inner ℂ (h₁ j)).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (if i = j then 1 else 0 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ ?_)
    dsimp only
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, (hV t).1 j]
      simp
    · exact (hV t).2.2 i j h

/-- Two maps which agree on the Stiefel manifold and are differentiable at `z` have the same
derivative on the tangent space. -/
theorem fderiv_eq_of_eqOn_stiefelFrames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : (Fin s → 𝔼 n) → E} (h : ∀ z ∈ stiefelFrames s n, F z = G z) {z v : Fin s → 𝔼 n}
    (hz : z ∈ stiefelFrames s n) (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (hv : v ∈ stiefelTangent z) : fderiv ℝ F z v = fderiv ℝ G z v := by
  obtain ⟨γ, rfl, hγ, hV⟩ := exists_curve_of_mem_stiefelTangent hz hv
  exact (hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_of_eventuallyEq
      (.of_forall fun t ↦ h _ (hV t)))

end SymRestr
