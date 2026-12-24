module

public import TopComb.TransformationGroups.HalfTurnInterval

/-!
# Rotations in the plane of `e₀, e₁` and the powers `φ^k` on the cross section

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 264–265). Let `n ≥ 2` and let `H = O(n - 2)` act on the last `n - 2` coordinates
(`TopComb.orthogonalStabilizer n 2`). The rotation by the angle `α` in the plane of the first two
coordinates (`TopComb.planeRotation hn α`) commutes with `H`, so it lies in `N(H)`; these
rotations form the circle `SO(2) ⊆ O(2) ≈ N(H)/H` of the book.

For `y = cos α e₀ + sin α e₁ ∈ C₊` the rotation `f(y) = R(-α)` takes `y` to `x₀ = e₀`, and

  `φ(x₀, y) = (f(y)(x₀), f(y)(y)) = f(y)(x₀, y)`

(`TopComb.sigmaPhi_torusSection`). By equivariance,
`φ^k(x₀, y) = f(y)^k (x₀, y) = R(-kα)(x₀, y)` for every `k ∈ ℤ`
(`TopComb.sigmaPhi_zpow_torusSection`): along `C₊`, parametrized by `α = πt`, `t ∈ I`, the
self-equivalence `φ^k` of `S^{n-1} × S^{n-1}` over `I` corresponds to the path
`t ↦ R(-kπt)`, which goes `k/2` times around `SO(2)` starting at `e`; for `k = 1` it ends at the
nontrivial element `R(-π)` of `ℤ₂ ⊆ SO(2)` (`TopComb.planeRotation_pi_smul_sigmaE0`).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### The rotation `R(α)` -/

/-- The rotation by `α` in the plane of `e₀, e₁`:
`v ↦ v + ((cos α - 1) a - sin α b) e₀ + (sin α a + (cos α - 1) b) e₁` with `a = e₀ · v` and
`b = e₁ · v`. -/
def planeRotFun (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v + ((Real.cos α - 1) * ⟪sigmaE0 hn, v⟫ - Real.sin α * ⟪sigmaE1 hn, v⟫) • sigmaE0 hn +
    (Real.sin α * ⟪sigmaE0 hn, v⟫ + (Real.cos α - 1) * ⟪sigmaE1 hn, v⟫) • sigmaE1 hn

theorem inner_sigmaE0_self : ⟪sigmaE0 hn, sigmaE0 hn⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sigmaE0, one_pow]

theorem inner_sigmaE1_self : ⟪sigmaE1 hn, sigmaE1 hn⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sigmaE1, one_pow]

theorem inner_sigmaE1_sigmaE0 : ⟪sigmaE1 hn, sigmaE0 hn⟫ = 0 := by
  rw [real_inner_comm, inner_sigmaE0_sigmaE1]

theorem inner_sigmaE0_planeRotFun (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪sigmaE0 hn, planeRotFun hn α v⟫ =
      Real.cos α * ⟪sigmaE0 hn, v⟫ - Real.sin α * ⟪sigmaE1 hn, v⟫ := by
  simp only [planeRotFun, inner_add_right, real_inner_smul_right, inner_sigmaE0_self,
    inner_sigmaE0_sigmaE1]
  ring

theorem inner_sigmaE1_planeRotFun (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪sigmaE1 hn, planeRotFun hn α v⟫ =
      Real.sin α * ⟪sigmaE0 hn, v⟫ + Real.cos α * ⟪sigmaE1 hn, v⟫ := by
  simp only [planeRotFun, inner_add_right, real_inner_smul_right, inner_sigmaE1_self,
    inner_sigmaE1_sigmaE0]
  ring

theorem planeRotFun_planeRotFun (α β : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    planeRotFun hn α (planeRotFun hn β v) = planeRotFun hn (α + β) v := by
  rw [planeRotFun, inner_sigmaE0_planeRotFun, inner_sigmaE1_planeRotFun]
  simp only [planeRotFun, Real.cos_add, Real.sin_add]
  module

theorem planeRotFun_zero (v : EuclideanSpace ℝ (Fin n)) : planeRotFun hn 0 v = v := by
  simp [planeRotFun]

theorem planeRotFun_add (α : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    planeRotFun hn α (v + w) = planeRotFun hn α v + planeRotFun hn α w := by
  simp only [planeRotFun, inner_add_right]
  module

theorem planeRotFun_smul (α c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    planeRotFun hn α (c • v) = c • planeRotFun hn α v := by
  simp only [planeRotFun, real_inner_smul_right]
  module

/-- Pythagoras for a vector orthogonal to `e₀` and `e₁`. -/
theorem norm_sq_add_sigmaE {w : EuclideanSpace ℝ (Fin n)} (h0 : ⟪sigmaE0 hn, w⟫ = 0)
    (h1 : ⟪sigmaE1 hn, w⟫ = 0) (x y : ℝ) :
    ‖w + x • sigmaE0 hn + y • sigmaE1 hn‖ ^ 2 = ‖w‖ ^ 2 + x ^ 2 + y ^ 2 := by
  have h0' : ⟪w, sigmaE0 hn⟫ = 0 := by rw [real_inner_comm, h0]
  have h1' : ⟪w, sigmaE1 hn⟫ = 0 := by rw [real_inner_comm, h1]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h0,
    h1, h0', h1', inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1,
    inner_sigmaE1_sigmaE0]
  ring

theorem norm_planeRotFun (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖planeRotFun hn α v‖ = ‖v‖ := by
  set a := ⟪sigmaE0 hn, v⟫
  set b := ⟪sigmaE1 hn, v⟫
  set w := v - a • sigmaE0 hn - b • sigmaE1 hn with hw
  have h0 : ⟪sigmaE0 hn, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, inner_sigmaE0_self,
      inner_sigmaE0_sigmaE1, a]
    ring
  have h1 : ⟪sigmaE1 hn, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, inner_sigmaE1_self,
      inner_sigmaE1_sigmaE0, b]
    ring
  have hv : v = w + a • sigmaE0 hn + b • sigmaE1 hn := by
    rw [hw]
    module
  have hR : planeRotFun hn α v = w + (Real.cos α * a - Real.sin α * b) • sigmaE0 hn +
      (Real.sin α * a + Real.cos α * b) • sigmaE1 hn := by
    rw [planeRotFun, hw]
    module
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hR, norm_sq_add_sigmaE hn h0 h1]
  conv_rhs => rw [hv, norm_sq_add_sigmaE hn h0 h1]
  linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq α

/-- The rotation `R(α)` as a linear isometry. -/
def planeRotIsometry (α : ℝ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := planeRotFun hn α
  map_add' := planeRotFun_add hn α
  map_smul' := planeRotFun_smul hn α
  norm_map' := norm_planeRotFun hn α

theorem exists_planeRotation (α : ℝ) :
    ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v, A • v = planeRotFun hn α v := by
  obtain ⟨A, hA⟩ :=
    exists_orthogonalGroup_smul_eq ((planeRotIsometry hn α).toLinearIsometryEquiv rfl)
  exact ⟨A, fun v => hA v⟩

/-- **The rotation `R(α) ∈ O(n)`** by the angle `α` in the plane of the first two coordinates. -/
def planeRotation (α : ℝ) : orthogonalGroup (Fin n) ℝ :=
  (exists_planeRotation hn α).choose

theorem planeRotation_smul (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    planeRotation hn α • v = planeRotFun hn α v :=
  (exists_planeRotation hn α).choose_spec v

omit hn in
/-- Elements of `O(n)` with the same action are equal. -/
theorem orthogonalGroup_ext {A B : orthogonalGroup (Fin n) ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin n), A • v = B • v) : A = B := by
  have h1 : A⁻¹ * B = 1 := orthogonalGroup_eq_one_of_smul fun v => by
    rw [mul_smul, ← h, inv_smul_smul]
  exact (inv_mul_eq_one.1 h1)

theorem planeRotation_add (α β : ℝ) :
    planeRotation hn (α + β) = planeRotation hn α * planeRotation hn β :=
  orthogonalGroup_ext fun v => by
    rw [mul_smul, planeRotation_smul, planeRotation_smul, planeRotation_smul,
      planeRotFun_planeRotFun]

theorem planeRotation_zero : planeRotation hn 0 = 1 :=
  orthogonalGroup_ext fun v => by rw [planeRotation_smul, planeRotFun_zero, one_smul]

theorem planeRotation_neg (α : ℝ) : planeRotation hn (-α) = (planeRotation hn α)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← planeRotation_add, neg_add_cancel, planeRotation_zero]

theorem planeRotation_smul_sigmaE0 (α : ℝ) :
    planeRotation hn α • sigmaE0 hn = Real.cos α • sigmaE0 hn + Real.sin α • sigmaE1 hn := by
  rw [planeRotation_smul, planeRotFun, inner_sigmaE0_self, inner_sigmaE1_sigmaE0]
  module

theorem planeRotation_smul_sigmaE1 (α : ℝ) :
    planeRotation hn α • sigmaE1 hn = -Real.sin α • sigmaE0 hn + Real.cos α • sigmaE1 hn := by
  rw [planeRotation_smul, planeRotFun, inner_sigmaE1_self, inner_sigmaE0_sigmaE1]
  module

/-- `R(π)` is `-1` on the plane of `e₀, e₁`: the nontrivial element of `ℤ₂ ⊆ SO(2)`. -/
theorem planeRotation_pi_smul_sigmaE0 : planeRotation hn Real.pi • sigmaE0 hn = -sigmaE0 hn := by
  rw [planeRotation_smul_sigmaE0, Real.cos_pi, Real.sin_pi]
  module

theorem planeRotation_pi_smul_sigmaE1 : planeRotation hn Real.pi • sigmaE1 hn = -sigmaE1 hn := by
  rw [planeRotation_smul_sigmaE1, Real.cos_pi, Real.sin_pi]
  module

/-- **`R(α)` commutes with `H = O(n - 2)`**, so it lies in the normalizer `N(H)`. -/
theorem planeRotation_commute {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ orthogonalStabilizer n 2)
    (α : ℝ) : A * planeRotation hn α = planeRotation hn α * A := by
  obtain ⟨h0, h1⟩ := (mem_orthogonalStabilizer_two_iff hn).1 hA
  have hi0 : ∀ v, ⟪sigmaE0 hn, A • v⟫ = ⟪sigmaE0 hn, v⟫ := fun v => by
    conv_lhs => rw [← h0]
    exact inner_orthogonalGroup_smul A _ _
  have hi1 : ∀ v, ⟪sigmaE1 hn, A • v⟫ = ⟪sigmaE1 hn, v⟫ := fun v => by
    conv_lhs => rw [← h1]
    exact inner_orthogonalGroup_smul A _ _
  refine orthogonalGroup_ext fun v => ?_
  rw [mul_smul, mul_smul, planeRotation_smul, planeRotation_smul, planeRotFun, planeRotFun, hi0,
    hi1, smul_add, smul_add, smul_comm A _ (sigmaE0 hn), smul_comm A _ (sigmaE1 hn), h0, h1]

theorem planeRotation_mem_normalizer (α : ℝ) :
    planeRotation hn α ∈
      Subgroup.normalizer (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro A
  constructor
  · intro hA
    rw [← planeRotation_commute hn hA α, mul_inv_cancel_right]
    exact hA
  · intro hA
    set g := planeRotation hn α
    have hc := planeRotation_commute hn hA (-α)
    rw [planeRotation_neg] at hc
    have hA' : A = g * A * g⁻¹ := by
      calc A = g⁻¹ * (g * A * g⁻¹) * g := by group
        _ = (g * A * g⁻¹) * g⁻¹ * g := by rw [hc]
        _ = g * A * g⁻¹ := by group
    rw [hA']
    exact hA

/-! ### `φ^k` on the cross section -/

theorem torusSection_snd_eq (α : ℝ) :
    (torusSection hn α).snd = planeRotation hn α • sigmaE0 hn := by
  rw [torusSection_snd, planeRotation_smul_sigmaE0]

/-- **`φ` on the cross section** (Bredon, p. 264): for `y = cos α e₀ + sin α e₁`, the rotation
`f(y) = R(-α)` takes `y` to `x₀ = e₀`, and `φ(x₀, y) = f(y)(x₀, y)`. -/
theorem sigmaPhi_torusSection (α : ℝ) :
    sigmaPhi n (torusSection hn α) = planeRotation hn (-α) • torusSection hn α := by
  refine SigmaTorus.ext ?_ ?_
  · rw [sigmaPhi_fst, SigmaTorus.smul_fst, torusSection_fst, torusSection_snd,
      planeRotation_smul_sigmaE0, sigmaTheta, inner_sigmaE, Real.cos_neg, Real.sin_neg]
    module
  · rw [sigmaPhi_snd, SigmaTorus.smul_snd, torusSection_fst, torusSection_snd_eq, ← mul_smul,
      ← planeRotation_add, neg_add_cancel, planeRotation_zero, one_smul]

theorem sigmaPhi_symm_torusSection (α : ℝ) :
    (sigmaPhi n).symm (torusSection hn α) = planeRotation hn α • torusSection hn α := by
  rw [Homeomorph.symm_apply_eq, sigmaPhi_mem_equivariant, sigmaPhi_torusSection, ← mul_smul,
    ← planeRotation_add, add_neg_cancel, planeRotation_zero, one_smul]

/-- **`φ^k` corresponds to `f^k`** (Bredon, p. 265): on the cross section,
`φ^k(x₀, y) = f(y)^k (x₀, y) = R(-kα)(x₀, y)` for `y = cos α e₀ + sin α e₁` and every `k ∈ ℤ`. -/
theorem sigmaPhi_zpow_torusSection (k : ℤ) (α : ℝ) :
    (sigmaPhi n ^ k) (torusSection hn α) = planeRotation hn (-(k * α)) • torusSection hn α := by
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero, Int.cast_zero, zero_mul, neg_zero, planeRotation_zero, one_smul]
    rfl
  | succ i ih =>
    rw [_root_.zpow_add_one, Homeomorph.mul_apply, sigmaPhi_torusSection, sigmaPhi_zpow_smul, ih,
      ← mul_smul, ← planeRotation_add]
    congr 2
    push_cast
    ring
  | pred i ih =>
    rw [_root_.zpow_sub_one, Homeomorph.mul_apply, Homeomorph.inv_apply, sigmaPhi_symm_torusSection,
      sigmaPhi_zpow_smul, ih, ← mul_smul, ← planeRotation_add]
    congr 2
    push_cast
    ring

/-- **`φ^k` on the orbit of the cross section**: `φ^k(A (x₀, y)) = A R(-kα)(x₀, y)`. -/
theorem sigmaPhi_zpow_smul_torusSection (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (α : ℝ) :
    (sigmaPhi n ^ k) (A • torusSection hn α) =
      (A * planeRotation hn (-(k * α))) • torusSection hn α := by
  rw [sigmaPhi_zpow_smul, sigmaPhi_zpow_torusSection, mul_smul]

end TopComb
