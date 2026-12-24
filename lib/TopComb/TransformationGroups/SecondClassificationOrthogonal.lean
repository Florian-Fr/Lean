module

public import TopComb.TransformationGroups.SecondClassificationTheoremCircle
public import TopComb.TransformationGroups.HalfTurnExhaust

/-!
# Example V.6.3 for `O(n)`, `O(n - 1)`, `O(n - 2)` over `D²`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.6.3
(pp. 257–258), with `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`, `n ≥ 2`, and `X = D²`. An element
`A ∈ N(H)` carries the plane of `e₀, e₁` to itself; let `a(A) = e₀ · A e₀ + i e₁ · A e₀ ∈ S¹`.

* `TopComb.exists_planeCoord_mul`: `A` acts on this plane by a rotation `z ↦ a(A) z` or a
  reflection `z ↦ a(A) z̄`.
* `TopComb.mem_normalizer_orthogonalStabilizer_one_iff`: `A ∈ N(K)` exactly when `a(A)² = 1`.
* `TopComb.orthogonalCircle`: `N ⧸ S ≅ S¹`, `N = N(H)/H`, `S = (N(H) ∩ N(K))/H`, by
  `A ↦ a(A)²`; on this circle `N` acts by rotations and reflections
  (`TopComb.orthogonalCircle_smul`), and `diag(1, -1)` by `z ↦ z⁻¹`
  (`TopComb.exists_orthogonalCircle_smul_inv`).
* `TopComb.diskCollar`: the collar `(z, t) ↦ (1 - t/4) z` of the boundary circle of `D²`.
* `TopComb.secondClassification_orthogonal`: the proper `O(n)`-spaces over `D²` correspond to `ℕ`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval TauCeti

open scoped RealInnerProductSpace TopComb.SecondClassification ComplexConjugate

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The action of `N(O(n - 2))` on the plane of `e₀, e₁` -/

/-- The normalizer of `O(n - 2)` in `O(n)`. -/
local notation "NH" =>
  Subgroup.normalizer (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))

/-- The coordinate `e₀ · v + i e₁ · v` of a vector `v` in the plane of `e₀, e₁`. -/
def planeVecCoord (v : EuclideanSpace ℝ (Fin n)) : ℂ := ⟨⟪sigmaE0 hn, v⟫, ⟪sigmaE1 hn, v⟫⟩

/-- The coordinate `a(A) = e₀ · A e₀ + i e₁ · A e₀` of `A e₀`, `A ∈ O(n)`. -/
def planeCoord (A : orthogonalGroup (Fin n) ℝ) : ℂ := planeVecCoord hn (A • sigmaE0 hn)

theorem continuous_planeCoord : Continuous (planeCoord hn) := by
  have h : ∀ v : EuclideanSpace ℝ (Fin n),
      Continuous fun A : orthogonalGroup (Fin n) ℝ => ⟪v, A • sigmaE0 hn⟫ :=
    fun v => continuous_const.inner (continuous_id.smul continuous_const)
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h (sigmaE0 hn)).prodMk (h (sigmaE1 hn)))

/-- An element of `N(O(n - 2))` maps a vector fixed by `O(n - 2)` to such a vector. -/
theorem smul_eq_of_mem_normalizer {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ C ∈ orthogonalStabilizer n 2, C • v = v) :
    A • v = (planeVecCoord hn (A • v)).re • sigmaE0 hn +
      (planeVecCoord hn (A • v)).im • sigmaE1 hn :=
  eq_of_forall_orthogonalStabilizer_two hn fun C hC => by
    have h := hv _ ((Subgroup.mem_normalizer_iff''.1 hA C).1 hC)
    rw [mul_smul, mul_smul] at h
    simpa only [smul_inv_smul] using congrArg (A • ·) h

theorem smul_sigmaE0_of_mem_normalizer {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    A • sigmaE0 hn = (planeCoord hn A).re • sigmaE0 hn + (planeCoord hn A).im • sigmaE1 hn :=
  smul_eq_of_mem_normalizer hn hA fun _ hC => ((mem_orthogonalStabilizer_two_iff hn).1 hC).1

/-- `|a(A)|² = 1` for `A ∈ N(O(n - 2))`. -/
theorem planeCoord_sq_add_sq {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    (planeCoord hn A).re ^ 2 + (planeCoord hn A).im ^ 2 = 1 := by
  have h := inner_orthogonalGroup_smul A (sigmaE0 hn) (sigmaE0 hn)
  rw [inner_sigmaE0_self, smul_sigmaE0_of_mem_normalizer hn hA] at h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] at h
  linear_combination h

theorem norm_planeCoord {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    ‖planeCoord hn A‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, planeCoord_sq_add_sq hn hA, Real.sqrt_one]

/-- `A e₁ = ±(-b e₀ + a e₁)` for `A ∈ N(O(n - 2))` with `A e₀ = a e₀ + b e₁`. -/
theorem exists_smul_sigmaE1_of_mem_normalizer {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ A • sigmaE1 hn =
      (-(ε * (planeCoord hn A).im)) • sigmaE0 hn + (ε * (planeCoord hn A).re) • sigmaE1 hn := by
  have h1 := smul_eq_of_mem_normalizer hn hA (v := sigmaE1 hn)
    fun _ hC => ((mem_orthogonalStabilizer_two_iff hn).1 hC).2
  have h0 := smul_sigmaE0_of_mem_normalizer hn hA
  have hab := planeCoord_sq_add_sq hn hA
  set a := (planeCoord hn A).re
  set b := (planeCoord hn A).im
  set x := (planeVecCoord hn (A • sigmaE1 hn)).re
  set y := (planeVecCoord hn (A • sigmaE1 hn)).im
  have h01 := inner_orthogonalGroup_smul A (sigmaE0 hn) (sigmaE1 hn)
  have h11 := inner_orthogonalGroup_smul A (sigmaE1 hn) (sigmaE1 hn)
  rw [h0, h1] at h01
  rw [h1] at h11
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] at h01 h11
  have ho : a * x + b * y = 0 := by linear_combination h01
  have hu : x ^ 2 + y ^ 2 = 1 := by linear_combination h11
  refine ⟨a * y - b * x, mul_self_eq_one_iff.1 ?_, ?_⟩
  · linear_combination (x ^ 2 + y ^ 2) * hab + hu - (a * x + b * y) * ho
  · rw [h1]
    congr 2
    · linear_combination (-x) * hab + a * ho
    · linear_combination (-y) * hab + b * ho

/-- **`N(O(n - 2))` acts on the plane of `e₀, e₁` by rotations and reflections**: for `A`, either
`a(A B) = a(A) a(B)` for all `B ∈ N(O(n - 2))`, or `a(A B)` is `a(A)` times the conjugate of
`a(B)` for all `B`. -/
theorem exists_planeCoord_mul {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    (∀ B ∈ NH, planeCoord hn (A * B) = planeCoord hn A * planeCoord hn B) ∨
      ∀ B ∈ NH, planeCoord hn (A * B) = planeCoord hn A * conj (planeCoord hn B) := by
  have key : ∀ ε : ℝ, A • sigmaE1 hn = (-(ε * (planeCoord hn A).im)) • sigmaE0 hn +
      (ε * (planeCoord hn A).re) • sigmaE1 hn → ∀ B ∈ NH, planeCoord hn (A * B) =
        planeCoord hn A * ⟨(planeCoord hn B).re, ε * (planeCoord hn B).im⟩ := by
    intro ε hε B hB
    have h : (A * B) • sigmaE0 hn = (planeCoord hn B).re • (A • sigmaE0 hn) +
        (planeCoord hn B).im • (A • sigmaE1 hn) := by
      rw [mul_smul]
      conv_lhs => rw [smul_sigmaE0_of_mem_normalizer hn hB]
      rw [smul_add, smul_comm A, smul_comm A]
    have h' : planeCoord hn (A * B) = planeVecCoord hn ((A * B) • sigmaE0 hn) := rfl
    rw [h', h, hε]
    conv_lhs => rw [smul_sigmaE0_of_mem_normalizer hn hA]
    apply Complex.ext
    · simp only [planeVecCoord, inner_add_right, real_inner_smul_right, inner_sigmaE0_self,
        inner_sigmaE0_sigmaE1, Complex.mul_re]
      ring
    · simp only [planeVecCoord, inner_add_right, real_inner_smul_right, inner_sigmaE1_self,
        inner_sigmaE1_sigmaE0, Complex.mul_im]
      ring
  obtain ⟨ε, rfl | rfl, hε⟩ := exists_smul_sigmaE1_of_mem_normalizer hn hA
  · refine Or.inl fun B hB => (key 1 hε B hB).trans (congrArg _ (Complex.ext rfl (one_mul _)))
  · refine Or.inr fun B hB => (key (-1) hε B hB).trans (congrArg _ (Complex.ext rfl ?_))
    simp

/-- **`N(O(n - 2)) ∩ N(O(n - 1))` is where `a(A) = ±1`.** -/
theorem mem_normalizer_orthogonalStabilizer_one_iff {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ NH) :
    A ∈ Subgroup.normalizer (orthogonalStabilizer n 1 : Set (orthogonalGroup (Fin n) ℝ)) ↔
      planeCoord hn A ^ 2 = 1 := by
  have h0 := smul_sigmaE0_of_mem_normalizer hn hA
  constructor
  · intro hK
    have hfix := eq_of_forall_orthogonalStabilizer_one hn (v := A • sigmaE0 hn) fun C hC => by
      have h := (mem_orthogonalStabilizer_one_iff hn).1
        ((Subgroup.mem_normalizer_iff''.1 hK C).1 hC)
      rw [mul_smul, mul_smul] at h
      simpa only [smul_inv_smul] using congrArg (A • ·) h
    have him : (planeCoord hn A).im = 0 := by
      change ⟪sigmaE1 hn, A • sigmaE0 hn⟫ = 0
      rw [hfix, real_inner_smul_right, inner_sigmaE1_sigmaE0, mul_zero]
    have hre := planeCoord_sq_add_sq hn hA
    rw [him] at hre
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, him, Complex.one_re]
      linear_combination hre
    · simp only [pow_two, Complex.mul_im, him, Complex.one_im]
      ring
  · intro h
    have hs : A • sigmaE0 hn = sigmaE0 hn ∨ A • sigmaE0 hn = -sigmaE0 hn := by
      rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h) with h | h
      · left
        rw [h0, h]
        simp
      · right
        rw [h0, h]
        simp
    rw [Subgroup.mem_normalizer_iff'']
    intro C
    rw [mem_orthogonalStabilizer_one_iff hn, mem_orthogonalStabilizer_one_iff hn, mul_smul,
      mul_smul, inv_smul_eq_iff]
    rcases hs with hs | hs <;> rw [hs]
    rw [smul_neg, neg_inj]

/-! ### The circle `N ⧸ S` -/

/-- The point `a(A)² ∈ S¹` of `A ∈ N(O(n - 2))`. -/
def normalizerCirclePoint (A : NH) : Circle :=
  ⟨planeCoord hn A, mem_sphere_zero_iff_norm.2 (norm_planeCoord hn A.2)⟩ ^ 2

theorem coe_normalizerCirclePoint (A : NH) :
    (normalizerCirclePoint hn A : ℂ) = planeCoord hn A ^ 2 :=
  rfl

theorem continuous_normalizerCirclePoint : Continuous (normalizerCirclePoint hn) :=
  (((continuous_planeCoord hn).comp continuous_subtype_val).subtype_mk _).pow 2

theorem exists_normalizerCirclePoint_mul (A : NH) :
    (∀ B, normalizerCirclePoint hn (A * B) =
        normalizerCirclePoint hn A * normalizerCirclePoint hn B) ∨
      ∀ B, normalizerCirclePoint hn (A * B) =
        normalizerCirclePoint hn A * (normalizerCirclePoint hn B)⁻¹ := by
  refine (exists_planeCoord_mul hn A.2).imp (fun h B => ?_) fun h B => ?_
  · apply Circle.ext
    rw [Circle.coe_mul, coe_normalizerCirclePoint, coe_normalizerCirclePoint,
      coe_normalizerCirclePoint, Subgroup.coe_mul, h B B.2, mul_pow]
  · apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, coe_normalizerCirclePoint,
      coe_normalizerCirclePoint, coe_normalizerCirclePoint, Subgroup.coe_mul, h B B.2, mul_pow,
      map_pow]

/-- `a(A)² = a(B)²` exactly when `A⁻¹ B ∈ N(O(n - 1))`. -/
theorem normalizerCirclePoint_eq_iff (A B : NH) :
    normalizerCirclePoint hn A = normalizerCirclePoint hn B ↔ ((A⁻¹ * B : NH) :
      orthogonalGroup (Fin n) ℝ) ∈
        Subgroup.normalizer (orthogonalStabilizer n 1 : Set (orthogonalGroup (Fin n) ℝ)) := by
  rw [mem_normalizer_orthogonalStabilizer_one_iff hn (A⁻¹ * B).2, ← coe_normalizerCirclePoint,
    ← Circle.coe_one, Circle.coe_inj]
  have h := exists_normalizerCirclePoint_mul hn A
  have hB : A * (A⁻¹ * B) = B := mul_inv_cancel_left A B
  constructor
  · intro hAB
    rcases h with h | h
    · have := h (A⁻¹ * B)
      rw [hB, ← hAB] at this
      exact (mul_eq_left.1 this.symm)
    · have := h (A⁻¹ * B)
      rw [hB, ← hAB] at this
      exact inv_eq_one.1 (mul_eq_left.1 this.symm)
  · intro h1
    rcases h with h | h
    · rw [← hB, h, h1, mul_one]
    · rw [← hB, h, h1, inv_one, mul_one]

/-- The quotient `N ⧸ S` of Example V.6.3, `N = N(H)/H`, `S = (N(H) ∩ N(K))/H` for `H = O(n - 2)`,
`K = O(n - 1)`. -/
abbrev OrthogonalNormalizerCosets : Type :=
  NormalizerQuotient (orthogonalStabilizer n 2) ⧸
    normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)

/-- The map `N ⧸ S → S¹`, `A ↦ a(A)²`. -/
def orthogonalCircleFun : OrthogonalNormalizerCosets hn → Circle :=
  Quotient.lift (Quotient.lift (normalizerCirclePoint hn) fun A B h =>
      (normalizerCirclePoint_eq_iff hn A B).2 (Subgroup.le_normalizer
        (orthogonalStabilizer_two_le_one hn (Subgroup.mem_subgroupOf.1
          (QuotientGroup.leftRel_apply.1 h))))) fun x y h => by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective y
    exact (normalizerCirclePoint_eq_iff hn A B).2 (by
      have h' := QuotientGroup.leftRel_apply.1 h
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, mem_normalizerInfQuotient] at h'
      obtain ⟨C, hC, hCAB⟩ := h'
      have h1 := orthogonalStabilizer_two_le_one hn (Subgroup.mem_subgroupOf.1
        (QuotientGroup.eq.1 hCAB))
      have h2 := Subgroup.mul_mem _ hC (Subgroup.le_normalizer h1)
      rwa [← Subgroup.coe_mul, mul_inv_cancel_left] at h2)

theorem orthogonalCircleFun_mk (A : NH) :
    orthogonalCircleFun hn ((A : NormalizerQuotient (orthogonalStabilizer n 2)) :
      OrthogonalNormalizerCosets hn) = normalizerCirclePoint hn A :=
  rfl

theorem continuous_orthogonalCircleFun : Continuous (orthogonalCircleFun hn) :=
  ((continuous_normalizerCirclePoint hn).quotient_lift _).quotient_lift _

theorem planeCoord_planeRotation (α : ℝ) : planeCoord hn (planeRotation hn α) =
    ⟨Real.cos α, Real.sin α⟩ := by
  rw [planeCoord, planeRotation_smul_sigmaE0]
  apply Complex.ext <;>
    simp only [planeVecCoord, inner_add_right, real_inner_smul_right, inner_sigmaE0_self,
      inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] <;> ring

theorem bijective_orthogonalCircleFun : Function.Bijective (orthogonalCircleFun hn) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.eq.2 ?_
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, mem_normalizerInfQuotient]
    exact ⟨_, (normalizerCirclePoint_eq_iff hn A B).1 h, rfl⟩
  · refine ⟨(((⟨planeRotation hn (Complex.arg z / 2), planeRotation_mem_normalizer hn _⟩ : NH) :
      NormalizerQuotient (orthogonalStabilizer n 2)) : OrthogonalNormalizerCosets hn), ?_⟩
    rw [orthogonalCircleFun_mk]
    apply Circle.ext
    rw [coe_normalizerCirclePoint, planeCoord_planeRotation]
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    have h2 : (⟨Real.cos (Complex.arg z / 2), Real.sin (Complex.arg z / 2)⟩ : ℂ) =
        Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
      · rw [Complex.exp_ofReal_mul_I_im]
    rw [h2, ← Complex.exp_nat_mul]
    conv_rhs => rw [← h]
    congr 1
    push_cast
    ring

/-- **`N ⧸ S ≅ S¹`** for `(G, K, H) = (O(n), O(n - 1), O(n - 2))`, `n ≥ 2` (Bredon, *Introduction
to Compact Transformation Groups*, Example V.6.3 (pp. 257–258)): the coset of `A ∈ N(H)` with
`A e₀ = a e₀ + b e₁` goes to `(a + ib)²`. -/
def orthogonalCircle : OrthogonalNormalizerCosets hn ≃ₜ Circle :=
  have : CompactSpace NH := isCompact_iff_compactSpace.1
    (Subgroup.isClosed_normalizer (isClosed_orthogonalStabilizer_two hn)).isCompact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_orthogonalCircleFun hn))
    (continuous_orthogonalCircleFun hn)

theorem orthogonalCircle_mk (A : NH) :
    (orthogonalCircle hn ((A : NormalizerQuotient (orthogonalStabilizer n 2)) :
      OrthogonalNormalizerCosets hn) : ℂ) = planeCoord hn A ^ 2 :=
  rfl

/-- **`N` acts on `N ⧸ S ≅ S¹` by rotations and reflections.** -/
theorem orthogonalCircle_smul (m : NormalizerQuotient (orthogonalStabilizer n 2)) :
    ∃ a : Circle, (∀ y, orthogonalCircle hn (m • y) = a * orthogonalCircle hn y) ∨
      ∀ y, orthogonalCircle hn (m • y) = a * (orthogonalCircle hn y)⁻¹ := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective m
  refine ⟨normalizerCirclePoint hn A, (exists_normalizerCirclePoint_mul hn A).imp
    (fun h y => ?_) fun h y => ?_⟩ <;>
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective y
    exact h B

theorem planeFlip_mem_normalizer : planeFlip hn ∈ NH := by
  have hinv : (planeFlip hn)⁻¹ = planeFlip hn := inv_eq_of_mul_eq_one_left (planeFlip_mul_self hn)
  rw [Subgroup.mem_normalizer_iff'']
  intro A
  rw [mem_orthogonalStabilizer_two_iff hn, mem_orthogonalStabilizer_two_iff hn, mul_smul, mul_smul,
    mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff, planeFlip_smul_sigmaE0,
    planeFlip_smul_sigmaE1, smul_neg, neg_inj]

/-- **`diag(1, -1)` acts on `N ⧸ S ≅ S¹` by the reflection `z ↦ z⁻¹`.** -/
theorem exists_orthogonalCircle_smul_inv :
    ∃ m : NormalizerQuotient (orthogonalStabilizer n 2), ∃ a : Circle,
      ∀ y, orthogonalCircle hn (m • y) = a * (orthogonalCircle hn y)⁻¹ := by
  refine ⟨((⟨planeFlip hn, planeFlip_mem_normalizer hn⟩ : NH) :
    NormalizerQuotient (orthogonalStabilizer n 2)), 1, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective y
  apply Circle.ext
  rw [one_mul, Circle.coe_inv_eq_conj]
  change planeCoord hn (planeFlip hn * B) ^ 2 = conj (planeCoord hn B ^ 2)
  rw [map_pow]
  congr 1
  rw [planeCoord, mul_smul, planeFlip_smul]
  apply Complex.ext
  · exact inner_sigmaE0_planeFlipFun hn _
  · exact inner_sigmaE1_planeFlipFun hn _

/-! ### The collar of `D²` -/

theorem norm_diskCollar (z : Circle) (t : Icc (0 : ℝ) 2) :
    ‖((1 - (t : ℝ) / 4 : ℝ) : ℂ) * z‖ = 1 - (t : ℝ) / 4 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith [t.2.2]

/-- **The collar `(z, t) ↦ (1 - t/4) z` of the boundary circle of `D²`**, `t ∈ [0, 2]`. -/
def diskCollar : BoundaryCollar Circle (closedBall (0 : ℂ) 1) where
  toFun := ⟨fun p => ⟨((1 - (p.2 : ℝ) / 4 : ℝ) : ℂ) * p.1, by
      rw [mem_closedBall_zero_iff, norm_diskCollar]
      linarith [p.2.2.1]⟩, by fun_prop⟩
  isClosedEmbedding := by
    refine Continuous.isClosedEmbedding (by fun_prop) ?_
    rintro ⟨z, t⟩ ⟨w, s⟩ h
    have h' : ((1 - (t : ℝ) / 4 : ℝ) : ℂ) * z = ((1 - (s : ℝ) / 4 : ℝ) : ℂ) * w :=
      congrArg Subtype.val h
    have hts : (t : ℝ) = s := by
      have := congrArg norm h'
      rw [norm_diskCollar, norm_diskCollar] at this
      linarith
    rw [hts] at h'
    have hne : ((1 - (s : ℝ) / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [s.2.2])
    exact Prod.ext (Circle.ext (mul_left_cancel₀ hne h')) (Subtype.ext hts)
  isOpen_image_lt := by
    have : (fun p : Circle × Icc (0 : ℝ) 2 => (⟨((1 - (p.2 : ℝ) / 4 : ℝ) : ℂ) * p.1, by
        rw [mem_closedBall_zero_iff, norm_diskCollar]
        linarith [p.2.2.1]⟩ : closedBall (0 : ℂ) 1)) '' {p | (p.2 : ℝ) < 2} =
        {x : closedBall (0 : ℂ) 1 | 1 / 2 < ‖(x : ℂ)‖} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change 1 / 2 < ‖((1 - (p.2 : ℝ) / 4 : ℝ) : ℂ) * p.1‖
        rw [norm_diskCollar]
        linarith [show (p.2 : ℝ) < 2 from hp]
      · intro hx
        have hx1 := mem_closedBall_zero_iff.1 x.2
        have hx2 : 1 / 2 < ‖(x : ℂ)‖ := hx
        have hx0 : ‖(x : ℂ)‖ ≠ 0 := by linarith
        refine ⟨(⟨(x : ℂ) / ‖(x : ℂ)‖, mem_sphere_zero_iff_norm.2 ?_⟩,
          ⟨4 * (1 - ‖(x : ℂ)‖), by linarith, by linarith⟩), ?_, ?_⟩
        · rw [norm_div, Complex.norm_real, norm_norm, div_self hx0]
        · change 4 * (1 - ‖(x : ℂ)‖) < 2
          linarith
        · apply Subtype.ext
          change ((1 - 4 * (1 - ‖(x : ℂ)‖) / 4 : ℝ) : ℂ) * ((x : ℂ) / ‖(x : ℂ)‖) = x
          rw [show 1 - 4 * (1 - ‖(x : ℂ)‖) / 4 = ‖(x : ℂ)‖ by ring]
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hx0)
    exact this ▸ isOpen_lt continuous_const (continuous_subtype_val.norm)

theorem coe_diskCollar_onI_zero (z : Circle) :
    (diskCollar.onI (z, 0) : ℂ) = z := by
  change ((1 - (0 : ℝ) / 4 : ℝ) : ℂ) * z = z
  norm_num

theorem diskOrbitStructure_onI_zero (z : Circle) :
    diskOrbitStructure n (diskCollar.onI (z, 0)) = OrbitType.mk (orthogonalStabilizer n 1) := by
  have h : ‖(diskCollar.onI (z, 0) : ℂ)‖ = 1 := by
    rw [coe_diskCollar_onI_zero, Circle.norm_coe]
  simp only [diskOrbitStructure, h, ↓reduceIte]

theorem diskOrbitStructure_of_forall_ne (x : closedBall (0 : ℂ) 1)
    (hx : ∀ z, x ≠ diskCollar.onI (z, 0)) :
    diskOrbitStructure n x = OrbitType.mk (orthogonalStabilizer n 2) := by
  have h : ‖(x : ℂ)‖ ≠ 1 := fun h => hx ⟨x, mem_sphere_zero_iff_norm.2 h⟩
    (Subtype.ext (coe_diskCollar_onI_zero ⟨x, mem_sphere_zero_iff_norm.2 h⟩).symm)
  simp only [diskOrbitStructure, h, ↓reduceIte]

/-! ### The classification -/

/-- **Example V.6.3 for `O(n)`-spaces over `D²`** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 257–258), `n ≥ 2`. For `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)` and a principal
`N`-bundle `P` over `X₁ ⊆ D²`, the proper `O(n)`-spaces over `D²` with isotropy types `O(n - 1)` on
the boundary circle and `O(n - 2)` inside and with regular bundle `ρ` correspond to `ℤ₊ = ℕ`. The
class of `Y(ρ, (Q, f))` goes to the absolute value of the degree of `S¹ → N ⧸ S ≅ S¹`, where
`S¹ → N ⧸ S` is the map `g` of the section of `f`, `g(p_Q(q)) = m⁻¹ S` for
`f(q) = e(m, c(p_Q(q), 1))`, and `N ⧸ S ≅ S¹` is `TopComb.orthogonalCircle`. -/
theorem secondClassification_orthogonal
    {P : Type} [TopologicalSpace P] [T2Space P]
    [MulAction (NormalizerQuotient (orthogonalStabilizer n 2)) P] {pP : P → diskCollar.regular}
    (hP : HasEquivariantCharts (NormalizerQuotient (orthogonalStabilizer n 2)) pP) :
    ∃ Ψ : ProperSpaceClasses (orthogonalStabilizer_two_le_one hn) diskCollar hP
        diskOrbitStructure_of_forall_ne ≃ ℕ,
      ∀ (e : NormalizerQuotient (orthogonalStabilizer n 2) × diskCollar.regular ≃ₜ P),
        (∀ m m' x, e (m * m', x) = m • e (m', x)) → (∀ m x, pP (e (m, x)) = x) →
        ∀ {Q : Type} [TopologicalSpace Q] [T2Space Q]
          [MulAction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) Q]
          {pQ : Q → Circle} {f : Q → regularTop diskCollar hP}
          (hf : IsReduction (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)) pQ
            (regularTopProj diskCollar hP) f)
          (g : C(Circle, OrthogonalNormalizerCosets hn)),
          (∀ q, g (pQ q) = (((e.symm (f q : P)).1⁻¹ :
            NormalizerQuotient (orthogonalStabilizer n 2)) : OrthogonalNormalizerCosets hn)) →
          Ψ (Quotient.mk _ (ProperSpaceOver.ofReduction (orthogonalStabilizer_two_le_one hn)
              diskCollar hP diskOrbitStructure_of_forall_ne
              (isFiniteDimRealLieGroup_orthogonalGroup n) (isClosed_orthogonalStabilizer_two hn)
              (isClosed_orthogonalStabilizer_one hn) diskOrbitStructure_onI_zero hf)) =
            (circleMapDegree (orthogonalCircle hn) g).natAbs := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact secondClassification_circle (orthogonalStabilizer_two_le_one hn) diskCollar
    (Homeomorph.refl Circle) hP (isFiniteDimRealLieGroup_orthogonalGroup n)
    (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
    diskOrbitStructure_onI_zero diskOrbitStructure_of_forall_ne
    HereditarilyParacompact.of_metrizableSpace (orthogonalCircle hn) (orthogonalCircle_smul hn)
    (exists_orthogonalCircle_smul_inv hn)

end TopComb
