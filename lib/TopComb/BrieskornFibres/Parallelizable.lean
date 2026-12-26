module

public import TopComb.BrieskornFibres.CircleAction
public import TopComb.CircleBoundaryIndex.Fillings

@[expose] public section

/-!
# Brieskorn fibres are parallelizable

Let `f(x) = ∑ xᵢ^{aᵢ}`, `aᵢ ≥ 2`, with an exponent `a_k = 2`. The compact fibre
`V = {f(x) = 1 - |x|^{2m}, |x| ≤ 1}` is parallelizable
(`TopComb.BrieskornFibres.isParallelizable_fibre`). The trivialization is given by formulas. Let
`g(x)` be the vector with `df(v) = ⟨g, v⟩` and `F = f + |x|^{2m}`.

* Let `P = (xᵢ/aᵢ) + d g`, `d = 1/m²`, `D = df(P) = f + d |g|² > 0`. The map
  `h ↦ D h - df(h) P` of the kernel of `dF` to the kernel of `df` is injective, since
  `dF(P) > 0`.
* Let `q = g + i |g| e_k`. On `V` the vector `g` is not a positive multiple of `-i e_k`, as `f` is
  negative at the points where this holds. So `q_k ≠ 0` and `df(q) ≠ 0`, and `h ↦ q_k h - h_k q` is
  an injective map of the kernel of `df` to the space `{v | v_k = 0}`, which does not depend on
  `x`.
-/

noncomputable section

open Set Function Module Filter Topology TauCeti Manifold

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.BrieskornFibres

open Brieskorn

variable {ι : Type} [Fintype ι] {a : ι → ℕ}

variable (a) in
/-- **The conjugate gradient** `g` of `f`, `df(v) = ⟨g, v⟩`. -/
def gradVec (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => conj ((a i : ℂ) * x i ^ (a i - 1))

theorem polyDeriv_eq_inner (x v : EuclideanSpace ℂ ι) :
    polyDeriv a x v = inner ℂ (gradVec a x) v := by
  rw [polyDeriv_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = v i * conj (conj _)
  rw [Complex.conj_conj, mul_comm]

theorem polyDeriv_gradVec (x : EuclideanSpace ℂ ι) :
    polyDeriv a x (gradVec a x) = ((‖gradVec a x‖ ^ 2 : ℝ) : ℂ) := by
  rw [polyDeriv_eq_inner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [Fintype ι] in
theorem continuous_gradVec : Continuous (gradVec a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Complex.continuous_conj.comp
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.pow _)))

omit [Fintype ι] in
theorem continuous_euler : Continuous (euler a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) i).continuous)

theorem gradVec_ne_zero (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    gradVec a x ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_apply hx
  intro h
  have h' := congrArg (fun v : EuclideanSpace ℂ ι => v i) h
  exact mul_ne_zero (Nat.cast_ne_zero.2 (ha i)) (pow_ne_zero _ hi)
    ((map_eq_zero _).1 (show conj ((a i : ℂ) * x i ^ (a i - 1)) = 0 from h'))

/-! ### From the kernel of `dF` to the kernel of `df` -/

variable (a) in
/-- **The vector** `P = (xᵢ/aᵢ) + g/m²`. -/
def liftVec (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  euler a x + ((topExp a : ℝ) ^ 2)⁻¹ • gradVec a x

variable (a) in
/-- **The number** `D = df(P)`. -/
def liftNum (x : EuclideanSpace ℂ ι) : ℝ :=
  1 - (‖x‖ ^ 2) ^ topExp a + ((topExp a : ℝ) ^ 2)⁻¹ * ‖gradVec a x‖ ^ 2

theorem polyDeriv_liftVec (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι} (hx : x ∈ openFibre a) :
    polyDeriv a x (liftVec a x) = (liftNum a x : ℂ) := by
  have h : polyDeriv a x (((topExp a : ℝ) ^ 2)⁻¹ • gradVec a x) =
      (((topExp a : ℝ) ^ 2)⁻¹ : ℝ) • polyDeriv a x (gradVec a x) :=
    ((polyDeriv a x).restrictScalars ℝ).map_smul _ _
  rw [liftVec, map_add, h, polyDeriv_euler ha, polyDeriv_gradVec, mem_openFibre.1 hx, liftNum,
    Complex.real_smul]
  push_cast
  ring

theorem liftNum_pos (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι} (hx : x ∈ openFibre a)
    (hx₁ : ‖x‖ ^ 2 ≤ 1) : 0 < liftNum a x := by
  have h₁ : (‖x‖ ^ 2) ^ topExp a ≤ 1 := pow_le_one₀ (sq_nonneg _) hx₁
  have h₂ : 0 < ‖gradVec a x‖ :=
    norm_pos_iff.2 (gradVec_ne_zero ha (ne_zero_of_mem_openFibre ha hx))
  have h₃ : (0 : ℝ) < topExp a := Nat.cast_pos.2 topExp_pos
  have h₄ : 0 < ((topExp a : ℝ) ^ 2)⁻¹ * ‖gradVec a x‖ ^ 2 := by positivity
  rw [liftNum]
  linarith

/-- **The derivative of `F` is positive on `P`.** -/
theorem liftNum_add_radDeriv_pos (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι}
    (hx₁ : ‖x‖ ^ 2 ≤ 1) : 0 < liftNum a x + radDeriv a x (liftVec a x) := by
  have hm : (0 : ℝ) < topExp a := Nat.cast_pos.2 topExp_pos
  set m : ℝ := (topExp a : ℝ)
  set s : ℝ := ‖x‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  set G : ℝ := ‖gradVec a x‖
  set R : ℝ := radFactor a x
  have hR : 0 ≤ R := mul_nonneg hm.le (pow_nonneg hs _)
  have h₁ : -(2 * R * (‖x‖ * G)) ≤ radDeriv a x (gradVec a x) := by
    have h := abs_real_inner_le_norm x (gradVec a x)
    have h' := (abs_le.1 h).1
    change _ ≤ 2 * R * inner ℝ x (gradVec a x)
    have := mul_le_mul_of_nonneg_left h' (mul_nonneg zero_le_two hR)
    linarith
  have h₂ : R ^ 2 * s ≤ m ^ 2 * s ^ topExp a := by
    have h : (s ^ (topExp a - 1)) ^ 2 * s ≤ s ^ topExp a := by
      have e : (s ^ (topExp a - 1)) ^ 2 * s = s ^ topExp a * s ^ (topExp a - 1) := by
        rw [sq, mul_assoc, pow_sub_one_mul topExp_pos.ne', mul_comm]
      rw [e]
      exact mul_le_of_le_one_right (pow_nonneg hs _) (pow_le_one₀ hs hx₁)
    calc R ^ 2 * s = m ^ 2 * ((s ^ (topExp a - 1)) ^ 2 * s) := by
          change (m * s ^ (topExp a - 1)) ^ 2 * s = _
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have h₃ := le_radDeriv_euler ha x
  have h₄ : radDeriv a x (liftVec a x) =
      radDeriv a x (euler a x) + (m ^ 2)⁻¹ * radDeriv a x (gradVec a x) := by
    rw [liftVec, map_add, map_smul, smul_eq_mul]
  have h₅ : (m ^ 2)⁻¹ * (R ^ 2 * s) ≤ s ^ topExp a := by
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have h₆ : (m ^ 2)⁻¹ * -(2 * R * (‖x‖ * G)) ≤ (m ^ 2)⁻¹ * radDeriv a x (gradVec a x) :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₇ : 0 ≤ (m ^ 2)⁻¹ * (G - R * ‖x‖) ^ 2 := by positivity
  have h₈ : (m ^ 2)⁻¹ * (G - R * ‖x‖) ^ 2 =
      (m ^ 2)⁻¹ * G ^ 2 + (m ^ 2)⁻¹ * -(2 * R * (‖x‖ * G)) + (m ^ 2)⁻¹ * (R ^ 2 * s) := by
    simp only [s]
    ring
  rw [h₄]
  change 0 < 1 - s ^ topExp a + (m ^ 2)⁻¹ * G ^ 2 + _
  change 2 * s ^ topExp a ≤ _ at h₃
  linarith

variable (a) in
/-- **The map** `h ↦ D h - df(h) P`. -/
def liftMap (x h : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  liftNum a x • h - polyDeriv a x h • liftVec a x

theorem polyDeriv_real_smul (x h : EuclideanSpace ℂ ι) (c : ℝ) :
    polyDeriv a x (c • h) = c • polyDeriv a x h :=
  ((polyDeriv a x).restrictScalars ℝ).map_smul _ _

theorem liftMap_add (x h h' : EuclideanSpace ℂ ι) :
    liftMap a x (h + h') = liftMap a x h + liftMap a x h' := by
  rw [liftMap, liftMap, liftMap, map_add, smul_add, add_smul]
  abel

theorem liftMap_smul (x h : EuclideanSpace ℂ ι) (c : ℝ) :
    liftMap a x (c • h) = c • liftMap a x h := by
  rw [liftMap, liftMap, polyDeriv_real_smul, smul_sub, smul_comm, smul_assoc]

theorem polyDeriv_liftMap (ha : ∀ i, a i ≠ 0) {x : EuclideanSpace ℂ ι} (hx : x ∈ openFibre a)
    (h : EuclideanSpace ℂ ι) : polyDeriv a x (liftMap a x h) = 0 := by
  have h₁ : polyDeriv a x (liftNum a x • h) = liftNum a x • polyDeriv a x h :=
    ((polyDeriv a x).restrictScalars ℝ).map_smul _ _
  have h₂ : polyDeriv a x (polyDeriv a x h • liftVec a x) = polyDeriv a x h * liftNum a x := by
    rw [map_smul, polyDeriv_liftVec ha hx, smul_eq_mul]
  rw [liftMap, map_sub, h₁, h₂, Complex.real_smul, mul_comm, sub_self]

/-- `h ↦ D h - df(h) P` is injective on the kernel of `dF`. -/
theorem eq_zero_of_liftMap_eq_zero (ha : ∀ i, a i ≠ 0) {x h : EuclideanSpace ℂ ι}
    (hx : x ∈ openFibre a) (hx₁ : ‖x‖ ^ 2 ≤ 1) (hh : fibreDeriv a x h = 0)
    (h0 : liftMap a x h = 0) : h = 0 := by
  have hr : polyDeriv a x h = ((-radDeriv a x h : ℝ) : ℂ) := by
    rw [fibreDeriv_apply] at hh
    rw [Complex.ofReal_neg]
    exact eq_neg_of_add_eq_zero_left hh
  set c : ℝ := -radDeriv a x h
  have h₁ : liftNum a x • h = c • liftVec a x := by
    have := sub_eq_zero.1 h0
    rw [hr] at this
    exact this
  have h₂ : liftNum a x * -c = c * radDeriv a x (liftVec a x) := by
    have := congrArg (radDeriv a x) h₁
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    rw [← this, neg_neg]
  have h₃ : c * (liftNum a x + radDeriv a x (liftVec a x)) = 0 := by linear_combination -h₂
  have h₄ : c = 0 := (mul_eq_zero.1 h₃).resolve_right (liftNum_add_radDeriv_pos ha hx₁).ne'
  rw [h₄, zero_smul] at h₁
  exact (smul_eq_zero.1 h₁).resolve_left (liftNum_pos ha hx hx₁).ne'

/-! ### From the kernel of `df` to a constant space -/

variable (a) in
/-- **The number** `q_k = g_k + i |g|`. -/
def turnNum (k : ι) (x : EuclideanSpace ℂ ι) : ℂ :=
  gradVec a x k + Complex.I * (‖gradVec a x‖ : ℂ)

variable (a) in
/-- **The vector** `q = g + i |g| e_k`. -/
def turnVec [DecidableEq ι] (k : ι) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  gradVec a x + EuclideanSpace.single k (Complex.I * (‖gradVec a x‖ : ℂ))

/-- **The gradient does not point in the direction `-i e_k`** on the compact fibre. -/
theorem turnNum_ne_zero (ha : ∀ i, 2 ≤ a i) {k : ι} (hk : a k = 2) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ openFibre a) (hx₁ : ‖x‖ ^ 2 ≤ 1) : turnNum a k x ≠ 0 := by
  classical
  intro h
  have ha0 : ∀ i, a i ≠ 0 := fun i => (two_pos.trans_le (ha i)).ne'
  have hG := norm_pos_iff.2 (gradVec_ne_zero ha0 (ne_zero_of_mem_openFibre ha0 hx))
  set G : ℝ := ‖gradVec a x‖
  have hk' : gradVec a x k = -(Complex.I * (G : ℂ)) := eq_neg_of_add_eq_zero_left h
  have h₁ : ‖gradVec a x k‖ = G := by
    rw [hk', norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hG]
  have h₂ : ∀ i, i ≠ k → x i = 0 := by
    have h := EuclideanSpace.norm_sq_eq (gradVec a x)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h₁] at h
    have h' : ∑ i ∈ Finset.univ.erase k, ‖gradVec a x i‖ ^ 2 = 0 := by
      change G ^ 2 = _ at h
      linarith
    intro i hi
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h' i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    have h4 : conj ((a i : ℂ) * x i ^ (a i - 1)) = 0 :=
      norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 ((map_eq_zero _).1 h4)).resolve_left
      (Nat.cast_ne_zero.2 (ha0 i)))
  have h₃ : 2 * x k = Complex.I * (G : ℂ) := by
    have h : conj ((a k : ℂ) * x k ^ (a k - 1)) = -(Complex.I * (G : ℂ)) := hk'
    rw [hk, pow_one] at h
    have h' := congrArg conj h
    rw [Complex.conj_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      neg_neg] at h'
    exact_mod_cast h'
  have h₄ : poly a x = x k ^ 2 := by
    rw [poly, Finset.sum_eq_single k (fun i _ hi => by rw [h₂ i hi, zero_pow (ha0 i)])
      fun h => absurd (Finset.mem_univ k) h, hk]
  have h₅ : (4 : ℂ) * x k ^ 2 = ((-G ^ 2 : ℝ) : ℂ) := by
    have : (4 : ℂ) * x k ^ 2 = (2 * x k) ^ 2 := by ring
    rw [this, h₃, mul_pow, Complex.I_sq]
    push_cast
    ring
  have h₆ : (4 : ℝ) * (1 - (‖x‖ ^ 2) ^ topExp a) = -G ^ 2 := by
    rw [← h₄, mem_openFibre.1 hx, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul] at h₅
    exact Complex.ofReal_injective h₅
  have h₇ : (‖x‖ ^ 2) ^ topExp a ≤ 1 := pow_le_one₀ (sq_nonneg _) hx₁
  have h₈ : 0 < G ^ 2 := pow_pos hG 2
  linarith

theorem polyDeriv_turnVec [DecidableEq ι] (k : ι) (x : EuclideanSpace ℂ ι) :
    polyDeriv a x (turnVec a k x) =
      Complex.I * (‖gradVec a x‖ : ℂ) * conj (turnNum a k x) := by
  rw [turnVec, map_add, polyDeriv_gradVec, polyDeriv_eq_inner, EuclideanSpace.inner_single_right,
    turnNum, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination (‖gradVec a x‖ : ℂ) ^ 2 * Complex.I_sq

variable (a) in
/-- **The map** `h ↦ q_k h - h_k q`. -/
def turnMap [DecidableEq ι] (k : ι) (x h : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  turnNum a k x • h - h k • turnVec a k x

theorem turnMap_add [DecidableEq ι] (k : ι) (x h h' : EuclideanSpace ℂ ι) :
    turnMap a k x (h + h') = turnMap a k x h + turnMap a k x h' := by
  rw [turnMap, turnMap, turnMap, PiLp.add_apply, smul_add, add_smul]
  abel

theorem turnMap_smul [DecidableEq ι] (k : ι) (x h : EuclideanSpace ℂ ι) (c : ℝ) :
    turnMap a k x (c • h) = c • turnMap a k x h := by
  rw [turnMap, turnMap, PiLp.smul_apply, smul_sub, smul_comm, smul_assoc]

theorem turnMap_apply_self [DecidableEq ι] (k : ι) (x h : EuclideanSpace ℂ ι) :
    turnMap a k x h k = 0 := by
  change turnNum a k x * h k - h k * (gradVec a x k + EuclideanSpace.single k _ k) = 0
  rw [EuclideanSpace.single, PiLp.single_apply, ite_eq_left rfl, ← turnNum, mul_comm, sub_self]

/-- `h ↦ q_k h - h_k q` is injective on the kernel of `df`. -/
theorem eq_zero_of_turnMap_eq_zero [DecidableEq ι] (ha : ∀ i, 2 ≤ a i) {k : ι} (hk : a k = 2)
    {x h : EuclideanSpace ℂ ι} (hx : x ∈ openFibre a) (hx₁ : ‖x‖ ^ 2 ≤ 1)
    (hh : polyDeriv a x h = 0) (h0 : turnMap a k x h = 0) : h = 0 := by
  have ha0 : ∀ i, a i ≠ 0 := fun i => (two_pos.trans_le (ha i)).ne'
  have hq := turnNum_ne_zero ha hk hx hx₁
  have h₁ : turnNum a k x • h = h k • turnVec a k x := sub_eq_zero.1 h0
  have h₂ := congrArg (polyDeriv a x) h₁
  rw [map_smul, map_smul, hh, smul_zero, polyDeriv_turnVec, smul_eq_mul, eq_comm] at h₂
  have h₃ : h k = 0 := (mul_eq_zero.1 h₂).resolve_right (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
      (gradVec_ne_zero ha0 (ne_zero_of_mem_openFibre ha0 hx))))) ((map_ne_zero _).2 hq))
  rw [h₃, zero_smul] at h₁
  exact (smul_eq_zero.1 h₁).resolve_left hq

/-! ### The trivialization -/

section Smooth

variable {n : ℕ} [DecidableEq ι] [∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- The vector of the coordinates `j ≠ k`, as a real linear map. -/
def dropMap (k : ι) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ {j // j ≠ k} where
  toFun v := WithLp.toLp 2 fun j => v j.1
  map_add' _ _ := rfl
  map_smul' _ _ := WithLp.ofLp_injective _ (funext fun _ => rfl)
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (EuclideanSpace.proj (𝕜 := ℂ) j.1).continuous)

/-- The space of the coordinates `j ≠ k` has the real dimension `n + 1 = 2 |ι| - 2`. -/
def dropEquiv (k : ι) (n : ℕ) [Fact (2 * Fintype.card ι = n + 3)] :
    EuclideanSpace ℂ {j // j ≠ k} ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    have := (‹Fact (2 * Fintype.card ι = n + 3)›).out
    rw [finrank_euclideanSpace_complex, finrank_euclideanSpace_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    omega)

/-- The coordinates `j ≠ k` of a vector as a point of `ℝⁿ⁺¹`. -/
def dropCoord (k : ι) (n : ℕ) [Fact (2 * Fintype.card ι = n + 3)] :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (dropEquiv k n).toContinuousLinearMap.comp (dropMap k)

theorem eq_zero_of_dropCoord_eq_zero {k : ι} {v : EuclideanSpace ℂ ι} (hk : v k = 0)
    (h : dropCoord k n v = 0) : v = 0 := by
  have h₁ : dropMap k v = 0 := (dropEquiv k n).map_eq_zero_iff.1 h
  ext j
  by_cases hj : j = k
  · exact hj ▸ hk
  · exact congrArg (fun w : EuclideanSpace ℂ {j // j ≠ k} => w ⟨j, hj⟩) h₁

/-- **The trivialization** as a linear map of `ℂ^ι`, `h ↦ (q_k H - H_k q)_{j ≠ k}` with
`H = D h - df(h) P`. -/
def trivMap (k : ι) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun h := dropCoord k n (turnMap a k x (liftMap a x h))
  map_add' h h' := by rw [liftMap_add, turnMap_add, map_add]
  map_smul' c h := by rw [liftMap_smul, turnMap_smul, map_smul, RingHom.id_apply]

omit [∀ i, NeZero (a i)] in
theorem continuous_trivMap (k : ι) :
    Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι =>
      trivMap (a := a) (n := n) k p.1 p.2 := by
  have hg : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => gradVec a p.1 :=
    continuous_gradVec.comp continuous_fst
  have hD : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => liftNum a p.1 :=
    (continuous_const.sub (((continuous_norm.comp continuous_fst).pow 2).pow _)).add
      (continuous_const.mul (hg.norm.pow 2))
  have hd : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => polyDeriv a p.1 p.2 := by
    simp_rw [polyDeriv_eq_inner]
    exact hg.inner continuous_snd
  have hP : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => liftVec a p.1 :=
    (continuous_euler.comp continuous_fst).add (hg.const_smul ((topExp a : ℝ) ^ 2)⁻¹)
  have hH : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => liftMap a p.1 p.2 :=
    (hD.smul continuous_snd).sub (hd.smul hP)
  have hk {f : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} (hf : Continuous f) :
      Continuous fun p => f p k := (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp hf
  have hG : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι =>
      Complex.I * (‖gradVec a p.1‖ : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hg.norm)
  have hq : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => turnNum a k p.1 :=
    (hk hg).add hG
  have hQ : Continuous fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι => turnVec a k p.1 := by
    refine hg.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
    by_cases hj : j = k
    · subst hj
      simpa using hG
    · simpa [hj] using continuous_const
  exact (dropCoord k n).continuous.comp ((hq.smul hH).sub ((hk hH).smul hQ))

omit [∀ i, NeZero (a i)] in
theorem continuous_trivMap_apply (k : ι) {T : Type*} [TopologicalSpace T]
    {f h : T → EuclideanSpace ℂ ι} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun t => trivMap (a := a) (n := n) k (f t) (h t) := by
  have h₁ : Continuous fun t => (f t, h t) := hf.prodMk hh
  have h₂ := continuous_trivMap (a := a) (n := n) k
  have h₃ := h₂.comp h₁
  exact h₃

/-- **Brieskorn fibres are parallelizable**: let `aᵢ ≥ 2` for all `i` and `a_k = 2` for some `k`.
Then the tangent bundle of the compact fibre of `∑ xᵢ^{aᵢ}` is trivial. -/
theorem isParallelizable_fibre (ha : ∀ i, 2 ≤ a i) {k : ι} (hk : a k = 2) :
    haveI : IsManifold (𝓡∂ (n + 1)) 1 (Fibre a) := .of_le (n := ∞) (by simp)
    IsParallelizable (𝓡∂ (n + 1)) (Fibre a) := by
  have : IsManifold (𝓡∂ (n + 1)) 1 (Fibre a) := .of_le (n := ∞) (by simp)
  let D (x : Fibre a) : TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] EuclideanSpace ℂ ι :=
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℂ ι) (Fibre.val : Fibre a → _) x).toLinearMap
  have hD : Continuous fun v : TangentBundle (𝓡∂ (n + 1)) (Fibre a) => D v.1 v.2 := by
    have h₁ := (Fibre.contMDiff_val (a := a) (n := n)).continuous_tangentMap (by simp)
    exact continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℂ ι)).continuous.comp h₁)
  refine ⟨fun x => (trivMap (a := a) (n := n) k x.val).comp (D x), fun x => ?_, ?_⟩
  · have hinj : Injective ((trivMap (a := a) (n := n) k x.val).comp (D x)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have ha0 : ∀ i, a i ≠ 0 := fun i => (two_pos.trans_le (ha i)).ne'
      have hx := x.1.2
      have hx₁ := x.norm_sq_le
      have h₁ : fibreDeriv a x.val (D x v) = 0 := fibreDeriv_mfderiv_val x v
      have hv' : dropCoord k n (turnMap a k x.val (liftMap a x.val (D x v))) = 0 := hv
      have h₂ := eq_zero_of_dropCoord_eq_zero (turnMap_apply_self k x.val _) hv'
      have h₃ := eq_zero_of_turnMap_eq_zero ha hk hx hx₁ (polyDeriv_liftMap ha0 hx _) h₂
      have h₄ := eq_zero_of_liftMap_eq_zero ha0 hx hx₁ h₁ h₃
      exact Fibre.injective_mfderiv_val x (h₄.trans (map_zero _).symm)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1
      (show Injective (show EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        (trivMap (a := a) (n := n) k x.val).comp (D x)) from hinj)⟩
  · have h₁ : Continuous fun v : TangentBundle (𝓡∂ (n + 1)) (Fibre a) => v.1 :=
      FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n + 1))) _
    exact continuous_trivMap_apply k (Fibre.continuous_val.comp h₁) hD

end Smooth

end TopComb.BrieskornFibres
