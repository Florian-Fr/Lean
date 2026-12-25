module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TopComb.StageLocalization.IsolatedPoints

/-!
# The localization formula for the rotations of the two-sphere

The circle acts on `S² = {(z, t) ∈ ℂ × ℝ : |z|² + t² = 1}` by `λ (z, t) = (λᵐ z, t)`, `m ≥ 1`, with
the two poles `(0, ±1)` as fixed points. The projection to `ℂ` is an equivariant chart at both
poles, so both have the weight `m`, and the orientations of `ℂ` at the two poles are opposite for
`S²`. The localization formula says:

* `TopComb.StageLocalization.rotationMass_add`: the masses of the two poles are opposite,
  `ε_+ + ε_- = 0`, that is `1/(m c) + 1/(-m c) = 0`;
* `TopComb.StageLocalization.exists_rotation_eq`: for `α ∈ H²(S(ℂ^{N+1}) ×_{S¹} S²; K)` with
  `α|_{(0, 1)} = a c` and `α|_{(0, -1)} = b c` the value of `ε` on `α|_{S²}` is `(a - b)/m · ε_+`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb.StageLocalization

/-- The two-sphere in `ℂ × ℝ`, with the rotation `λ (z, t) = (λᵐ z, t)`. -/
def RotationSphere (m : ℕ) : Type := {p : CirclePowerRep m × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

namespace RotationSphere

variable (m : ℕ)

instance : TopologicalSpace (RotationSphere m) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (RotationSphere m) := inferInstanceAs (T2Space (Subtype _))

/-- The height is continuous. -/
theorem continuous_height : Continuous fun y : RotationSphere m ↦ y.1.2 :=
  continuous_snd.comp continuous_subtype_val

/-- The projection to `ℂ` is continuous. -/
theorem continuous_disc : Continuous fun y : RotationSphere m ↦ y.1.1 :=
  continuous_fst.comp continuous_subtype_val

/-- The rotation preserves the norm of the first coordinate. -/
theorem norm_smul_powerRep (g : Circle) (z : CirclePowerRep m) : ‖g • z‖ = ‖z‖ := by
  change ‖((g ^ m : Circle) : ℂ) * CirclePowerRep.val m z‖ = ‖CirclePowerRep.val m z‖
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- The rotation `λ (z, t) = (λᵐ z, t)`. -/
instance : MulAction Circle (RotationSphere m) where
  smul g y := ⟨(g • y.1.1, y.1.2), by
    change ‖g • y.1.1‖ ^ 2 + y.1.2 ^ 2 = 1
    rw [norm_smul_powerRep]
    exact y.2⟩
  one_smul y := Subtype.ext (Prod.ext (one_smul Circle y.1.1) rfl)
  mul_smul g h y := Subtype.ext (Prod.ext (mul_smul g h y.1.1) rfl)

instance : ContinuousSMul Circle (RotationSphere m) where
  continuous_smul := Continuous.subtype_mk
    ((continuous_fst.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _

instance : CompactSpace (RotationSphere m) := by
  have : IsCompact {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const) ((Metric.isBounded_closedBall
        (x := (0 : ℂ × ℝ)) (r := 1)).subset fun p hp ↦ ?_)
    have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      ← sq_le_one_iff_abs_le_one]
    exact ⟨by nlinarith [norm_nonneg p.1, sq_nonneg p.2], by nlinarith [sq_nonneg ‖p.1‖]⟩
  exact isCompact_iff_compactSpace.1 this

/-- The sign of a pole. -/
def sign (b : Bool) : ℝ := bif b then 1 else -1

/-- The square of a sign is one. -/
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]

/-- The factor `(1 + |z|²)^{-1/2}`. -/
def factor (z : ℂ) : ℝ := (√(1 + ‖z‖ ^ 2))⁻¹

/-- The factor is positive. -/
theorem factor_pos (z : ℂ) : 0 < factor z := inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The square of the factor. -/
theorem factor_sq (z : ℂ) : factor z ^ 2 * (1 + ‖z‖ ^ 2) = 1 := by
  rw [factor, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The factor is continuous. -/
theorem continuous_factor : Continuous factor :=
  (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun z ↦ (Real.sqrt_pos.2 (by positivity)).ne'

/-- The points `(z, ±1) / √(1 + |z|²)` lie on the sphere. -/
theorem norm_factor_mul (b : Bool) (z : ℂ) :
    ‖(factor z : ℂ) * z‖ ^ 2 + (sign b * factor z) ^ 2 = 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_pos z).le, mul_pow, mul_pow,
    sign_sq, one_mul]
  linarith [factor_sq z]

/-- The factor depends on the norm only. -/
theorem factor_congr {z w : ℂ} (h : ‖z‖ = ‖w‖) : factor z = factor w := by
  rw [factor, factor, h]

/-- The weights of the rotation at the poles. -/
abbrev weights : Fin 1 → ℕ := fun _ ↦ m

/-- **The chart at a pole**: `z ↦ (z, ±1) / √(1 + |z|²)`, a map onto an open half-sphere. -/
def chart (b : Bool) : C(CircleRep (weights m), RotationSphere m) where
  toFun v := ⟨(((factor (v 0) : ℂ) * CirclePowerRep.val m (v 0) : ℂ), sign b * factor (v 0)),
    norm_factor_mul b (v 0)⟩
  continuous_toFun := Continuous.subtype_mk
    (((Complex.continuous_ofReal.comp (continuous_factor.comp (continuous_apply 0))).mul
      (continuous_apply 0)).prodMk
        (continuous_const.mul (continuous_factor.comp (continuous_apply 0)))) _

/-- The charts are equivariant. -/
theorem chart_smul (b : Bool) (g : Circle) (v : CircleRep (weights m)) :
    chart m b (g • v) = g • chart m b v := by
  have h : factor ((g • v) 0) = factor (v 0) :=
    factor_congr (norm_smul_powerRep m g (v 0))
  refine Subtype.ext (Prod.ext ?_ (congrArg (sign b * ·) h))
  change (factor ((g • v) 0) : ℂ) * (((g ^ m : Circle) : ℂ) * CirclePowerRep.val m (v 0)) =
    ((g ^ m : Circle) : ℂ) * ((factor (v 0) : ℂ) * CirclePowerRep.val m (v 0))
  rw [h]
  ring

/-- The image of a chart is a half-sphere. -/
theorem range_chart (b : Bool) : range (chart m b) = {y | 0 < sign b * y.1.2} := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    change 0 < sign b * (sign b * factor (v 0))
    rw [← mul_assoc, ← sq, sign_sq, one_mul]
    exact factor_pos _
  · intro hy
    have hy' : 0 < sign b * y.1.2 := hy
    let s : ℝ := sign b * y.1.2
    have hs : s ^ 2 = y.1.2 ^ 2 := by rw [mul_pow, sign_sq, one_mul]
    have h1 : ‖CirclePowerRep.val m y.1.1‖ ^ 2 + s ^ 2 = 1 := by rw [hs]; exact y.2
    let w : ℂ := ((s⁻¹ : ℝ) : ℂ) * CirclePowerRep.val m y.1.1
    have hf : factor w = s := by
      have h2 : 1 + ‖w‖ ^ 2 = (s⁻¹) ^ 2 := by
        have hs0 : s ≠ 0 := hy'.ne'
        have h3 : ‖w‖ ^ 2 = s⁻¹ ^ 2 * ‖CirclePowerRep.val m y.1.1‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hy').le, mul_pow]
        have h4 : s⁻¹ ^ 2 * s ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs0, one_pow]
        rw [h3]
        linear_combination s⁻¹ ^ 2 * h1 - h4
      rw [factor, h2, Real.sqrt_sq (inv_pos.2 hy').le, inv_inv]
    refine ⟨fun _ ↦ w, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (factor w : ℂ) * (((s⁻¹ : ℝ) : ℂ) * CirclePowerRep.val m y.1.1) = y.1.1
      rw [hf, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hy'.ne', Complex.ofReal_one,
        one_mul]
    · change sign b * factor w = y.1.2
      rw [hf, ← mul_assoc, ← sq, sign_sq, one_mul]

/-- The inverse of a chart, `(z, t) ↦ z / |t|`. -/
def chartInv (b : Bool) (y : RotationSphere m) : CircleRep (weights m) :=
  fun _ ↦ (((sign b * y.1.2)⁻¹ : ℝ) : ℂ) * CirclePowerRep.val m y.1.1

/-- The inverse of a chart on its image. -/
theorem chartInv_chart (b : Bool) (v : CircleRep (weights m)) : chartInv m b (chart m b v) = v := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (((sign b * (sign b * factor (v 0)))⁻¹ : ℝ) : ℂ) *
    ((factor (v 0) : ℂ) * CirclePowerRep.val m (v 0)) = v 0
  rw [← mul_assoc (sign b), ← sq, sign_sq, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (factor_pos (v 0)).ne', Complex.ofReal_one, one_mul]

/-- The charts are open embeddings. -/
theorem isOpenEmbedding_chart (b : Bool) : IsOpenEmbedding (chart m b) := by
  have hD : IsOpen {y : RotationSphere m | 0 < sign b * y.1.2} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_height m))
  have hc : ContinuousOn (chartInv m b) {y | 0 < sign b * y.1.2} := by
    refine continuousOn_pi.2 fun _ ↦ ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.inv₀ ?_ fun y hy ↦ (show 0 < sign b * y.1.2 from hy).ne'))
        (continuous_disc m).continuousOn
    exact (continuous_const.mul (continuous_height m)).continuousOn
  refine .of_continuous_injective_isOpenMap (chart m b).continuous
    (Function.LeftInverse.injective (chartInv_chart m b)) fun U hU ↦ ?_
  have e : chart m b '' U = {y | 0 < sign b * y.1.2} ∩ chartInv m b ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨range_chart m b ▸ mem_range_self v, by rwa [mem_preimage, chartInv_chart]⟩
    · rintro ⟨hy, hU⟩
      obtain ⟨v, rfl⟩ : y ∈ range (chart m b) := by rw [range_chart]; exact hy
      exact ⟨v, by rwa [mem_preimage, chartInv_chart] at hU, rfl⟩
  rw [e]
  exact hc.isOpen_inter_preimage hD hU

/-- The images of the two charts are disjoint. -/
theorem pairwise_disjoint_range :
    Pairwise (Function.onFun Disjoint fun b ↦ range (chart m b)) := by
  intro b b' hb
  refine disjoint_left.2 fun y hy hy' ↦ ?_
  have h : 0 < sign b * y.1.2 := (range_chart m b).le hy
  have h' : 0 < sign b' * y.1.2 := (range_chart m b').le hy'
  cases b <;> cases b' <;> simp_all [sign] <;> linarith

/-- The charts cover the fixed points. -/
theorem fixedPoints_subset (hm : m ≠ 0) :
    fixedPoints Circle (RotationSphere m) ⊆ ⋃ b, range (chart m b) := by
  intro y hy
  have hz : CirclePowerRep.val m y.1.1 = 0 := by
    obtain ⟨g, hg⟩ := exists_circle_pow_eq hm (Circle.exp Real.pi)
    have h := congrArg (fun x : RotationSphere m ↦ CirclePowerRep.val m x.1.1) (hy g)
    change ((g ^ m : Circle) : ℂ) * CirclePowerRep.val m y.1.1 = CirclePowerRep.val m y.1.1 at h
    rw [hg, Circle.coe_exp, Complex.exp_pi_mul_I] at h
    linear_combination (-1 / 2 : ℂ) * h
  have h1 : y.1.2 ^ 2 = 1 := by
    have h : ‖CirclePowerRep.val m y.1.1‖ ^ 2 + y.1.2 ^ 2 = 1 := y.2
    rw [hz] at h
    simpa using h
  refine mem_iUnion.2 ?_
  obtain h | h : y.1.2 = 1 ∨ y.1.2 = -1 := by
    rwa [sq, mul_self_eq_one_iff] at h1
  · exact ⟨true, by rw [range_chart]; change 0 < sign true * y.1.2; rw [h]; simp [sign]⟩
  · exact ⟨false, by rw [range_chart]; change 0 < sign false * y.1.2; rw [h]; simp [sign]⟩

/-- The two-sphere in `ℂ × ℝ` is homeomorphic to the standard two-sphere. -/
def homeomorphSphere : RotationSphere m ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun y := ⟨!₂[(CirclePowerRep.val m y.1.1).re, (CirclePowerRep.val m y.1.1).im, y.1.2], by
    have h : ‖CirclePowerRep.val m y.1.1‖ ^ 2 + y.1.2 ^ 2 = 1 := y.2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa [sq] using h⟩
  invFun p := ⟨((⟨p.1 0, p.1 1⟩ : ℂ), p.1 2), by
    have h := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    change ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ ^ 2 + p.1 2 ^ 2 = 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith⟩
  left_inv y := rfl
  right_inv p := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
  continuous_toFun := by
    have h₁ : Continuous fun y : RotationSphere m ↦ CirclePowerRep.val m y.1.1 := continuous_disc m
    have h₂ := continuous_height m
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp h₁
    · exact Complex.continuous_im.comp h₁
    · exact h₂
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p.1 0, p.1 1)) (by fun_prop)

/-- The cohomology of the two-sphere vanishes in degrees greater than two. -/
theorem cohomology_eq_zero (K : Type) [CommRing K] {n : ℕ} (hn : 2 < n)
    (a : CohomologyGroup K (TopCat.of (RotationSphere m)) n) : a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hz := isZero_singularCohomology_topCatSphere_of_ne K (ModuleCat.of K K) 2 n (by omega)
  have := ModuleCat.subsingleton_of_isZero hz
  let e := (homeomorphSphere m).trans Homeomorph.ulift.symm
  let f : C(RotationSphere m, TopCat.sphere.{0} 2) := ⟨e, e.continuous⟩
  let g : C(TopCat.sphere.{0} 2, RotationSphere m) := ⟨e.symm, e.symm.continuous⟩
  have h : g.comp f = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  rw [← pull_id _ a, ← h, pull_comp,
    show pull g (n + 1) a = 0 from Subsingleton.elim (α := (TopCat.sphere.{0} 2).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)) _ _, map_zero]

end RotationSphere

section Formula

variable {m : ℕ} (hm : m ≠ 0) {K : Type} [Field K] [CharZero K]

/-- The mass of the pole `(0, 1)` or `(0, -1)` of the two-sphere, for the rotation of weight `m`
and a linear form on `H²(S²; K)`. -/
def rotationMass (m : ℕ) {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    (ε : CohomologyGroup K (TopCat.of (RotationSphere m)) 2 →ₗ[K] K) (b : Bool) : K :=
  pointMass (q := 1) hc (RotationSphere.chart m b) (RotationSphere.chart_smul m b)
    (RotationSphere.isOpenEmbedding_chart m b) ε

include hm

/-- **The masses of the two poles are opposite**: `ε_+ + ε_- = 0`. This is the localization formula
for the class `1` in degree zero, `1/(m c) + 1/(-m c) = 0`. -/
theorem rotationMass_add {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    (ε : CohomologyGroup K (TopCat.of (RotationSphere m)) 2 →ₗ[K] K) :
    rotationMass m hc ε true + rotationMass m hc ε false = 0 := by
  obtain ⟨N₀, h⟩ := exists_isolated_eq_zero (q := 1) (m := fun _ : Bool ↦ RotationSphere.weights m)
    (fun _ _ ↦ hm) (RotationSphere.chart m) (RotationSphere.chart_smul m)
    (RotationSphere.isOpenEmbedding_chart m) (RotationSphere.pairwise_disjoint_range m)
    (RotationSphere.fixedPoints_subset m hm)
  have key := h K (fun n hn a ↦ RotationSphere.cohomology_eq_zero m K hn a) N₀ le_rfl hc ε
    (i := 0) zero_lt_one cohomologyOne (fun _ ↦ 1) fun b ↦ by
      rw [one_smul]
      exact (cohomologyMap_one _).trans (cohomologyMap_one _).symm
  rw [Fintype.sum_bool, Fin.prod_univ_one, ← mul_add] at key
  exact (mul_eq_zero.1 key).resolve_left (one_div_ne_zero (Nat.cast_ne_zero.2 hm))

/-- **The localization formula for a rotation of the two-sphere.** There is an `N₀` such that for
`N ≥ N₀` and every class `α ∈ H²(S(ℂ^{N+1}) ×_{S¹} S²; K)` with restrictions `a c` and `b c` to the
poles `(0, 1)` and `(0, -1)`, `ε(α|_{S²}) = (a - b)/m · ε_+`. -/
theorem exists_rotation_eq : ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
    ∀ {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
      (hc : universalNumeration.IsLineEulerClass 1 c)
      (ε : CohomologyGroup K (TopCat.of (RotationSphere m)) 2 →ₗ[K] K) (z : ScalarSphere N)
      (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) (RotationSphere m))) 2)
      (a : Bool → K),
      (∀ b, pull ((pointTube (RotationSphere.chart m b) (RotationSphere.chart_smul m b)
        (RotationSphere.isOpenEmbedding_chart m b)).stage (ScalarSphere N)).core 2 α =
        a b • pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1}) 2
          (classPow c 1)) →
      ε (pull (fiberIncl (RotationSphere m) z) 2 α) =
        (a true - a false) / m * rotationMass m hc ε true := by
  obtain ⟨N₀, h⟩ := exists_isolated_eq (q := 1) (m := fun _ : Bool ↦ RotationSphere.weights m)
    (fun _ _ ↦ hm) (RotationSphere.chart m) (RotationSphere.chart_smul m)
    (RotationSphere.isOpenEmbedding_chart m) (RotationSphere.pairwise_disjoint_range m)
    (RotationSphere.fixedPoints_subset m hm)
  refine ⟨N₀, fun K _ _ N hN c hc ε z α a hα ↦ ?_⟩
  have key := h K (fun n hn a ↦ RotationSphere.cohomology_eq_zero m K hn a) N hN hc ε z α a hα
  have hs : rotationMass m hc ε false = -rotationMass m hc ε true :=
    eq_neg_of_add_eq_zero_right (rotationMass_add hm hc ε)
  rw [Fintype.sum_bool, Fin.prod_univ_one] at key
  refine key.trans ?_
  change a true / m * rotationMass m hc ε true + a false / m * rotationMass m hc ε false = _
  rw [hs]
  ring

end Formula

end TopComb.StageLocalization
