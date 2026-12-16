module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The model spaces of constant curvature in polar coordinates

Let `V` be a real inner product space, thought of as the tangent space at a point `o` of the
simply connected model space of constant curvature `K`, and write `s_K`, `c_K` for the model sine
and cosine (`TauCeti.curvatureSine`, `TauCeti.curvatureCosine`). In geodesic polar coordinates
`v ↦ exp_o v` the model metric at `v ≠ 0` is

`|z|²_v = ⟪z, v⟫² / ‖v‖² + (s_K(‖v‖)/‖v‖)² ‖z⊥‖²`, where `z⊥ = z - (⟪z, v⟫ / ‖v‖²) v`

(`TopComb.Jung.modelNormSq`), and the law of cosines gives the model distance `d` of `exp_o v` and
`exp_o w`, for `K ≠ 0`, through

`c_K(d) = c_K(‖v‖) c_K(‖w‖) + K s_K(‖v‖) s_K(‖w‖) cos ∠(v, w)` (`TopComb.Jung.modelCos`).

For `K > 0` this is the spherical law of cosines `cos(√K d) = cos(√K ‖v‖) cos(√K ‖w‖) +
sin(√K ‖v‖) sin(√K ‖w‖) cos ∠(v, w)`, for `K < 0` the hyperbolic one
`cosh(√(-K) d) = cosh(√(-K) ‖v‖) cosh(√(-K) ‖w‖) - sinh(√(-K) ‖v‖) sinh(√(-K) ‖w‖) cos ∠(v, w)`.

The main results are the corresponding comparison for curves: a curve `w` in `V \ {0}` from `v₀` to
`v₁` of model speed at most `ℓ` on `[0, 1]` has

* `arccos(modelCos K v₀ v₁) ≤ √K ℓ` for `K > 0` (`TopComb.Jung.arccos_modelCos_le`),
* `arcosh(modelCos K v₀ v₁) ≤ √(-K) ℓ` for `K < 0` (`TopComb.Jung.arcosh_modelCos_le`),

that is, the model distance is at most the model length. The proof embeds the model in
`ℝ × V` as the quadric `c² + K ‖X‖² = 1` through `v ↦ (c_K(‖v‖), (s_K(‖v‖)/‖v‖) v)`, where
`modelCos` is the bilinear form `(a, X), (b, Y) ↦ a b + K ⟪X, Y⟫`, and differentiates
`arccos` (`arcosh`) of `modelCos K v₀ (w t)` along the curve.

Finally, for `‖u‖ = ‖v‖ = R` with `n ⟪u, v⟫ ≤ -R²`, the laws of cosines give the bounds
`2 arcsin(√((n+1)/(2n)) sin(√K R)) ≤ arccos(modelCos K u v)` and
`2 arsinh(√((n+1)/(2n)) sinh(√(-K) R)) ≤ arcosh(modelCos K u v)` of Dekster's extension of
Jung's theorem (Theorem 7.1 of arXiv:2309.16648).

## Main results

* `TopComb.Jung.arccos_modelCos_le`, `TopComb.Jung.arcosh_modelCos_le`: model distance is at most
  model length.
* `TopComb.Jung.two_mul_arcsin_le_arccos_modelCos`,
  `TopComb.Jung.two_mul_arsinh_le_arcosh_modelCos`: the laws of cosines in the form used by
  Dekster's theorem.
-/

@[expose] public section

open Real Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace TopComb.Jung

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm of an inner product space is differentiable away from `0`, with derivative
`z ↦ ⟪v, z⟫ / ‖v‖`. -/
theorem hasFDerivAt_norm_of_ne_zero {v : V} (hv : v ≠ 0) :
    HasFDerivAt (fun x : V ↦ ‖x‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (by positivity)
  simp only [sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext z
  simp
  field_simp

/-- The vector part `(s_K(‖v‖)/‖v‖) v` of the model point `exp_o v` in `ℝ × V`. -/
def modelVec (K : ℝ) (v : V) : V := (curvatureSine K ‖v‖ / ‖v‖) • v

/-- **The law of cosines of the model space of curvature `K`**: `c_K` of the model distance of
`exp_o v` and `exp_o w`, that is
`c_K(‖v‖) c_K(‖w‖) + K ⟪(s_K(‖v‖)/‖v‖) v, (s_K(‖w‖)/‖w‖) w⟫`. -/
def modelCos (K : ℝ) (v w : V) : ℝ :=
  curvatureCosine K ‖v‖ * curvatureCosine K ‖w‖ + K * ⟪modelVec K v, modelVec K w⟫

/-- The squared length of `z` at `v` for the model metric of curvature `K` in polar coordinates:
`⟪z, v⟫² / ‖v‖² + (s_K(‖v‖)/‖v‖)² ‖z - (⟪z, v⟫ / ‖v‖²) v‖²`. -/
def modelNormSq (K : ℝ) (v z : V) : ℝ :=
  ⟪z, v⟫ ^ 2 / ‖v‖ ^ 2 + (curvatureSine K ‖v‖ / ‖v‖) ^ 2 * ‖z - (⟪z, v⟫ / ‖v‖ ^ 2) • v‖ ^ 2

/-- The factor of Rauch's comparison: `s_{K r²}(1) = s_K(r) / r`. -/
theorem curvatureSine_mul_sq_one_eq (K : ℝ) {r : ℝ} (hr : r ≠ 0) :
    curvatureSine (K * r ^ 2) 1 = curvatureSine K r / r := by
  have h := curvatureSine_div_sq_mul (K * r ^ 2) r 1
  rw [mul_div_assoc, div_self (pow_ne_zero 2 hr), mul_one, mul_one] at h
  rw [h, mul_div_cancel_left₀ _ hr]

/-- The model points lie on the quadric `c² + K ‖X‖² = 1`. -/
theorem curvatureCosine_sq_add_mul_norm_modelVec_sq (K : ℝ) (v : V) :
    curvatureCosine K ‖v‖ ^ 2 + K * ‖modelVec K v‖ ^ 2 = 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [modelVec]
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [modelVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
  exact curvatureCosine_sq_add_mul_curvatureSine_sq K ‖v‖

/-- The law of cosines for two vectors of the same norm `R > 0`. -/
theorem modelCos_of_norm_eq (K : ℝ) {R : ℝ} {u v : V} (hu : ‖u‖ = R) (hv : ‖v‖ = R) :
    modelCos K u v =
      curvatureCosine K R ^ 2 + K * (curvatureSine K R / R) ^ 2 * ⟪u, v⟫ := by
  simp only [modelCos, modelVec, hu, hv, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-! ### The bilinear form of the quadric -/

/-- On the `B`-orthogonal complement of a point `(c, X)` of the quadric `c² + K ‖X‖² = 1`, where
`B((a, X), (b, Y)) = a b + K ⟪X, Y⟫`, the form `K B` is nonnegative. For `K < 0` this is the
reversed Cauchy–Schwarz inequality of Minkowski space. -/
theorem mul_modelForm_self_nonneg {K c b : ℝ} {X U : V} (hx : c ^ 2 + K * ‖X‖ ^ 2 = 1)
    (hu : c * b + K * ⟪X, U⟫ = 0) : 0 ≤ K * (b ^ 2 + K * ‖U‖ ^ 2) := by
  rcases le_or_gt 0 K with hK | hK
  · positivity
  have hcs : ⟪X, U⟫ ^ 2 ≤ ‖X‖ ^ 2 * ‖U‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm X U)).1
      (abs_le.1 (abs_real_inner_le_norm X U)).2
  have hc : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg ‖X‖]
  have hcb : c ^ 2 * b ^ 2 = K ^ 2 * ⟪X, U⟫ ^ 2 := by
    have : c * b = -(K * ⟪X, U⟫) := by linarith
    rw [← mul_pow, this]; ring
  have h1 : K * (c ^ 2 * b ^ 2) ≥ K * (K ^ 2 * (‖X‖ ^ 2 * ‖U‖ ^ 2)) := by
    rw [hcb]; exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg K)) hK.le
  have h2 : 0 ≤ c ^ 2 * (K * (b ^ 2 + K * ‖U‖ ^ 2)) := by
    have : c ^ 2 * (K * (b ^ 2 + K * ‖U‖ ^ 2)) =
        K * (c ^ 2 * b ^ 2) + K ^ 2 * ‖U‖ ^ 2 * c ^ 2 := by ring
    rw [this]
    have h3 : K * (K ^ 2 * (‖X‖ ^ 2 * ‖U‖ ^ 2)) + K ^ 2 * ‖U‖ ^ 2 * c ^ 2 =
        K ^ 2 * ‖U‖ ^ 2 := by linear_combination (K ^ 2 * ‖U‖ ^ 2) * hx
    nlinarith [sq_nonneg (K * ‖U‖)]
  exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : (0 : ℝ) < c ^ 2)

/-- **Cauchy–Schwarz for the quadric.** If `x = (c₀, X₀)` and `x = (c, X)` lie on the quadric
`c² + K ‖X‖² = 1` and `(c', X')` is tangent to it at `(c, X)`, then with
`H = c₀ c + K ⟪X₀, X⟫` and `H' = c₀ c' + K ⟪X₀, X'⟫`,
`H'² ≤ (1 - H²) (c'² + K ‖X'‖²)`. -/
theorem sq_modelForm_le {K c₀ c c' : ℝ} {X₀ X X' : V} (h₀ : c₀ ^ 2 + K * ‖X₀‖ ^ 2 = 1)
    (h : c ^ 2 + K * ‖X‖ ^ 2 = 1) (h' : c * c' + K * ⟪X, X'⟫ = 0) :
    (c₀ * c' + K * ⟪X₀, X'⟫) ^ 2 ≤
      (1 - (c₀ * c + K * ⟪X₀, X⟫) ^ 2) * (c' ^ 2 + K * ‖X'‖ ^ 2) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [zero_mul, add_zero] at h₀ h h' ⊢
    have hc : c ≠ 0 := by rintro rfl; norm_num at h
    have hc' : c' = 0 := by
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact absurd h1 hc
      · exact h1
    simp [hc']
  set H := c₀ * c + K * ⟪X₀, X⟫ with hH
  set H' := c₀ * c' + K * ⟪X₀, X'⟫ with hH'
  have hq : ∀ x : ℝ, 0 ≤ (K * (c' ^ 2 + K * ‖X'‖ ^ 2)) * (x * x) + (-2 * K * H') * x +
      K * (1 - H ^ 2) := by
    intro x
    have hort : c * (c₀ - H * c - x * c') + K * ⟪X, X₀ - H • X - x • X'⟫ = 0 := by
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_comm X₀ X, real_inner_self_eq_norm_sq]
      linear_combination -hH - H * h - x * h'
    have hpos := mul_modelForm_self_nonneg h hort
    have e1 : ‖X₀ - H • X - x • X'‖ ^ 2 = ‖X₀‖ ^ 2 - 2 * H * ⟪X₀, X⟫ - 2 * x * ⟪X₀, X'⟫ +
        H ^ 2 * ‖X‖ ^ 2 + 2 * H * x * ⟪X, X'⟫ + x ^ 2 * ‖X'‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq X₀,
        ← real_inner_self_eq_norm_sq X, ← real_inner_self_eq_norm_sq X']
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_comm X₀ X, real_inner_comm X₀ X', real_inner_comm X X']
      ring
    rw [e1] at hpos
    have key : K * ((c₀ - H * c - x * c') ^ 2 + K * (‖X₀‖ ^ 2 - 2 * H * ⟪X₀, X⟫ -
        2 * x * ⟪X₀, X'⟫ + H ^ 2 * ‖X‖ ^ 2 + 2 * H * x * ⟪X, X'⟫ + x ^ 2 * ‖X'‖ ^ 2)) =
        (K * (c' ^ 2 + K * ‖X'‖ ^ 2)) * (x * x) + (-2 * K * H') * x + K * (1 - H ^ 2) := by
      linear_combination K * h₀ + K * H ^ 2 * h + 2 * K * H * x * h' - 2 * K * H * hH -
        2 * K * x * hH'
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hK2 : 0 < K ^ 2 := by positivity
  have : K ^ 2 * (H' ^ 2 - (1 - H ^ 2) * (c' ^ 2 + K * ‖X'‖ ^ 2)) ≤ 0 := by nlinarith
  have := nonpos_of_mul_nonpos_right this hK2
  linarith

/-! ### Differentiating the law of cosines along a curve -/

/-- Along a differentiable curve `w` in `V \ {0}`, `t ↦ modelCos K v₀ (w t)` has a derivative
`H'` with `H'² ≤ (1 - H²) K |w'|²`, where `H = modelCos K v₀ (w t)` and `|w'|²` is the model
length (`modelNormSq`). -/
theorem exists_hasDerivAt_modelCos (K : ℝ) (v₀ : V) {w : ℝ → V} {w' : V} {t : ℝ}
    (hw : HasDerivAt w w' t) (h0 : w t ≠ 0) :
    ∃ H' : ℝ, HasDerivAt (fun s ↦ modelCos K v₀ (w s)) H' t ∧
      H' ^ 2 ≤ (1 - modelCos K v₀ (w t) ^ 2) * (K * modelNormSq K (w t) w') := by
  set r := ‖w t‖ with hr_def
  have hr : 0 < r := norm_pos_iff.2 h0
  set p := ⟪w t, w'⟫ / r with hp
  have hn : HasDerivAt (fun s ↦ ‖w s‖) p t := by
    have := (hasFDerivAt_norm_of_ne_zero h0).comp_hasDerivAt t hw
    convert this using 1
    · rfl
    · rw [hp]
      simp [div_eq_inv_mul, r]
  set C := curvatureCosine K r
  set S := curvatureSine K r
  have hCS : C ^ 2 + K * S ^ 2 = 1 := curvatureCosine_sq_add_mul_curvatureSine_sq K r
  have hc : HasDerivAt (fun s ↦ curvatureCosine K ‖w s‖) (-K * S * p) t :=
    (hasDerivAt_curvatureCosine K r).comp t hn
  have hφ : HasDerivAt (fun s ↦ curvatureSine K ‖w s‖ / ‖w s‖) ((C * p * r - S * p) / r ^ 2) t :=
    ((hasDerivAt_curvatureSine K r).comp t hn).div hn hr.ne'
  set φ := S / r
  set φ' := (C * p * r - S * p) / r ^ 2
  have hX : HasDerivAt (fun s ↦ modelVec K (w s)) (φ • w' + φ' • w t) t := hφ.smul hw
  set X' := φ • w' + φ' • w t
  set c' := -K * S * p
  set X₀ := modelVec K v₀
  set c₀ := curvatureCosine K ‖v₀‖
  have hH : HasDerivAt (fun s ↦ modelCos K v₀ (w s)) (c₀ * c' + K * ⟪X₀, X'⟫) t := by
    have h1 : HasDerivAt (fun s ↦ ⟪X₀, modelVec K (w s)⟫) ⟪X₀, X'⟫ t := by
      simpa using (hasDerivAt_const t X₀).inner ℝ hX
    exact (hc.const_mul c₀).add (h1.const_mul K)
  refine ⟨_, hH, ?_⟩
  have hXt : modelVec K (w t) = φ • w t := rfl
  have hwp : ⟪w t, w'⟫ = p * r := by rw [hp]; field_simp
  have hnorm : ‖w t‖ ^ 2 = r ^ 2 := rfl
  -- the point and the tangent vector
  have hq₀ := curvatureCosine_sq_add_mul_norm_modelVec_sq K v₀
  have hq := curvatureCosine_sq_add_mul_norm_modelVec_sq K (w t)
  have horth : C * c' + K * ⟪modelVec K (w t), X'⟫ = 0 := by
    rw [hXt]
    simp only [X', inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hwp, hnorm, c', φ, φ']
    field_simp
    ring
  have hlen : c' ^ 2 + K * ‖X'‖ ^ 2 = K * modelNormSq K (w t) w' := by
    have e1 : ‖X'‖ ^ 2 = φ ^ 2 * ‖w'‖ ^ 2 + 2 * φ * φ' * (p * r) + φ' ^ 2 * r ^ 2 := by
      simp only [X']
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm (w t) w', hwp, hnorm]
      ring
    have e2 : ‖w' - (⟪w', w t⟫ / ‖w t‖ ^ 2) • w t‖ ^ 2 = ‖w'‖ ^ 2 - p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm (w t) w', hwp, hnorm]
      field_simp
      ring
    rw [e1, modelNormSq, e2, real_inner_comm (w t) w', hwp, ← hr_def]
    simp only [c', φ, φ']
    field_simp
    linear_combination (K * p ^ 2 * r ^ 2) * hCS
  have := sq_modelForm_le hq₀ hq horth
  rw [hlen] at this
  exact this

/-! ### The model distance is at most the model length -/

/-- A point is at model distance `0` from itself: `modelCos K v v = c_K(0) = 1`. -/
theorem modelCos_self (K : ℝ) (v : V) : modelCos K v v = 1 := by
  rw [modelCos, real_inner_self_eq_norm_sq, ← sq]
  exact curvatureCosine_sq_add_mul_norm_modelVec_sq K v

/-- For `K ≥ 0` the law of cosines takes values in `[-1, 1]`. -/
theorem modelCos_sq_le_one {K : ℝ} (hK : 0 ≤ K) (v w : V) : modelCos K v w ^ 2 ≤ 1 := by
  have h₀ := curvatureCosine_sq_add_mul_norm_modelVec_sq K v
  have h₁ := curvatureCosine_sq_add_mul_norm_modelVec_sq K w
  set a := curvatureCosine K ‖v‖
  set b := curvatureCosine K ‖w‖
  set x := ‖modelVec K v‖
  set y := ‖modelVec K w‖
  set i := ⟪modelVec K v, modelVec K w⟫
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hi : |i| ≤ x * y := abs_real_inner_le_norm _ _
  have hi2 : i ^ 2 ≤ x ^ 2 * y ^ 2 := by
    rw [← mul_pow, ← sq_abs i]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hab : 2 * a * b * i ≤ a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2 := by
    calc 2 * a * b * i ≤ |2 * a * b * i| := le_abs_self _
      _ = 2 * |a| * |b| * |i| := by simp [abs_mul]
      _ ≤ 2 * |a| * |b| * (x * y) := by gcongr
      _ ≤ (|a| * y) ^ 2 + (|b| * x) ^ 2 := by nlinarith [sq_nonneg (|a| * y - |b| * x)]
      _ = a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
  have e : modelCos K v w = a * b + K * i := rfl
  rw [e]
  have h1 : (a * b + K * i) ^ 2 ≤ (a ^ 2 + K * x ^ 2) * (b ^ 2 + K * y ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hab hK, mul_le_mul_of_nonneg_left hi2 (sq_nonneg K)]
  rw [h₀, h₁, one_mul] at h1
  exact h1

/-- For `K ≤ 0` the law of cosines takes values in `[1, ∞)`. -/
theorem one_le_modelCos {K : ℝ} (hK : K ≤ 0) (v w : V) : 1 ≤ modelCos K v w := by
  have h₀ := curvatureCosine_sq_add_mul_norm_modelVec_sq K v
  have h₁ := curvatureCosine_sq_add_mul_norm_modelVec_sq K w
  have ha : 0 < curvatureCosine K ‖v‖ :=
    curvatureCosine_pos (norm_nonneg v) fun h ↦ absurd h (not_lt.2 hK)
  have hb : 0 < curvatureCosine K ‖w‖ :=
    curvatureCosine_pos (norm_nonneg w) fun h ↦ absurd h (not_lt.2 hK)
  set a := curvatureCosine K ‖v‖
  set b := curvatureCosine K ‖w‖
  set x := ‖modelVec K v‖
  set y := ‖modelVec K w‖
  set i := ⟪modelVec K v, modelVec K w⟫
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hi : i ≤ x * y := (le_abs_self i).trans (abs_real_inner_le_norm _ _)
  have hk : 0 ≤ -K := neg_nonneg.2 hK
  have hsq : (1 + -K * (x * y)) ^ 2 ≤ (a * b) ^ 2 := by
    have : (a * b) ^ 2 = (a ^ 2) * (b ^ 2) := mul_pow a b 2
    rw [this, show a ^ 2 = 1 + -K * x ^ 2 by linarith, show b ^ 2 = 1 + -K * y ^ 2 by linarith]
    nlinarith [mul_nonneg hk (sq_nonneg (x - y))]
  have hab : 1 + -K * (x * y) ≤ a * b :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have e : modelCos K v w = a * b + K * i := rfl
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hi hk]

/-- **Spherical comparison of length and distance.** For `K > 0`, a curve `w` in `V \ {0}`,
differentiable on `[0, 1]` (with velocity `w' t 1`) and of model speed at most `ℓ`, satisfies
`arccos(modelCos K (w 0) (w 1)) ≤ √K ℓ`: the spherical distance of its endpoints is at most `ℓ`. -/
theorem arccos_modelCos_le {K ℓ : ℝ} (hK : 0 < K) (hℓ : 0 ≤ ℓ) {w : ℝ → V}
    {w' : ℝ → ℝ →L[ℝ] V} (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt w (w' t) t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0)
    (hlen : ∀ t ∈ Icc (0 : ℝ) 1, modelNormSq K (w t) (w' t 1) ≤ ℓ ^ 2) :
    arccos (modelCos K (w 0) (w 1)) ≤ √K * ℓ := by
  set H : ℝ → ℝ := fun t ↦ modelCos K (w 0) (w t)
  have hH1 (t : ℝ) : H t ^ 2 ≤ 1 := modelCos_sq_le_one hK.le _ _
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, ∃ H', HasDerivAt H H' t ∧
      H' ^ 2 ≤ (1 - H t ^ 2) * (K * ℓ ^ 2) := by
    intro t ht
    obtain ⟨H', h1, h2⟩ := exists_hasDerivAt_modelCos K (w 0) (hw t ht).hasDerivAt (h0 t ht)
    refine ⟨H', h1, h2.trans ?_⟩
    have : 0 ≤ 1 - H t ^ 2 := by linarith [hH1 t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlen t ht) hK.le) this
  choose! H' hH'd hH'le using hH
  have hH0 : H 0 = 1 := modelCos_self K (w 0)
  have hε : ∀ ε : ℝ, 0 < ε → arccos (H 1 / (1 + ε)) ≤ √K * ℓ + arccos (1 / (1 + ε)) := by
    intro ε hε
    have hε1 : 0 < 1 + ε := by linarith
    set g' : ℝ → ℝ := fun t ↦ -(1 / √(1 - (H t / (1 + ε)) ^ 2)) * (H' t / (1 + ε))
    have hD : ∀ t, 0 < (1 + ε) ^ 2 - H t ^ 2 := fun t ↦ by nlinarith [hH1 t]
    have hb : ∀ t, |H t / (1 + ε)| < 1 := fun t ↦ by
      have h1 : |H t| ≤ 1 := by simpa using abs_le_sqrt (hH1 t)
      rw [abs_div, abs_of_pos hε1, div_lt_one hε1]
      linarith
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ arccos (H s / (1 + ε))) (g' t) t := by
      intro t ht
      have h1 := (abs_lt.1 (hb t)).1
      have h2 := (abs_lt.1 (hb t)).2
      have h3 := (hasDerivAt_arccos h1.ne' h2.ne).comp t ((hH'd t ht).div_const (1 + ε))
      exact h3
    have hgle : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ √K * ℓ := by
      intro t ht
      have hD1 : 0 < 1 - (H t / (1 + ε)) ^ 2 := by
        rw [div_pow, sub_pos, div_lt_one (by positivity)]; linarith [hD t]
      rw [← sqrt_sq hℓ, ← sqrt_mul hK.le]
      apply abs_le_sqrt
      have hE : g' t ^ 2 = H' t ^ 2 / ((1 + ε) ^ 2 - H t ^ 2) := by
        simp only [g']
        rw [mul_pow, neg_sq, div_pow, one_pow, sq_sqrt hD1.le]
        field_simp
      rw [hE, div_le_iff₀ (hD t)]
      have : (1 - H t ^ 2) * (K * ℓ ^ 2) ≤ ((1 + ε) ^ 2 - H t ^ 2) * (K * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      nlinarith [hH'le t ht]
    obtain ⟨τ, hτ, hτeq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arccos (H s / (1 + ε))) g'
      zero_lt_one (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg t (Ioo_subset_Icc_self ht))
    have h := (le_abs_self _).trans (hgle τ (Ioo_subset_Icc_self hτ))
    rw [hτeq, sub_zero, div_one, hH0] at h
    linarith
  have hc : ∀ x : ℝ, Tendsto (fun ε : ℝ ↦ arccos (x / (1 + ε))) (𝓝[>] 0) (𝓝 (arccos x)) := by
    intro x
    have h : Tendsto (fun ε : ℝ ↦ x / (1 + ε)) (𝓝 0) (𝓝 (x / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
    rw [add_zero, div_one] at h
    exact ((continuous_arccos.tendsto x).comp h).mono_left nhdsWithin_le_nhds
  have hlim := (hc 1).const_add (√K * ℓ)
  rw [arccos_one, add_zero] at hlim
  exact le_of_tendsto_of_tendsto (hc (H 1)) hlim
    (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')

/-- **Hyperbolic comparison of length and distance.** For `K < 0`, a curve `w` in `V \ {0}`,
differentiable on `[0, 1]` (with velocity `w' t 1`) and of model speed at most `ℓ`, satisfies
`arcosh(modelCos K (w 0) (w 1)) ≤ √(-K) ℓ`: the hyperbolic distance of its endpoints is at most
`ℓ`. -/
theorem arcosh_modelCos_le {K ℓ : ℝ} (hK : K < 0) (hℓ : 0 ≤ ℓ) {w : ℝ → V}
    {w' : ℝ → ℝ →L[ℝ] V} (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt w (w' t) t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0)
    (hlen : ∀ t ∈ Icc (0 : ℝ) 1, modelNormSq K (w t) (w' t 1) ≤ ℓ ^ 2) :
    arcosh (modelCos K (w 0) (w 1)) ≤ √(-K) * ℓ := by
  set H : ℝ → ℝ := fun t ↦ modelCos K (w 0) (w t)
  have hH1 (t : ℝ) : 1 ≤ H t := one_le_modelCos hK.le _ _
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, ∃ H', HasDerivAt H H' t ∧
      H' ^ 2 ≤ (H t ^ 2 - 1) * (-K * ℓ ^ 2) := by
    intro t ht
    obtain ⟨H', h1, h2⟩ := exists_hasDerivAt_modelCos K (w 0) (hw t ht).hasDerivAt (h0 t ht)
    have : 0 ≤ H t ^ 2 - 1 := by nlinarith [hH1 t]
    refine ⟨H', h1, (h2.trans_eq ?_).trans ((mul_le_mul_of_nonneg_left (hlen t ht)
      (mul_nonneg this (neg_nonneg.2 hK.le))).trans_eq ?_)⟩ <;> ring
  choose! H' hH'd hH'le using hH
  have hH0 : H 0 = 1 := modelCos_self K (w 0)
  have hε : ∀ ε : ℝ, 0 < ε → arcosh (H 1 + ε) ≤ √(-K) * ℓ + arcosh (1 + ε) := by
    intro ε hε
    set g' : ℝ → ℝ := fun t ↦ (√((H t + ε) ^ 2 - 1))⁻¹ * H' t
    have hD : ∀ t, 0 < (H t + ε) ^ 2 - 1 := fun t ↦ by nlinarith [hH1 t]
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ arcosh (H s + ε)) (g' t) t := by
      intro t ht
      have h1 : H t + ε ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith [hH1 t]
      have h3 := (hasDerivAt_arcosh h1).comp t ((hH'd t ht).add_const ε)
      exact h3
    have hgle : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ √(-K) * ℓ := by
      intro t ht
      rw [← sqrt_sq hℓ, ← sqrt_mul (neg_nonneg.2 hK.le)]
      apply abs_le_sqrt
      have hE : g' t ^ 2 = H' t ^ 2 / ((H t + ε) ^ 2 - 1) := by
        simp only [g']
        rw [mul_pow, inv_pow, sq_sqrt (hD t).le, div_eq_inv_mul]
      rw [hE, div_le_iff₀ (hD t)]
      have : (H t ^ 2 - 1) * (-K * ℓ ^ 2) ≤ ((H t + ε) ^ 2 - 1) * (-K * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hH1 t])
          (mul_nonneg (neg_nonneg.2 hK.le) (sq_nonneg ℓ))
      nlinarith [hH'le t ht]
    obtain ⟨τ, hτ, hτeq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arcosh (H s + ε)) g'
      zero_lt_one (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg t (Ioo_subset_Icc_self ht))
    have h := (le_abs_self _).trans (hgle τ (Ioo_subset_Icc_self hτ))
    rw [hτeq, sub_zero, div_one, hH0] at h
    linarith
  have hc : ∀ x : ℝ, 1 ≤ x → Tendsto (fun ε : ℝ ↦ arcosh (x + ε)) (𝓝[>] 0) (𝓝 (arcosh x)) := by
    intro x hx
    have h : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝 0) (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h
    have h' : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[Ici 1] x) :=
      tendsto_nhdsWithin_iff.2 ⟨h.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
          simp only [mem_Ici]; linarith⟩
    exact (continuousOn_arcosh x hx).tendsto.comp h'
  have hlim := (hc 1 le_rfl).const_add (√(-K) * ℓ)
  rw [arcosh_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto (hc (H 1) (hH1 1)) hlim
    (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')

/-! ### The laws of cosines in Dekster's theorem -/

/-- **Spherical law of cosines, Jung's bound.** For `K > 0`, `‖u‖ = ‖v‖ = R` with
`0 < √K R ≤ π` and `n ⟪u, v⟫ ≤ -R²` (`n ≥ 1`),
`2 arcsin(√((n+1)/(2n)) sin(√K R)) ≤ arccos(modelCos K u v)`. -/
theorem two_mul_arcsin_le_arccos_modelCos {K R n : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hRπ : √K * R ≤ π) (hn : 1 ≤ n) {u v : V} (hu : ‖u‖ = R) (hv : ‖v‖ = R)
    (huv : n * ⟪u, v⟫ ≤ -R ^ 2) :
    2 * arcsin (√((n + 1) / (2 * n)) * sin (√K * R)) ≤ arccos (modelCos K u v) := by
  have hk : 0 < √K := sqrt_pos.2 hK
  obtain ⟨x, hxd⟩ : ∃ x, √K * R = x := ⟨_, rfl⟩
  rw [hxd] at hRπ ⊢
  have hx : 0 ≤ x := hxd ▸ by positivity
  have hsin : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx hRπ
  have hα : √((n + 1) / (2 * n)) ^ 2 = (n + 1) / (2 * n) := sq_sqrt (by positivity)
  have hα1 : √((n + 1) / (2 * n)) ≤ 1 := by
    rw [sqrt_le_one, div_le_one (by positivity)]; linarith
  set s := √((n + 1) / (2 * n)) * sin x
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    calc s ≤ 1 * 1 := mul_le_mul hα1 (sin_le_one x) hsin zero_le_one
      _ = 1 := one_mul 1
  -- `modelCos K u v ≤ cos²x - sin²x / n = cos(2 arcsin s)`
  have hmc : modelCos K u v = cos x ^ 2 + sin x ^ 2 * (⟪u, v⟫ / R ^ 2) := by
    rw [modelCos_of_norm_eq K hu hv, curvatureCosine_of_pos hK, curvatureSine_of_pos hK, hxd]
    have : (sin x / √K / R) ^ 2 = sin x ^ 2 / (K * R ^ 2) := by
      rw [div_div, div_pow, mul_pow, sq_sqrt hK.le]
    rw [this]
    field_simp
  have hle : modelCos K u v ≤ cos (2 * arcsin s) := by
    rw [hmc, cos_two_mul, cos_arcsin, sq_sqrt (by nlinarith)]
    have h1 : ⟪u, v⟫ / R ^ 2 ≤ -1 / n := by
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : s ^ 2 = (n + 1) / (2 * n) * sin x ^ 2 := by simp only [s]; rw [mul_pow, hα]
    rw [h2, cos_sq']
    have h3 : sin x ^ 2 * (⟪u, v⟫ / R ^ 2) ≤ sin x ^ 2 * (-1 / n) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h4 : 2 * (1 - (n + 1) / (2 * n) * sin x ^ 2) - 1 =
        1 - sin x ^ 2 + sin x ^ 2 * (-1 / n) := by
      field_simp; ring
    linarith
  have hθ0 : 0 ≤ 2 * arcsin s := by have := arcsin_nonneg.2 hs0; linarith
  have hθπ : 2 * arcsin s ≤ π := by have := arcsin_le_pi_div_two s; linarith
  calc 2 * arcsin s = arccos (cos (2 * arcsin s)) := (arccos_cos hθ0 hθπ).symm
    _ ≤ arccos (modelCos K u v) := antitone_arccos hle

/-- **Hyperbolic law of cosines, Jung's bound.** For `K < 0`, `‖u‖ = ‖v‖ = R > 0` and
`n ⟪u, v⟫ ≤ -R²` (`n ≥ 1`),
`2 arsinh(√((n+1)/(2n)) sinh(√(-K) R)) ≤ arcosh(modelCos K u v)`. -/
theorem two_mul_arsinh_le_arcosh_modelCos {K R n : ℝ} (hK : K < 0) (hR : 0 < R) (hn : 1 ≤ n)
    {u v : V} (hu : ‖u‖ = R) (hv : ‖v‖ = R) (huv : n * ⟪u, v⟫ ≤ -R ^ 2) :
    2 * arsinh (√((n + 1) / (2 * n)) * sinh (√(-K) * R)) ≤ arcosh (modelCos K u v) := by
  have hK' : 0 < -K := neg_pos.2 hK
  obtain ⟨x, hxd⟩ : ∃ x, √(-K) * R = x := ⟨_, rfl⟩
  rw [hxd]
  have hα : √((n + 1) / (2 * n)) ^ 2 = (n + 1) / (2 * n) := sq_sqrt (by positivity)
  set s := √((n + 1) / (2 * n)) * sinh x
  have hmc : modelCos K u v = cosh x ^ 2 - sinh x ^ 2 * (⟪u, v⟫ / R ^ 2) := by
    rw [modelCos_of_norm_eq K hu hv, curvatureCosine_of_neg hK, curvatureSine_of_neg hK, hxd]
    have : (sinh x / √(-K) / R) ^ 2 = sinh x ^ 2 / (-K * R ^ 2) := by
      rw [div_div, div_pow, mul_pow, sq_sqrt hK'.le]
    rw [this]
    have hK0 : K ≠ 0 := hK.ne
    field_simp
    ring
  have hle : cosh (2 * arsinh s) ≤ modelCos K u v := by
    rw [hmc, cosh_two_mul, cosh_sq, sinh_arsinh]
    have h1 : ⟪u, v⟫ / R ^ 2 ≤ -1 / n := by
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : s ^ 2 = (n + 1) / (2 * n) * sinh x ^ 2 := by simp only [s]; rw [mul_pow, hα]
    rw [h2, cosh_sq]
    have h3 : sinh x ^ 2 * (⟪u, v⟫ / R ^ 2) ≤ sinh x ^ 2 * (-1 / n) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h4 : (n + 1) / (2 * n) * sinh x ^ 2 + 1 + (n + 1) / (2 * n) * sinh x ^ 2 =
        sinh x ^ 2 + 1 - sinh x ^ 2 * (-1 / n) := by
      field_simp; ring
    linarith
  have hθ0 : 0 ≤ 2 * arsinh s := by
    have hx0 : 0 ≤ x := hxd ▸ by positivity
    have : 0 ≤ s := mul_nonneg (sqrt_nonneg _) (sinh_nonneg_iff.2 hx0)
    have := arsinh_nonneg_iff.2 this; linarith
  calc 2 * arsinh s = arcosh (cosh (2 * arsinh s)) := (arcosh_cosh hθ0).symm
    _ ≤ arcosh (modelCos K u v) :=
      (arcosh_le_arcosh (cosh_pos _) (by linarith [one_le_modelCos hK.le u v])).2 hle

end TopComb.Jung
