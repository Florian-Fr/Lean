module

public import TopComb.TransformationGroups.SigmaSpaceSpheres

/-!
# `W_0^{2n-1} ≈ S^{n-1} × Sⁿ ≈ Σ_0^{2n-1}`

Exercise V.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 294, second part. `W_0^{2n-1}` is the space of points `(z₀, z₁, …, zₙ) ∈ ℂⁿ⁺¹` on the
variety `1 + z₁² + ⋯ + zₙ² = 0` and on the sphere `|z₀|² + |z₁|² + ⋯ + |zₙ|² = 2`. Writing
`zⱼ = xⱼ + i yⱼ` with `x, y ∈ ℝⁿ` (as the exercise does), a point is a triple `(z₀, x, y)`, and
`O(n)` acts by `A(z₀, x, y) = (z₀, Ax, Ay)`, the action of `O(n) ⊆ U(n)` on the last `n` complex
coordinates (`TopComb.WZero n`).

* `TopComb.mem_wZeroSet_iff`: `(z₀, x, y) ∈ W_0` iff `x ⊥ y`, `|y|² = 1 + |x|²` and
  `|z₀|² + 2|x|² = 1`.
* `TopComb.WZero.sphereProdEquiv`: the `O(n)`-equivalence `W_0^{2n-1} ≈ S^{n-1} × Sⁿ`,
  `(z₀, x, y) ↦ (u, (Re z₀, (Im z₀) u + √2 x))` with `u = y/|y|`, `O(n)` acting diagonally on
  `S^{n-1} × Sⁿ`.
* `TopComb.WZero.sigmaSpaceEquiv`: the `O(n)`-equivalence `W_0^{2n-1} ≈ Σ_0^{2n-1}`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Complex

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `∑ (xⱼ + i yⱼ)² = (|x|² - |y|²) + 2i ⟨x, y⟩`. -/
theorem sum_sq_ofReal_add_mul_I (x y : E n) :
    ∑ j, ((x j : ℂ) + (y j : ℂ) * I) ^ 2 =
      ((‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪x, y⟫ : ℝ) : ℂ) * I := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  apply Complex.ext
  · simp only [Complex.re_sum, add_re, ofReal_re, mul_re, mul_im, I_re, I_im, mul_zero, ofReal_im,
      mul_one, sq, add_im, add_zero, zero_add, sub_self]
    rw [← Finset.sum_sub_distrib]
  · simp only [Complex.im_sum, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, ofReal_re,
      mul_one, zero_add, sq, add_re, add_zero, mul_re, sub_self]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp only [RCLike.re_to_real]
    ring

/-- `∑ |xⱼ + i yⱼ|² = |x|² + |y|²`. -/
theorem sum_norm_sq_ofReal_add_mul_I (x y : E n) :
    ∑ j, ‖(x j : ℂ) + (y j : ℂ) * I‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, normSq_add_mul_I]

variable (n) in
/-- The subset `W_0^{2n-1}` of `ℂ × ℝⁿ × ℝⁿ`, `zⱼ = xⱼ + i yⱼ`: `1 + z₁² + ⋯ + zₙ² = 0` and
`|z₀|² + |z₁|² + ⋯ + |zₙ|² = 2`. -/
def wZeroSet : Set (ℂ × (E n) × (E n)) :=
  {p | 1 + ∑ j, ((p.2.1 j : ℂ) + (p.2.2 j : ℂ) * I) ^ 2 = 0 ∧
    ‖p.1‖ ^ 2 + ∑ j, ‖(p.2.1 j : ℂ) + (p.2.2 j : ℂ) * I‖ ^ 2 = 2}

/-- **The equations of `W_0^{2n-1}` in real terms.** -/
theorem mem_wZeroSet_iff (z : ℂ) (x y : E n) :
    (z, x, y) ∈ wZeroSet n ↔ ⟪x, y⟫ = 0 ∧ ‖y‖ ^ 2 = 1 + ‖x‖ ^ 2 ∧ ‖z‖ ^ 2 + 2 * ‖x‖ ^ 2 = 1 := by
  change 1 + ∑ j, ((x j : ℂ) + (y j : ℂ) * I) ^ 2 = 0 ∧
    ‖z‖ ^ 2 + ∑ j, ‖(x j : ℂ) + (y j : ℂ) * I‖ ^ 2 = 2 ↔ _
  rw [sum_sq_ofReal_add_mul_I, sum_norm_sq_ofReal_add_mul_I]
  constructor
  · rintro ⟨h1, h2⟩
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, zero_re, add_im, one_im, ofReal_im, mul_im, zero_add, zero_im] at hre him
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Complex.ext ?_ ?_, by linarith⟩
    · simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, zero_re]
      linarith
    · simp only [add_im, one_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, zero_im, h1]

variable (n) in
/-- **The `O(n)`-space `W_0^{2n-1}`** (Bredon, Exercise V.4, p. 294), as triples
`(z₀, x, y) ∈ ℂ × ℝⁿ × ℝⁿ` with `zⱼ = xⱼ + i yⱼ`. -/
def WZero : Type := wZeroSet n

instance : TopologicalSpace (WZero n) := inferInstanceAs (TopologicalSpace (wZeroSet n))

instance : T2Space (WZero n) := inferInstanceAs (T2Space (wZeroSet n))

namespace WZero

/-- The underlying point of `ℂ × ℝⁿ × ℝⁿ`. -/
def val (p : WZero n) : ℂ × (E n) × (E n) := Subtype.val (p : wZeroSet n)

theorem val_injective : Function.Injective (val : WZero n → _) := Subtype.val_injective

theorem continuous_val : Continuous (val : WZero n → _) := continuous_subtype_val

theorem val_mem (p : WZero n) : p.val ∈ wZeroSet n := (p : wZeroSet n).2

/-- The coordinate `z₀`. -/
def z (p : WZero n) : ℂ := p.val.1

/-- The real parts `x` of `(z₁, …, zₙ)`. -/
def x (p : WZero n) : E n := p.val.2.1

/-- The imaginary parts `y` of `(z₁, …, zₙ)`. -/
def y (p : WZero n) : E n := p.val.2.2

theorem inner_x_y (p : WZero n) : ⟪p.x, p.y⟫ = 0 := ((mem_wZeroSet_iff _ _ _).1 p.val_mem).1

theorem norm_y_sq (p : WZero n) : ‖p.y‖ ^ 2 = 1 + ‖p.x‖ ^ 2 :=
  ((mem_wZeroSet_iff _ _ _).1 p.val_mem).2.1

theorem norm_z_sq (p : WZero n) : ‖p.z‖ ^ 2 + 2 * ‖p.x‖ ^ 2 = 1 :=
  ((mem_wZeroSet_iff _ _ _).1 p.val_mem).2.2

theorem norm_y_pos (p : WZero n) : 0 < ‖p.y‖ := by
  have : 0 < ‖p.y‖ ^ 2 := by rw [p.norm_y_sq]; positivity
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at this; norm_num at this

/-- The point `(z₀, x, y)` of `W_0^{2n-1}`. -/
def mk (z : ℂ) (x y : E n) (h : (z, x, y) ∈ wZeroSet n) : WZero n :=
  (⟨(z, x, y), h⟩ : wZeroSet n)

@[simp] theorem val_mk (z : ℂ) (x y : E n) (h : (z, x, y) ∈ wZeroSet n) :
    (mk z x y h).val = (z, x, y) :=
  rfl

theorem continuous_z : Continuous (z : WZero n → ℂ) := continuous_fst.comp continuous_val

theorem continuous_x : Continuous (x : WZero n → E n) :=
  continuous_fst.comp (continuous_snd.comp continuous_val)

theorem continuous_y : Continuous (y : WZero n → E n) :=
  continuous_snd.comp (continuous_snd.comp continuous_val)

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {z : Z → ℂ} {x y : Z → E n}
    (hz : Continuous z) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ w, (z w, x w, y w) ∈ wZeroSet n) : Continuous fun w => mk (z w) (x w) (y w) (h w) :=
  (hz.prodMk (hx.prodMk hy)).subtype_mk (p := fun q => q ∈ wZeroSet n) _

end WZero

/-- `O(n)` acts on `W_0^{2n-1}` through `ℂⁿ = ℝⁿ ⊕ i ℝⁿ`: `A(z₀, x, y) = (z₀, Ax, Ay)`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (WZero n) where
  smul A p := WZero.mk p.z (A • p.x) (A • p.y) ((mem_wZeroSet_iff _ _ _).2
    ⟨by rw [inner_orthogonalGroup_smul]; exact p.inner_x_y,
      by rw [norm_orthogonalGroup_smul, norm_orthogonalGroup_smul]; exact p.norm_y_sq,
      by rw [norm_orthogonalGroup_smul]; exact p.norm_z_sq⟩)
  one_smul p := WZero.val_injective (by
    change (p.z, (1 : orthogonalGroup (Fin n) ℝ) • p.x, (1 : orthogonalGroup (Fin n) ℝ) • p.y) =
      p.val
    rw [one_smul, one_smul]
    rfl)
  mul_smul A B p := WZero.val_injective (by
    change (p.z, (A * B) • p.x, (A * B) • p.y) = (p.z, A • B • p.x, A • B • p.y)
    rw [mul_smul, mul_smul])

namespace WZero

theorem smul_z (A : orthogonalGroup (Fin n) ℝ) (p : WZero n) : (A • p).z = p.z := rfl

theorem smul_x (A : orthogonalGroup (Fin n) ℝ) (p : WZero n) : (A • p).x = A • p.x := rfl

theorem smul_y (A : orthogonalGroup (Fin n) ℝ) (p : WZero n) : (A • p).y = A • p.y := rfl

/-- The unit vector `u = y/|y|`. -/
def u (p : WZero n) : E n := ‖p.y‖⁻¹ • p.y

theorem norm_u (p : WZero n) : ‖p.u‖ = 1 := by
  rw [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.norm_y_pos.ne']

theorem inner_x_u (p : WZero n) : ⟪p.x, p.u⟫ = 0 := by
  rw [u, real_inner_smul_right, p.inner_x_y, mul_zero]

theorem continuous_u : Continuous (u : WZero n → E n) :=
  ((continuous_norm.comp continuous_y).inv₀ fun p => p.norm_y_pos.ne').smul continuous_y

/-- The vector `(Im z₀) u + √2 x` of `ℝⁿ`. -/
def v (p : WZero n) : E n := p.z.im • p.u + √2 • p.x

theorem norm_v_sq (p : WZero n) : ‖p.v‖ ^ 2 = p.z.im ^ 2 + 2 * ‖p.x‖ ^ 2 := by
  rw [v, norm_sq_smul_add_smul, real_inner_comm, p.inner_x_u, p.norm_u,
    Real.sq_sqrt zero_le_two]
  ring

theorem re_sq_add_norm_v_sq (p : WZero n) : p.z.re ^ 2 + ‖p.v‖ ^ 2 = 1 := by
  rw [norm_v_sq, ← p.norm_z_sq, Complex.sq_norm, normSq_apply]
  ring

/-- **The map `W_0^{2n-1} → S^{n-1} × Sⁿ`**, `(z₀, x, y) ↦ (y/|y|, (Re z₀, (Im z₀) y/|y| + √2 x))`.
-/
def toSphereProd (p : WZero n) : SphereProd n :=
  SphereProd.mk p.u p.z.re p.v p.norm_u p.re_sq_add_norm_v_sq

theorem continuous_v : Continuous (v : WZero n → E n) := by
  have : Continuous fun p : WZero n => p.z.im • p.u + √2 • p.x :=
    ((Complex.continuous_im.comp continuous_z).smul continuous_u).add
      (continuous_x.const_smul √2)
  exact this

theorem continuous_toSphereProd : Continuous (toSphereProd (n := n)) := by
  have : Continuous fun p : WZero n => p.z.re := Complex.continuous_re.comp continuous_z
  exact SphereProd.continuous_mk continuous_u this continuous_v _ _

end WZero

/-! ### The inverse map -/

namespace SphereProd

/-- The coordinate `u ∈ S^{n-1}`. -/
def u (q : SphereProd n) : E n := q.val.1

/-- The coordinate `t` of `(t, v) ∈ Sⁿ ⊆ ℝ × ℝⁿ`. -/
def t (q : SphereProd n) : ℝ := q.val.2.1

/-- The coordinate `v` of `(t, v) ∈ Sⁿ ⊆ ℝ × ℝⁿ`. -/
def v (q : SphereProd n) : E n := q.val.2.2

theorem norm_u (q : SphereProd n) : ‖q.u‖ = 1 := q.val_mem.1

theorem t_sq_add (q : SphereProd n) : q.t ^ 2 + ‖q.v‖ ^ 2 = 1 := q.val_mem.2

/-- The real part `x = (v - ⟨v, u⟩ u)/√2`. -/
def wx (q : SphereProd n) : E n := (√2)⁻¹ • (q.v - ⟪q.v, q.u⟫ • q.u)

/-- The imaginary part `y = √(1 + |x|²) u`. -/
def wy (q : SphereProd n) : E n := √(1 + ‖q.wx‖ ^ 2) • q.u

/-- The coordinate `z₀ = t + i ⟨v, u⟩`. -/
def wz (q : SphereProd n) : ℂ := ⟨q.t, ⟪q.v, q.u⟫⟩

theorem inner_wx_u (q : SphereProd n) : ⟪q.wx, q.u⟫ = 0 := by
  rw [wx, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    q.norm_u]
  ring

theorem norm_wx_sq (q : SphereProd n) : 2 * ‖q.wx‖ ^ 2 = ‖q.v‖ ^ 2 - ⟪q.v, q.u⟫ ^ 2 := by
  rw [wx, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt zero_le_two, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, q.norm_u]
  field_simp
  ring

theorem wmem (q : SphereProd n) : (q.wz, q.wx, q.wy) ∈ wZeroSet n := by
  have h1 : 0 ≤ 1 + ‖q.wx‖ ^ 2 := by positivity
  refine (mem_wZeroSet_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [wy, real_inner_smul_right, inner_wx_u, mul_zero]
  · rw [wy, norm_smul, q.norm_u, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1]
  · rw [norm_wx_sq, wz, Complex.sq_norm, normSq_mk, ← q.t_sq_add]
    ring

/-- **The map `S^{n-1} × Sⁿ → W_0^{2n-1}`**,
`(u, (t, v)) ↦ (t + i⟨v, u⟩, x, √(1 + |x|²) u)` with `x = (v - ⟨v, u⟩ u)/√2`. -/
def toWZero (q : SphereProd n) : WZero n := WZero.mk q.wz q.wx q.wy q.wmem

theorem continuous_u : Continuous (u : SphereProd n → E n) :=
  continuous_fst.comp continuous_val

theorem continuous_t : Continuous (t : SphereProd n → ℝ) :=
  continuous_fst.comp (continuous_snd.comp continuous_val)

theorem continuous_v : Continuous (v : SphereProd n → E n) :=
  continuous_snd.comp (continuous_snd.comp continuous_val)

theorem continuous_toWZero : Continuous (toWZero (n := n)) := by
  have hi : Continuous fun q : SphereProd n => ⟪q.v, q.u⟫ := continuous_v.inner continuous_u
  have hx : Continuous (wx : SphereProd n → E n) := by
    have : Continuous fun q : SphereProd n => (√2)⁻¹ • (q.v - ⟪q.v, q.u⟫ • q.u) :=
      (continuous_v.sub (hi.smul continuous_u)).const_smul (√2)⁻¹
    exact this
  refine WZero.continuous_mk ?_ hx ?_ _
  · have : Continuous fun q : SphereProd n => Complex.equivRealProdCLM.symm (q.t, ⟪q.v, q.u⟫) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_t.prodMk hi)
    exact this
  · exact ((continuous_const.add ((continuous_norm.comp hx).pow 2)).sqrt).smul continuous_u

end SphereProd

namespace WZero

theorem toWZero_toSphereProd (p : WZero n) : p.toSphereProd.toWZero = p := by
  have hvu : ⟪p.v, p.u⟫ = p.z.im := by
    rw [v, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      p.norm_u, p.inner_x_u]
    ring
  have hx : p.toSphereProd.wx = p.x := by
    change (√2)⁻¹ • (p.v - ⟪p.v, p.u⟫ • p.u) = p.x
    rw [hvu, v, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine val_injective ?_
  change (p.toSphereProd.wz, p.toSphereProd.wx, p.toSphereProd.wy) = (p.z, p.x, p.y)
  refine Prod.ext ?_ (Prod.ext hx ?_)
  · exact Complex.ext rfl hvu
  · change √(1 + ‖p.toSphereProd.wx‖ ^ 2) • p.u = p.y
    rw [hx, ← p.norm_y_sq, Real.sqrt_sq (norm_nonneg _), u, smul_smul,
      mul_inv_cancel₀ p.norm_y_pos.ne', one_smul]

theorem toSphereProd_toWZero (q : SphereProd n) : q.toWZero.toSphereProd = q := by
  have hy : ‖q.toWZero.y‖ = √(1 + ‖q.wx‖ ^ 2) := by
    change ‖√(1 + ‖q.wx‖ ^ 2) • q.u‖ = _
    rw [norm_smul, q.norm_u, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : 0 < √(1 + ‖q.wx‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hu : q.toWZero.u = q.u := by
    change ‖q.toWZero.y‖⁻¹ • (√(1 + ‖q.wx‖ ^ 2) • q.u) = q.u
    rw [hy, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine SphereProd.val_injective ?_
  change (q.toWZero.u, q.toWZero.z.re, q.toWZero.z.im • q.toWZero.u + √2 • q.toWZero.x) =
    (q.u, q.t, q.v)
  rw [hu]
  change (q.u, q.t, ⟪q.v, q.u⟫ • q.u + √2 • ((√2)⁻¹ • (q.v - ⟪q.v, q.u⟫ • q.u))) = _
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel]

theorem toSphereProd_smul (A : orthogonalGroup (Fin n) ℝ) (p : WZero n) :
    (A • p).toSphereProd = A • p.toSphereProd := by
  have hu : (A • p).u = A • p.u := by
    change ‖A • p.y‖⁻¹ • (A • p.y) = A • (‖p.y‖⁻¹ • p.y)
    rw [norm_orthogonalGroup_smul, smul_comm]
  refine SphereProd.val_injective ?_
  change ((A • p).u, (A • p).z.re, (A • p).z.im • (A • p).u + √2 • (A • p).x) =
    (A • p.u, p.z.re, A • (p.z.im • p.u + √2 • p.x))
  rw [hu, smul_add, smul_comm A p.z.im, smul_comm A √2]
  rfl

/-- **`W_0^{2n-1} ≈ S^{n-1} × Sⁿ` as `O(n)`-spaces** (Bredon, Exercise V.4, p. 294), `O(n)`
acting diagonally on `S^{n-1} × Sⁿ`. -/
def sphereProdEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (WZero n) (SphereProd n) where
  toFun := toSphereProd
  invFun := SphereProd.toWZero
  left_inv := toWZero_toSphereProd
  right_inv := toSphereProd_toWZero
  continuous_toFun := continuous_toSphereProd
  continuous_invFun := SphereProd.continuous_toWZero
  map_smul' := toSphereProd_smul

/-- **`W_0^{2n-1} ≈ Σ_0^{2n-1}` as `O(n)`-spaces** (Bredon, Exercise V.4, p. 294). -/
def sigmaSpaceEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (WZero n) (SigmaSpace n 0) :=
  sphereProdEquiv.trans SigmaSpace.zeroEquiv.symm

end WZero

end TopComb
