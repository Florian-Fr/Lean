module

public import TopComb.IdealBoundary.EuclideanSpaces
public import TopComb.IdealBoundary.OrthogonalCurves
public import TopComb.IdealBoundary.DiscModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 5, Section 3: horocycles and Busemann functions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.3, pp. 170, 171. A
parametrized line of the upper half-plane `ℍ` is `geodesicLine g`, `g : PSL(2, ℝ)`, and `lineRay g`
is its half `t ≥ 0`; `velocity g t` is its velocity as a vector in `ℂ`. Lines are asymptotic if and
only if their end points `g • ∞` agree. The library function `busemann γ` is the limit of
`d(p, γ t) - t`.
-/

@[expose] public section

open Set Filter Metric TauCeti TauCeti.UpperHalfPlane TopComb.HadamardSpaces
  TopComb.HyperbolicPlane TopComb.IdealBoundary TopComb.LengthSpaces TopComb.MetricConvergence
  Topology
open scoped NNReal UpperHalfPlane MatrixGroups OnePoint RealInnerProductSpace

noncomputable section

namespace MetricGeometry

/-! ### Horocycles -/

/-- **Definition 5.3.24** (p. 170): a **horocycle** centered at the point at infinity of the line
`geodesicLine g` is a differentiable curve in the hyperbolic plane that meets every line asymptotic
to `geodesicLine g` and is orthogonal to this line at each common point. The hyperbolic inner
product in the tangent space at `z` is the Euclidean one divided by `(Im z)²`, so it has the same
right angles. -/
def IsHorocycle (g : PSL(2, ℝ)) (c : ℝ → ℍ) : Prop :=
  Differentiable ℝ (fun s ↦ (c s : ℂ)) ∧
    ∀ h : PSL(2, ℝ), h • (∞ : OnePoint ℝ) = g • ∞ →
      (∃ s t, geodesicLine h t = c s) ∧
        ∀ s t, geodesicLine h t = c s → ⟪velocity h t, deriv (fun s ↦ (c s : ℂ)) s⟫ = 0

/-- Horocycles are the parametrizations of the level sets of Busemann functions. -/
theorem isHorocycle_iff {g : PSL(2, ℝ)} {c : ℝ → ℍ} (hc : Differentiable ℝ fun s ↦ (c s : ℂ)) :
    IsHorocycle g c ↔ ∃ r, range c = horosphere (lineRay g) r := by
  rw [← orthogonal_and_meets_iff_exists_range_eq (fun s ↦ (hc s).hasDerivAt) g]
  simp only [IsHorocycle, hc, true_and, Complex.inner, mul_comm]

theorem isHorocycle_horocycle (g : PSL(2, ℝ)) (r : ℝ) : IsHorocycle g (horocycle g r) :=
  (isHorocycle_iff fun s ↦ (hasDerivAt_horocycle g r s).differentiableAt).2
    ⟨r, range_horocycle g r⟩

private theorem exists_isHorocycle_iff {S : Set ℍ} :
    (∃ g c, IsHorocycle g c ∧ S = range c) ↔
      ∃ (γ : ℝ≥0 → ℍ) (r : ℝ), Isometry γ ∧ S = horosphere γ r := by
  constructor
  · rintro ⟨g, c, hc, rfl⟩
    obtain ⟨r, hr⟩ := (isHorocycle_iff hc.1).1 hc
    exact ⟨lineRay g, r, isometry_lineRay g, hr⟩
  · rintro ⟨γ, r, hγ, rfl⟩
    obtain ⟨g, rfl⟩ := exists_eq_lineRay hγ
    exact ⟨g, horocycle g r, isHorocycle_horocycle g r, (range_horocycle g r).symm⟩

/-- **Exercise 5.3.25** (p. 170), half-plane model: the horocycles are the horizontal lines and the
circles that are tangent to the `x`-axis (without the point of tangency). -/
theorem exercise_5_3_25_halfPlane {S : Set ℍ} :
    (∃ g c, IsHorocycle g c ∧ S = range c) ↔ (∃ y : ℝ, 0 < y ∧ S = {z | z.im = y}) ∨
      ∃ a R : ℝ, 0 < R ∧ S = {z : ℍ | dist (z : ℂ) (a + R * Complex.I) = R} :=
  exists_isHorocycle_iff.trans horosphere_iff

/-- **Exercise 5.3.25** (p. 170), disc model: the horocycles are the circles in the closed unit disc
that are tangent to the unit circle (without the point of tangency). Such a circle has the centre
`(1 - s) u` and the radius `s`, where `u` is the point of tangency and `0 < s < 1`. -/
theorem exercise_5_3_25_disc {S : Set (ScaledSpace 2 PoincareDisc)} :
    (∃ g c, IsHorocycle g c ∧ S = inversionIsometryEquiv '' range c) ↔
      ∃ (u : ℂ) (s : ℝ), ‖u‖ = 1 ∧ 0 < s ∧ s < 1 ∧
        S = {z | dist (discCoe z) ((1 - s : ℝ) * u) = s} := by
  have himage {γ : ℝ≥0 → ℍ} (r : ℝ) : inversionIsometryEquiv '' horosphere γ r =
      horosphere (inversionIsometryEquiv ∘ γ) r := by
    ext z
    obtain ⟨p, rfl⟩ := inversionIsometryEquiv.surjective z
    rw [inversionIsometryEquiv.injective.mem_set_image, mem_horosphere, mem_horosphere,
      busemann_comp_isometry inversionIsometryEquiv.isometry]
  rw [← horosphere_iff_disc]
  constructor
  · rintro ⟨g, c, hc, rfl⟩
    obtain ⟨γ, r, hγ, h⟩ := exists_isHorocycle_iff.1 ⟨g, c, hc, rfl⟩
    exact ⟨_, r, inversionIsometryEquiv.isometry.comp hγ, by rw [h, himage]⟩
  · rintro ⟨γ, r, hγ, rfl⟩
    obtain ⟨g, c, hc, h⟩ := exists_isHorocycle_iff.2 ⟨inversionIsometryEquiv.symm ∘ γ, r,
      inversionIsometryEquiv.symm.isometry.comp hγ, rfl⟩
    refine ⟨g, c, hc, ?_⟩
    rw [← h, himage, ← Function.comp_assoc, inversionIsometryEquiv.self_comp_symm,
      Function.id_comp]

/-! ### Busemann functions -/

/-- **Exercise 5.3.26** (p. 170), in every metric space: for a line `γ` the expression
`d(p, γ t) - t` is monotone decreasing in `t`, and its limit for `t → ∞` exists. It is the Busemann
function `B_γ`. -/
theorem exercise_5_3_26 {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : Isometry γ) (p : X) :
    Antitone (fun t ↦ dist p (γ t) - t) ∧
      Tendsto (fun t ↦ dist p (γ t) - t) atTop (𝓝 (busemann (fun t : ℝ≥0 ↦ γ t) p)) := by
  refine ⟨fun s t hst ↦ ?_, tendsto_busemann_real (hγ.comp NNReal.isometry_coe) p⟩
  have h1 := dist_triangle p (γ s) (γ t)
  rw [hγ.dist_eq s t, dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h1
  change dist p (γ t) - t ≤ dist p (γ s) - s
  linarith

/-- The level sets of the functions `d(p, γ t) - t` (p. 170) are circles with the centre `γ t`; for
`τ ≤ t` the circle at the level `-τ` passes through `γ τ`. -/
theorem statement_level_curves {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : Isometry γ)
    {τ t : ℝ} (h : τ ≤ t) : {p | dist p (γ t) - t = -τ} = sphere (γ t) (t - τ) ∧
      γ τ ∈ sphere (γ t) (t - τ) := by
  constructor
  · ext p
    rw [mem_ofPred_eq, mem_sphere]
    constructor <;> intro h <;> linarith
  · rw [mem_sphere, hγ.dist_eq, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]

/-- **Exercise 5.3.27** (p. 170): the level sets of the Busemann function of a line are horocycles
centered at the point at infinity of this line. The horocycle through `γ τ` is the level set for the
value `-τ`. -/
theorem exercise_5_3_27 (g : PSL(2, ℝ)) (τ : ℝ) :
    (∃ c, IsHorocycle g c ∧ range c = {p | busemann (lineRay g) p = τ}) ∧
      busemann (lineRay g) (geodesicLine g τ) = -τ :=
  ⟨⟨horocycle g τ, isHorocycle_horocycle g τ, range_horocycle g τ⟩,
    busemann_lineRay_geodesicLine g τ⟩

/-- The Busemann function of the vertical line `t ↦ i exp t` is `-ln y`. -/
theorem exercise_5_3_27_formula (z : ℍ) :
    Tendsto (fun t ↦ dist z (geodesicLine 1 t) - t) atTop (𝓝 (-Real.log z.im)) := by
  rw [← busemann_lineRay_one]
  exact tendsto_busemann_real (isometry_lineRay 1) z

/-- **Exercise 5.3.28** (p. 170): the horoball of the points with `B_γ < -τ` is the union of the
open balls with the centres `γ t` and the radii `t - τ` for `t ≥ τ`, and the closed horoball of the
points with `B_γ ≤ -τ` is the closure of this union. -/
theorem exercise_5_3_28 (g : PSL(2, ℝ)) (τ : ℝ) :
    {p | busemann (lineRay g) p < -τ} = ⋃ t ≥ τ, ball (geodesicLine g t) (t - τ) ∧
      {p | busemann (lineRay g) p ≤ -τ} =
        closure (⋃ t ≥ τ, ball (geodesicLine g t) (t - τ)) := by
  rw [iUnion_ball_geodesicLine, closure_openHoroball (isometry_lineRay g)]
  exact ⟨rfl, rfl⟩

/-- With closed balls in Exercise 5.3.28 the union consists of the open horoball and the point
`γ τ`; so it is not the closed horoball. -/
theorem exercise_5_3_28_closedBall (g : PSL(2, ℝ)) (τ : ℝ) :
    ⋃ t ≥ τ, closedBall (geodesicLine g t) (t - τ) =
        insert (geodesicLine g τ) {p | busemann (lineRay g) p < -τ} ∧
      ⋃ t ≥ τ, closedBall (geodesicLine g t) (t - τ) ≠ {p | busemann (lineRay g) p ≤ -τ} := by
  refine ⟨iUnion_closedBall_geodesicLine g τ, fun h ↦ ?_⟩
  -- two different points of the horocycle
  have hmem (s : ℝ) : horocycle g (-τ) s = geodesicLine g τ := by
    have h1 : busemann (lineRay g) (horocycle g (-τ) s) = -τ :=
      mem_horosphere.1 (range_horocycle g (-τ) ▸ mem_range_self s)
    have h2 : horocycle g (-τ) s ∈ {p | busemann (lineRay g) p ≤ -τ} := h1.le
    rw [← h, iUnion_closedBall_geodesicLine] at h2
    exact h2.resolve_right fun h3 ↦ (mem_openHoroball.1 h3).ne h1
  have h3 := (hmem 0).trans (hmem 1).symm
  rw [horocycle, horocycle, smul_left_cancel_iff] at h3
  simpa using congrArg UpperHalfPlane.re h3

/-- **Exercise 5.3.29** (p. 170): in the Euclidean plane, and in every real inner product space, the
Busemann function of the line `x + t v`, `‖v‖ = 1`, is `p ↦ -⟪p - x, v⟫`. So horoballs are
half-planes orthogonal to the line, and horospheres are lines orthogonal to it. -/
theorem exercise_5_3_29 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) {v : E}
    (hv : ‖v‖ = 1) (τ : ℝ) :
    (∀ p, Tendsto (fun t : ℝ ↦ dist p (x + t • v) - t) atTop (𝓝 (-⟪p - x, v⟫))) ∧
      horoball (fun t : ℝ≥0 ↦ x + (t : ℝ) • v) (-τ) = {p | τ ≤ ⟪p - x, v⟫} ∧
      horosphere (fun t : ℝ≥0 ↦ x + (t : ℝ) • v) (-τ) = {p | ⟪p - x, v⟫ = τ} := by
  refine ⟨fun p ↦ ?_, by simpa using horoball_add_smul x hv (-τ),
    by simpa using horosphere_add_smul x hv (-τ)⟩
  rw [← busemann_add_smul x hv]
  exact tendsto_busemann_real (γ := fun t : ℝ ↦ x + t • v) (isometry_add_smul x hv) p

/-! ### Normal coordinates -/

/-- The point of the upper half-plane with the Cartesian coordinates `x` and `y = exp y₁`. -/
def ofNormalCoordinates (x y₁ : ℝ) : ℍ := .mk ⟨x, Real.exp y₁⟩ (Real.exp_pos y₁)

/-- **Exercise 5.3.30** (p. 171): with `y₁ = ln y` the pairs `(x, y₁) ∈ ℝ²` are coordinates of the
upper half-plane. The lines `x = const` are geodesics with the arc length `y₁`, the lines
`y₁ = const` are the horocycles orthogonal to them, and the metric has the coefficients
`dy₁² + exp (-2 y₁) dx²`. -/
theorem exercise_5_3_30 :
    (∀ z : ℍ, ofNormalCoordinates z.re (Real.log z.im) = z) ∧
    (∀ x y₁ : ℝ, (ofNormalCoordinates x y₁).re = x ∧
      Real.log (ofNormalCoordinates x y₁).im = y₁) ∧
    (∀ x y₁ y₂ : ℝ, dist (ofNormalCoordinates x y₁) (ofNormalCoordinates x y₂) = |y₁ - y₂|) ∧
    (∀ y₁ : ℝ, IsHorocycle 1 fun x ↦ ofNormalCoordinates x y₁) ∧
    ∀ (x y₁ : ℝ → ℝ) (x' y₁' t : ℝ), HasDerivAt x x' t → HasDerivAt y₁ y₁' t →
      (‖deriv (fun s ↦ (ofNormalCoordinates (x s) (y₁ s) : ℂ)) t‖ /
        (ofNormalCoordinates (x t) (y₁ t)).im) ^ 2 = y₁' ^ 2 + Real.exp (-2 * y₁ t) * x' ^ 2 := by
  refine ⟨fun z ↦ UpperHalfPlane.ext_re_im rfl (Real.exp_log z.im_pos),
    fun x y₁ ↦ ⟨rfl, Real.log_exp y₁⟩, fun x y₁ y₂ ↦ ?_, fun y₁ ↦ ?_, ?_⟩
  · rw [UpperHalfPlane.dist_of_re_eq (show (ofNormalCoordinates x y₁).re =
      (ofNormalCoordinates x y₂).re from rfl)]
    change dist (Real.log (Real.exp y₁)) (Real.log (Real.exp y₂)) = _
    rw [Real.log_exp, Real.log_exp, Real.dist_eq]
  · have h := isHorocycle_horocycle 1 (-y₁)
    have h1 : horocycle 1 (-y₁) = fun x ↦ ofNormalCoordinates x y₁ := by
      funext x
      rw [horocycle, one_smul]
      exact UpperHalfPlane.ext_re_im rfl (congrArg Real.exp (neg_neg y₁))
    rwa [h1] at h
  · intro x y₁ x' y₁' t hx hy
    have h1 : (fun s ↦ (ofNormalCoordinates (x s) (y₁ s) : ℂ)) =
        fun s ↦ (x s : ℂ) + (Real.exp (y₁ s) : ℂ) * Complex.I :=
      funext fun s ↦ Complex.mk_eq_add_mul_I _ _
    have h2 : HasDerivAt (fun s ↦ (x s : ℂ) + (Real.exp (y₁ s) : ℂ) * Complex.I)
        ((x' : ℂ) + (Real.exp (y₁ t) * y₁' : ℝ) * Complex.I) t :=
      hx.ofReal_comp.add (hy.exp.ofReal_comp.mul_const _)
    rw [h1, h2.deriv, div_pow, ← Complex.mk_eq_add_mul_I, Complex.sq_norm, Complex.normSq_mk]
    change (x' * x' + Real.exp (y₁ t) * y₁' * (Real.exp (y₁ t) * y₁')) / Real.exp (y₁ t) ^ 2 = _
    have h3 : Real.exp (-2 * y₁ t) = (Real.exp (y₁ t) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [h3]
    field_simp
    ring

end MetricGeometry
