module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
public import TopComb.HyperbolicPlane.Trigonometry
public import TopComb.IdealBoundary.DiscModel
public import TopComb.IdealBoundary.HyperbolicHorocycles
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# The ideal boundary of the upper half-plane

* `onePointHomeomorph`: **the ideal boundary of `ℍ` is homeomorphic to `ℝ ∪ {∞}`**; the class of the
  ray `lineRay g` corresponds to its end point `g • ∞`, and the homeomorphism commutes with the
  actions of `PSL(2, ℝ)` (`onePointHomeomorph_smul`).
* `tendsto_ideal_iff_coe`: points `zᵢ` of `ℍ` converge to the point at infinity that belongs to
  the real number `a` if and only if `zᵢ → a` in `ℂ`; `tendsto_ideal_iff_norm`: they converge to the
  point that belongs to `∞` if and only if `|zᵢ| → ∞`.
* `tendsto_ideal_iff_interiorAngle`: **the points `zᵢ` converge to the end point of a ray that
  starts at `p` if and only if their distances to `p` tend to infinity and the angles at `p`
  between the ray and the segments from `p` to `zᵢ` tend to `0`.**

Compare Section 5.3.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.HyperbolicPlane
  TopComb.MetricConvergence Topology TauCeti.UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open scoped NNReal UpperHalfPlane MatrixGroups OnePoint

namespace TopComb.IdealBoundary

/-! ### The line with a point at infinity -/

/-- The point at infinity of the half-plane that belongs to a point of `ℝ ∪ {∞}`. -/
noncomputable def ofOnePoint : OnePoint ℝ → IdealBoundary ℍ
  | ∞ => rayEnd (isometry_lineRay 1)
  | (a : ℝ) => rayEnd (isometry_lineRay (upperRightHom a * pslS))

theorem rayEnd_lineRay_eq_iff {g h : PSL(2, ℝ)} :
    rayEnd (isometry_lineRay g) = rayEnd (isometry_lineRay h) ↔ g • (∞ : OnePoint ℝ) = h • ∞ := by
  rw [rayEnd_eq_iff, atBoundedDist_lineRay_iff]

theorem ofOnePoint_infty : ofOnePoint ∞ = rayEnd (isometry_lineRay 1) := rfl

theorem ofOnePoint_coe (a : ℝ) :
    ofOnePoint a = rayEnd (isometry_lineRay (upperRightHom a * pslS)) := rfl

/-- The class of the ray `lineRay g` belongs to its end point. -/
theorem ofOnePoint_smul_infty (g : PSL(2, ℝ)) :
    ofOnePoint (g • ∞) = rayEnd (isometry_lineRay g) := by
  rcases h : g • (∞ : OnePoint ℝ) with _ | a
  · exact rayEnd_lineRay_eq_iff.2 (by rw [one_smul, h]; rfl)
  · exact rayEnd_lineRay_eq_iff.2 (by rw [upperRightHom_mul_pslS_smul_infty, h]; rfl)

theorem exists_smul_infty_eq (x : OnePoint ℝ) : ∃ g : PSL(2, ℝ), g • (∞ : OnePoint ℝ) = x := by
  rcases x with _ | a
  · exact ⟨1, one_smul _ _⟩
  · exact ⟨_, upperRightHom_mul_pslS_smul_infty a⟩

theorem smul_rayEnd_lineRay (g h : PSL(2, ℝ)) :
    g • rayEnd (isometry_lineRay h) = rayEnd (isometry_lineRay (g * h)) := by
  rw [smul_rayEnd]
  congr 1
  exact funext fun t => smul_lineRay g h t

/-- The correspondence commutes with the action of `PSL(2, ℝ)`. -/
theorem ofOnePoint_smul (g : PSL(2, ℝ)) (x : OnePoint ℝ) :
    ofOnePoint (g • x) = g • ofOnePoint x := by
  obtain ⟨h, rfl⟩ := exists_smul_infty_eq x
  rw [← mul_smul, ofOnePoint_smul_infty, ofOnePoint_smul_infty, smul_rayEnd_lineRay]

theorem ofOnePoint_injective : Function.Injective ofOnePoint := by
  intro x y h
  obtain ⟨g, rfl⟩ := exists_smul_infty_eq x
  obtain ⟨k, rfl⟩ := exists_smul_infty_eq y
  rwa [ofOnePoint_smul_infty, ofOnePoint_smul_infty, rayEnd_lineRay_eq_iff] at h

theorem ofOnePoint_surjective : Function.Surjective ofOnePoint := by
  intro ξ
  obtain ⟨g, hg⟩ := exists_eq_lineRay (isometry_idealRay (_root_.UpperHalfPlane.I) ξ)
  refine ⟨g • ∞, ?_⟩
  rw [ofOnePoint_smul_infty, ← rayEnd_idealRay _root_.UpperHalfPlane.I ξ]
  congr 1
  exact hg.symm

theorem continuous_ofOnePoint : Continuous ofOnePoint := by
  have h1 : Continuous fun a : ℝ => ofOnePoint a := by
    have h2 : (fun a : ℝ => ofOnePoint a) = fun a : ℝ => upperRightHom a • ofOnePoint (0 : ℝ) := by
      funext a
      rw [← ofOnePoint_smul, upperRightHom_smul_coe, zero_add]
    rw [h2]
    have h3 : Continuous fun a : ℝ => (upperRightHom a : PSL(2, ℝ)) := continuous_upperRightHom
    exact h3.smul (continuous_const (y := ofOnePoint (0 : ℝ)))
  have h3 (a : ℝ) : ContinuousAt ofOnePoint a := OnePoint.continuousAt_coe.2 h1.continuousAt
  -- the motion `z ↦ -1 / z` exchanges `0` and `∞`
  have h4 : ofOnePoint = fun x => pslS • ofOnePoint (pslS • x) := by
    funext x
    rw [← ofOnePoint_smul, ← mul_smul]
    nth_rw 2 [← pslS_inv]
    rw [mul_inv_cancel, one_smul]
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases x with _ | a
  · rw [h4]
    have h5 : ContinuousAt ofOnePoint (pslS • (∞ : OnePoint ℝ)) := by
      rw [pslS_smul_infty]
      exact h3 0
    exact (ContinuousAt.comp (f := fun x : OnePoint ℝ => pslS • x) h5
      (continuous_const_smul pslS).continuousAt).const_smul pslS
  · exact h3 a

/-- **The ideal boundary of the upper half-plane is homeomorphic to the line with a point at
infinity.** -/
noncomputable def onePointHomeomorph : OnePoint ℝ ≃ₜ IdealBoundary ℍ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ofOnePoint ⟨ofOnePoint_injective, ofOnePoint_surjective⟩)
    continuous_ofOnePoint

@[simp] theorem onePointHomeomorph_apply (x : OnePoint ℝ) :
    onePointHomeomorph x = ofOnePoint x := rfl

theorem onePointHomeomorph_smul (g : PSL(2, ℝ)) (x : OnePoint ℝ) :
    onePointHomeomorph (g • x) = g • onePointHomeomorph x := ofOnePoint_smul g x

/-! ### Convergence to points at infinity -/

private theorem coe_ne (z : ℍ) : (z : ℂ) ≠ -Complex.I := fun h => by
  have h1 := congrArg Complex.im h
  rw [_root_.UpperHalfPlane.coe_im, Complex.neg_im, Complex.I_im] at h1
  linarith [z.im_pos]

/-- The point of the unit circle that belongs to the end point of a ray of the half-plane. -/
private theorem tendsto_inversion_iff {ι : Type*} {l : Filter ι} {z : ι → ℍ} (ξ : IdealBoundary ℍ) :
    Tendsto (fun i => Bordification.point (z i)) l (𝓝 (.ideal ξ)) ↔
      Tendsto (fun i => EuclideanGeometry.inversion (-Complex.I) √2 (z i : ℂ)) l
        (𝓝 (discEnd (idealBoundaryCongr inversionIsometryEquiv ξ))) := by
  rw [(Bordification.congr inversionIsometryEquiv).isEmbedding.tendsto_nhds_iff]
  have h := tendsto_ideal_iff_discCoe (l := l) (z := fun i => inversionIsometryEquiv (z i))
    (ξ := idealBoundaryCongr inversionIsometryEquiv ξ)
  simp only [discCoe_inversionIsometryEquiv] at h
  exact h

private theorem continuousAt_inversion {w : ℂ} (hw : w ≠ -Complex.I) :
    ContinuousAt (EuclideanGeometry.inversion (-Complex.I) √2) w :=
  (contDiffAt_const.inversion contDiffAt_const (contDiffAt_id (n := 0)) hw).continuousAt

private theorem coe_lineRay_real (a : ℝ) (t : ℝ≥0) :
    (lineRay (upperRightHom a * pslS) t : ℂ) = a + Real.exp (-t) * Complex.I := by
  rw [lineRay, geodesicLine_mul_pslS, ← mul_one (upperRightHom a), ← smul_geodesicLine,
    upperRightHom_smul, _root_.UpperHalfPlane.coe_vadd, coe_geodesicLine_one]

private theorem real_ne (a : ℝ) : (a : ℂ) ≠ -Complex.I := fun h => by
  have h1 := congrArg Complex.im h
  simp at h1

private theorem discEnd_real (a : ℝ) :
    discEnd (idealBoundaryCongr inversionIsometryEquiv (ofOnePoint a)) =
      EuclideanGeometry.inversion (-Complex.I) √2 a := by
  have h1 := (tendsto_inversion_iff _).1
    (Bordification.tendsto_point_ray (isometry_lineRay (upperRightHom a * pslS)))
  refine tendsto_nhds_unique h1 ((continuousAt_inversion (real_ne a)).tendsto.comp ?_)
  simp only [coe_lineRay_real]
  have h2 : Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I
  simpa using h3.const_add (a : ℂ)

/-- **Convergence to a real point**: points of the half-plane converge to the point at infinity that
belongs to `a : ℝ` if and only if they converge to `a` in the complex plane. -/
theorem tendsto_ideal_iff_coe {ι : Type*} {l : Filter ι} {z : ι → ℍ} (a : ℝ) :
    Tendsto (fun i => Bordification.point (z i)) l (𝓝 (.ideal (ofOnePoint a))) ↔
      Tendsto (fun i => (z i : ℂ)) l (𝓝 a) := by
  have hR : √2 ≠ 0 := by positivity
  rw [tendsto_inversion_iff, discEnd_real]
  refine ⟨fun h => ?_, fun h => (continuousAt_inversion (real_ne a)).tendsto.comp h⟩
  have h1 : EuclideanGeometry.inversion (-Complex.I) √2 (a : ℂ) ≠ -Complex.I := fun h2 =>
    real_ne a ((EuclideanGeometry.inversion_eq_center hR).1 h2)
  have h3 := (continuousAt_inversion h1).tendsto.comp h
  simpa only [Function.comp_def, EuclideanGeometry.inversion_inversion _ hR] using h3

private theorem dist_inversion (z : ℍ) :
    dist (EuclideanGeometry.inversion (-Complex.I) √2 (z : ℂ)) (-Complex.I) =
      2 / dist (z : ℂ) (-Complex.I) := by
  rw [EuclideanGeometry.dist_inversion_center, Real.sq_sqrt zero_le_two]

private theorem tendsto_center_iff {ι : Type*} {l : Filter ι} {z : ι → ℍ} :
    Tendsto (fun i => EuclideanGeometry.inversion (-Complex.I) √2 (z i : ℂ)) l
        (𝓝 (-Complex.I)) ↔ Tendsto (fun i => ‖(z i : ℂ)‖) l atTop := by
  have h1 : Tendsto (fun i => ‖(z i : ℂ)‖) l atTop ↔
      Tendsto (fun i => dist (z i : ℂ) (-Complex.I)) l atTop := by
    have h2 (i : ι) : ‖(z i : ℂ)‖ ≤ dist (z i : ℂ) (-Complex.I) + 1 := by
      simpa using dist_triangle (z i : ℂ) (-Complex.I) 0
    have h3 (i : ι) : dist (z i : ℂ) (-Complex.I) ≤ ‖(z i : ℂ)‖ + 1 := by
      simpa using dist_triangle (z i : ℂ) 0 (-Complex.I)
    constructor <;> intro h
    · refine (tendsto_atTop_add_const_right l (-1) (tendsto_atTop_mono h2 h)).congr fun i => ?_
      ring
    · refine (tendsto_atTop_add_const_right l (-1) (tendsto_atTop_mono h3 h)).congr fun i => ?_
      ring
  rw [h1, tendsto_iff_dist_tendsto_zero]
  simp only [dist_inversion]
  constructor <;> intro h
  · have h4 : Tendsto (fun i => 2 / dist (z i : ℂ) (-Complex.I)) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun i => div_pos two_pos (dist_pos.2 (coe_ne _))⟩
    have h5 := h4.inv_tendsto_nhdsGT_zero.const_mul_atTop two_pos
    refine h5.congr fun i => ?_
    rw [Pi.inv_apply, inv_div, mul_div_cancel₀ _ two_ne_zero]
  · exact h.const_div_atTop 2

/-- **Convergence to the point `∞`**: points of the half-plane converge to the point at infinity
that belongs to `∞` if and only if their absolute values tend to infinity. -/
theorem tendsto_ideal_iff_norm {ι : Type*} {l : Filter ι} {z : ι → ℍ} :
    Tendsto (fun i => Bordification.point (z i)) l (𝓝 (.ideal (ofOnePoint ∞))) ↔
      Tendsto (fun i => ‖(z i : ℂ)‖) l atTop := by
  have h1 : discEnd (idealBoundaryCongr inversionIsometryEquiv (ofOnePoint ∞)) = -Complex.I := by
    have h2 := (tendsto_inversion_iff _).1
      (Bordification.tendsto_point_ray (isometry_lineRay 1))
    refine tendsto_nhds_unique h2 (tendsto_center_iff.2 ?_)
    have h3 (t : ℝ≥0) : ‖(lineRay 1 t : ℂ)‖ = Real.exp t := by
      rw [lineRay, coe_geodesicLine_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.abs_exp]
    simp only [h3]
    exact Real.tendsto_exp_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  rw [tendsto_inversion_iff, h1, tendsto_center_iff]

/-! ### Convergence in terms of distances and angles -/

private theorem stoppedGeodesic_geodesicBetween (p z : ℍ) {t : ℝ≥0} (ht : t ≤ dist p z) :
    stoppedGeodesic p z t = geodesicLine (geodesicBetween p z) t := by
  have h0 := geodesicLine_geodesicBetween_zero p z
  have h1 := geodesicLine_geodesicBetween_dist p z
  refine (eq_stoppedGeodesic ?_ ?_).symm
  · nth_rw 1 [← h0]
    rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg t.coe_nonneg]
  · nth_rw 1 [← h1]
    rw [(isometry_geodesicLine _).dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht),
      dist_comm z]

/-- **Convergence to a point at infinity in terms of polar coordinates**: the points `zᵢ` converge
to the end point of the ray `lineRay g` if and only if their distances to the starting point `p` of
the ray tend to infinity and the angles at `p` between the ray and the segments from `p` to `zᵢ`
tend to `0`. -/
theorem tendsto_ideal_iff_interiorAngle {ι : Type*} {l : Filter ι} {z : ι → ℍ} (g : PSL(2, ℝ)) :
    Tendsto (fun i => Bordification.point (z i)) l (𝓝 (.ideal (rayEnd (isometry_lineRay g)))) ↔
      Tendsto (fun i => dist (lineRay g 0) (z i)) l atTop ∧
        Tendsto (fun i => geodesicAngle g (geodesicBetween (lineRay g 0) (z i))) l (𝓝 0) := by
  set p := lineRay g 0 with hp
  have h0 (i : ι) : geodesicLine g 0 = geodesicLine (geodesicBetween p (z i)) 0 := by
    rw [geodesicLine_geodesicBetween_zero, hp, lineRay, NNReal.coe_zero]
  have key (t : ℝ≥0) (i : ι) (ht : t ≤ dist p (z i)) :
      Real.cosh (dist (Bordification.geodesicTo p (.point (z i)) t) (lineRay g t)) =
        Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t *
          Real.cos (geodesicAngle g (geodesicBetween p (z i))) := by
    rw [Bordification.geodesicTo_point, stoppedGeodesic_geodesicBetween p (z i) ht, dist_comm]
    exact cosh_dist_geodesicLine (h0 i) t t
  have hray : idealRay p (rayEnd (isometry_lineRay g)) = lineRay g :=
    idealRay_rayEnd (isometry_lineRay g)
  rw [Bordification.tendsto_ideal_iff p, hray]
  constructor
  · intro h
    have hd : Tendsto (fun i => dist p (z i)) l atTop := by
      refine tendsto_atTop.2 fun b => ?_
      set t : ℝ≥0 := b.toNNReal + 1
      have h1 := (tendsto_const_nhds (x := p)).dist (h t)
      have h2 : dist p (lineRay g t) = t := by
        rw [hp, dist_ray_eq (isometry_lineRay g) zero_le, NNReal.coe_zero, sub_zero]
      rw [h2] at h1
      have h3 : b < t := by
        rw [NNReal.coe_add, NNReal.coe_one]
        linarith [Real.le_coe_toNNReal b]
      filter_upwards [h1.eventually_const_lt h3] with i hi
      rw [Bordification.geodesicTo_point, dist_left_stoppedGeodesic] at hi
      exact (hi.trans_le (min_le_right _ _)).le
    refine ⟨hd, ?_⟩
    -- the law of cosines for the time `1`
    have h1 : Tendsto (fun i => Real.cosh
        (dist (Bordification.geodesicTo p (.point (z i)) 1) (lineRay g 1))) l (𝓝 1) := by
      have h2 := ((Real.continuous_cosh.tendsto _).comp (tendsto_iff_dist_tendsto_zero.1 (h 1)))
      rwa [Real.cosh_zero] at h2
    have hs : Real.sinh 1 * Real.sinh 1 ≠ 0 :=
      (mul_pos (Real.sinh_pos_iff.2 one_pos) (Real.sinh_pos_iff.2 one_pos)).ne'
    have h2 : Tendsto (fun i => Real.cos (geodesicAngle g (geodesicBetween p (z i)))) l (𝓝 1) := by
      have h3 := (h1.const_sub (Real.cosh 1 * Real.cosh 1)).div_const (Real.sinh 1 * Real.sinh 1)
      have h4 : (Real.cosh 1 * Real.cosh 1 - 1) / (Real.sinh 1 * Real.sinh 1) = 1 := by
        rw [div_eq_one_iff_eq hs]
        linarith [Real.cosh_sq 1]
      rw [h4] at h3
      refine h3.congr' ?_
      filter_upwards [hd.eventually_ge_atTop 1] with i hi
      have h5 := key 1 i (by rwa [NNReal.coe_one])
      rw [NNReal.coe_one] at h5
      rw [h5, sub_sub_cancel, mul_div_cancel_left₀ _ hs]
    have h3 := (Real.continuous_arccos.tendsto 1).comp h2
    rw [Real.arccos_one] at h3
    refine h3.congr fun i => ?_
    exact Real.arccos_cos (geodesicAngle_nonneg _ _) (geodesicAngle_le_pi _ _)
  · rintro ⟨hd, hθ⟩ t
    have h1 : Tendsto (fun i => Real.cosh
        (dist (Bordification.geodesicTo p (.point (z i)) t) (lineRay g t))) l (𝓝 1) := by
      have h2 := ((Real.continuous_cos.tendsto 0).comp hθ).const_mul (Real.sinh t * Real.sinh t)
      have h3 := h2.const_sub (Real.cosh t * Real.cosh t)
      have h4 : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t * Real.cos 0 = 1 := by
        rw [Real.cos_zero]
        linarith [Real.cosh_sq (t : ℝ)]
      rw [h4] at h3
      refine h3.congr' ?_
      filter_upwards [hd.eventually_ge_atTop t] with i hi
      exact (key t i hi).symm
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h5 := (Real.continuousOn_arcosh.continuousWithinAt (mem_Ici.2 le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun i => mem_Ici.2 (Real.one_le_cosh _)⟩)
    rw [show Real.arcosh 1 = 0 by rw [← Real.cosh_zero, Real.arcosh_cosh le_rfl]] at h5
    exact h5.congr fun i => Real.arcosh_cosh dist_nonneg

end TopComb.IdealBoundary
