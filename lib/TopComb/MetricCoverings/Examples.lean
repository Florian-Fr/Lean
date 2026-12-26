module

public import TopComb.MetricCoverings.LocalIsometries
public import TopComb.MetricCoverings.LiftedMetric
public import TopComb.MetricCoverings.Coverings
public import TopComb.Discontinuity.AngularSphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Covering.Prod
import TopComb.LengthStructures.Speed

/-!
# Examples of local isometries, coverings and arcwise isometries

* `isLocalIsometry_circleCurve`: the map `t ↦ (sin t, cos t)` from the line to the unit circle with
  the angular metric is a local isometry; so is the projection `isLocalIsometry_addCircle_mk` of the
  line to `AddCircle p`.
* `not_isCoveringMap_subtypeVal_Ioo`: the inclusion of `(0, 1)` in the line is a local isometry, but
  not a covering map.
* `mem_deck_iff_exists_add`: for a covering map of a connected topological group whose fibres are
  the cosets of a subgroup, the deck transformations are the translations by the elements of the
  subgroup; `mem_deck_circle_exp_iff` and `mem_deck_torus_iff` are the cases of the circle and the
  torus.
* `pleat`: a surjective map of the line to itself that preserves the length of all curves, but is
  not a local isometry.
* `isArcwiseIsometry_Ico_addCircle`: the bijection from `[0, 1)` to the circle of length `1`
  preserves the length of all curves, but is not an isometry.
* `isArcwiseIsometry_circleArc`: the arc `t ↦ (cos t, sin t)` for `t ∈ [0, 1]` is an injective map
  to the plane that preserves the length of all curves, but does not preserve distances.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.4 and 3.5.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.Discontinuity
open scoped ENNReal NNReal Topology Real

namespace TopComb.MetricCoverings

/-! ### The line and the circle -/

/-- The unit circle with the angular metric. -/
abbrev AngularCircle : Type := AngSphere (EuclideanSpace ℝ (Fin 2))

/-- The map `t ↦ (sin t, cos t)` from the line to the unit circle. -/
noncomputable def circleCurve (t : ℝ) : AngularCircle :=
  .ofSphere ⟨!₂[Real.sin t, Real.cos t], by simp [EuclideanSpace.norm_eq]⟩

theorem dist_circleCurve (s t : ℝ) :
    dist (circleCurve s) (circleCurve t) = Real.arccos (Real.cos (s - t)) := by
  rw [AngSphere.dist_eq_arccos]
  congr 1
  simp [circleCurve, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

theorem dist_circleCurve_of_le {s t : ℝ} (h : |s - t| ≤ π) :
    dist (circleCurve s) (circleCurve t) = |s - t| := by
  rw [dist_circleCurve, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

theorem circleCurve_add_int_mul (t : ℝ) (k : ℤ) :
    circleCurve (t + k * (2 * π)) = circleCurve t := by
  simp [circleCurve, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem surjective_circleCurve : Function.Surjective circleCurve := by
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 = 1 := by
    have h := AngSphere.coe_norm x
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    simpa [add_comm] using h
  set z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, (x : EuclideanSpace ℝ (Fin 2)) 0⟩ with hz
  have h1 : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simpa [hz, sq] using hx
  have h0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  refine ⟨z.arg, AngSphere.ext ?_⟩
  ext i
  fin_cases i
  · have h2 : Real.sin z.arg = z.im := by rw [Complex.sin_arg, h1, div_one]
    simpa [circleCurve] using h2
  · have h2 : Real.cos z.arg = z.re := by rw [Complex.cos_arg h0, h1, div_one]
    simpa [circleCurve] using h2

/-- For every point of the circle and every `t` there is a parameter at distance at most `π` from
`t`. -/
theorem exists_circleCurve_eq (t : ℝ) (x : AngularCircle) :
    ∃ s, circleCurve s = x ∧ |s - t| ≤ π := by
  obtain ⟨s, rfl⟩ := surjective_circleCurve x
  refine ⟨s + (-round ((s - t) / (2 * π)) : ℤ) * (2 * π), circleCurve_add_int_mul _ _, ?_⟩
  have hπ : 0 < 2 * π := by positivity
  have h1 := abs_sub_round ((s - t) / (2 * π))
  have h2 : s + ((-round ((s - t) / (2 * π)) : ℤ) : ℝ) * (2 * π) - t =
      ((s - t) / (2 * π) - round ((s - t) / (2 * π))) * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [h2, abs_mul, abs_of_pos hπ]
  linarith [mul_le_mul_of_nonneg_right h1 hπ.le]

/-- **The line is locally isometric to the circle** by `t ↦ (sin t, cos t)` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Example 3.4.3). -/
theorem isLocalIsometry_circleCurve : IsLocalIsometry circleCurve := by
  refine isMetricLocalIsometry_iff.1 fun t => ⟨π / 2, by positivity, fun a ha b hb => ?_,
    fun x hx => ?_⟩
  · rw [Real.dist_eq, dist_circleCurve_of_le]
    have := dist_triangle_right a b t
    rw [Metric.mem_ball] at ha hb
    rw [Real.dist_eq a b] at this
    linarith
  · obtain ⟨s, rfl, hs⟩ := exists_circleCurve_eq t x
    refine ⟨s, ?_, rfl⟩
    rwa [Metric.mem_ball, dist_circleCurve_of_le hs, ← Real.dist_eq] at hx

/-- The projection of the line to the circle `AddCircle p` is a local isometry. -/
theorem isLocalIsometry_addCircle_mk (p : ℝ) [hp : Fact (0 < p)] :
    IsLocalIsometry ((↑) : ℝ → AddCircle p) := by
  refine ((AddCircle.isCoveringMap_coe p).isLocalHomeomorph).isLocalIsometry fun t => ?_
  refine ⟨ball t (p / 4), ball_mem_nhds t (by linarith [hp.out]), fun a ha b hb => ?_⟩
  have h := dist_triangle_right a b t
  rw [Metric.mem_ball] at ha hb
  rw [Real.dist_eq a b] at h
  rw [edist_dist, edist_dist, dist_eq_norm, ← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff p hp.out.ne').2, Real.dist_eq]
  rw [abs_of_pos hp.out]
  linarith

/-- The inclusion of the open interval `(0, 1)` in the line is not a covering map. It is a local
isometry by `isLocalIsometry_subtypeVal`. -/
theorem not_isCoveringMap_subtypeVal_Ioo : ¬ IsCoveringMap ((↑) : Ioo (0 : ℝ) 1 → ℝ) := by
  intro h
  obtain ⟨-, x, -, hx, -⟩ := exists_isCurveJoining_lift h (x := ⟨1 / 2, by norm_num, by norm_num⟩)
    (y := 2) (δ := fun t => 1 / 2 + t * (3 / 2)) ⟨by fun_prop, by simp, by norm_num⟩
  linarith [x.2.2, hx.symm.le]

/-! ### Deck transformations -/

/-- **Deck transformations are translations.** Let `f` be a covering map of a connected commutative
topological group `E` whose fibres are the cosets of the subgroup `K`. A homeomorphism of `E` is a
deck transformation if and only if it is the translation by an element of `K`. -/
theorem mem_deck_iff_exists_add {E X : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousAdd E] [PreconnectedSpace E] [TopologicalSpace X] {f : E → X} (hf : IsCoveringMap f)
    {K : AddSubgroup E} (hK : ∀ x y, f x = f y ↔ x - y ∈ K) {φ : E ≃ₜ E} :
    φ ∈ deck f ↔ ∃ k ∈ K, ∀ x, φ x = x + k := by
  constructor
  · intro h
    have h1 := congrFun (deck.mem_iff.1 h) 0
    have h2 : φ 0 ∈ K := by simpa using (hK _ _).1 h1
    refine ⟨φ 0, h2, congrFun (hf.eq_of_comp_eq φ.continuous (by fun_prop) ?_ 0 (zero_add _).symm)⟩
    refine (deck.mem_iff.1 h).trans (funext fun x => (hK _ _).2 ?_)
    simpa using h2
  · rintro ⟨k, hk, h⟩
    refine deck.mem_iff.2 (funext fun x => (hK _ _).2 ?_)
    simpa [h] using hk

/-- The deck transformations of the covering `x ↦ (cos x, sin x)` of the circle by the line are the
translations by the multiples of `2π` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Example 3.4.12). -/
theorem mem_deck_circle_exp_iff {φ : ℝ ≃ₜ ℝ} :
    φ ∈ deck Circle.exp ↔ ∃ k : ℤ, ∀ x, φ x = x + 2 * π * k := by
  rw [mem_deck_iff_exists_add Circle.isCoveringMap_exp (K := AddSubgroup.zmultiples (2 * π))]
  · simp [AddSubgroup.mem_zmultiples_iff, mul_comm]
  · intro x y
    rw [Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun m => ?_
    rw [zsmul_eq_mul]
    constructor <;> intro h <;> linarith

/-- The standard covering of the torus by the plane is a covering map. -/
theorem isCoveringMap_torus :
    IsCoveringMap (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) :=
  Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp

/-- The deck transformations of the standard covering of the torus by the plane are the translations
by the vectors whose coordinates are multiples of `2π` (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Example 3.4.12). -/
theorem mem_deck_torus_iff {φ : ℝ × ℝ ≃ₜ ℝ × ℝ} :
    φ ∈ deck (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) ↔
      ∃ k l : ℤ, ∀ x, φ x = x + (2 * π * k, 2 * π * l) := by
  rw [mem_deck_iff_exists_add isCoveringMap_torus
    (K := (AddSubgroup.zmultiples (2 * π)).prod (AddSubgroup.zmultiples (2 * π)))]
  · constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨k, hk⟩, ⟨l, hl⟩⟩, h⟩
      refine ⟨k, l, fun x => ?_⟩
      rw [h, ← show k • (2 * π) = a from hk, ← show l • (2 * π) = b from hl, zsmul_eq_mul,
        zsmul_eq_mul, mul_comm, mul_comm (l : ℝ)]
    · rintro ⟨k, l, h⟩
      exact ⟨_, ⟨⟨k, by simp [mul_comm]⟩, ⟨l, by simp [mul_comm]⟩⟩, h⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩
    have h (s t : ℝ) : Circle.exp s = Circle.exp t ↔ s - t ∈ AddSubgroup.zmultiples (2 * π) := by
      rw [Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
      refine exists_congr fun m => ?_
      rw [zsmul_eq_mul]
      constructor <;> intro h <;> linarith
    simp only [Prod.map_apply, Prod.mk.injEq, h]
    rfl

/-! ### Arcwise isometries that are not local isometries -/

/-- A curve that preserves the distances of the parameters in the interval `s` has unit speed. -/
theorem hasUnitSpeedOn_of_edist_eq {X : Type*} [PseudoEMetricSpace X] {c : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (h : ∀ u ∈ s, ∀ v ∈ s, edist (c u) (c v) = edist u v) :
    HasUnitSpeedOn c s := by
  refine hasConstantSpeedOnWith_iff_ordered.2 fun x hx y hy hxy => ?_
  rw [inter_eq_self_of_subset_right (hs.out hx hy), NNReal.coe_one, one_mul]
  have h1 : eVariationOn c (Icc x y) = eVariationOn (fun t : ℝ => t) (Icc x y) :=
    iSup_congr fun p => Finset.sum_congr rfl fun i _ =>
      h _ (hs.out hx hy (p.2.2.2 _)) _ (hs.out hx hy (p.2.2.2 _))
  have h2 := (monotone_id.monotoneOn univ).eVariationOn_eq (mem_univ x) (mem_univ y)
  rw [univ_inter] at h2
  exact h1.trans h2

/-- The **pleat**: the map of the line to itself with `t ↦ t` for `t ≤ 0`, `t ↦ -t` for
`t ∈ [0, 1]` and `t ↦ t - 2` for `t ≥ 1`. -/
noncomputable def pleat (t : ℝ) : ℝ := if t ≤ 0 then t else if t ≤ 1 then -t else t - 2

theorem pleat_of_le_zero {t : ℝ} (h : t ≤ 0) : pleat t = t := by simp [pleat, h]

theorem pleat_of_mem_Icc {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : pleat t = -t := by
  rcases h.1.eq_or_lt with rfl | h0
  · simp [pleat]
  · simp [pleat, h0.not_ge, h.2]

theorem pleat_of_one_le {t : ℝ} (h : 1 ≤ t) : pleat t = t - 2 := by
  rcases h.eq_or_lt with rfl | h1
  · norm_num [pleat]
  · simp [pleat, (zero_lt_one.trans h1).not_ge, h1.not_ge]

theorem hasUnitSpeedOn_pleat : HasUnitSpeedOn pleat univ := by
  have h1 : HasUnitSpeedOn pleat (Iic 0) := hasUnitSpeedOn_of_edist_eq ordConnected_Iic
    fun u hu v hv => by rw [pleat_of_le_zero hu, pleat_of_le_zero hv]
  have h2 : HasUnitSpeedOn pleat (Icc 0 1) := hasUnitSpeedOn_of_edist_eq ordConnected_Icc
    fun u hu v hv => by rw [pleat_of_mem_Icc hu, pleat_of_mem_Icc hv, edist_neg_neg]
  have h3 : HasUnitSpeedOn pleat (Ici 1) := hasUnitSpeedOn_of_edist_eq ordConnected_Ici
    fun u hu v hv => by
      rw [pleat_of_one_le hu, pleat_of_one_le hv, edist_dist, edist_dist, dist_sub_right]
  have h4 := h1.union h2 isGreatest_Iic (isLeast_Icc zero_le_one)
  rw [Iic_union_Icc_eq_Iic zero_le_one] at h4
  have h5 := h4.union h3 isGreatest_Iic isLeast_Ici
  rwa [Iic_union_Ici] at h5

/-- **The pleat preserves the length of all curves** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 3.5.2). -/
theorem isArcwiseIsometry_pleat : IsArcwiseIsometry pleat := by
  intro γ a b hγ
  have h := isArcwiseIsometry_restrict_of_hasUnitSpeedOn ordConnected_univ hasUnitSpeedOn_pleat
    (fun t => ⟨γ t, mem_univ _⟩) a b (Topology.IsInducing.subtypeVal.continuousOn_iff.2 hγ)
  rwa [← eVariationOn_comp_isometry isometry_subtype_coe] at h

theorem surjective_pleat : Function.Surjective pleat := fun y => by
  rcases le_total y 0 with h | h
  · exact ⟨y, pleat_of_le_zero h⟩
  · exact ⟨y + 2, by rw [pleat_of_one_le (by linarith)]; ring⟩

/-- **The pleat is not a local isometry**: it is not injective near `0`. -/
theorem not_isLocalIsometryAt_pleat : ¬ IsLocalIsometryAt pleat 0 := by
  rintro ⟨U, hU, -, h⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have h1 := h δ (hεU (by simpa [abs_of_pos hδ] using hδε)) (-δ)
    (hεU (by simpa [abs_of_pos hδ] using hδε))
  rw [pleat_of_mem_Icc ⟨hδ.le, min_le_right _ _⟩, pleat_of_le_zero (by linarith), edist_self] at h1
  linarith [edist_eq_zero.1 h1.symm]

/-- **A bijective arcwise isometry that is not an isometry.** The projection of the length space
`[0, 1)` to the circle of length `1` is continuous, bijective and preserves the length of all
curves. -/
theorem isArcwiseIsometry_Ico_addCircle :
    IsArcwiseIsometry (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) :=
  (isLocalIsometry_addCircle_mk 1).isArcwiseIsometry.comp isometry_subtype_coe.isArcwiseIsometry
    continuous_subtype_val

theorem bijective_Ico_addCircle :
    Function.Bijective (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) := by
  constructor
  · intro s t h
    have h0 (t : Ico (0 : ℝ) 1) : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact t.2
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (h0 s) (h0 t)).1 h)
  · intro x
    have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
    exact ⟨⟨_, h.1, h.2.trans_eq (zero_add 1)⟩, AddCircle.coe_equivIco⟩

theorem not_isometry_Ico_addCircle :
    ¬ Isometry (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) := by
  intro h
  have h1 := h.dist_eq ⟨3 / 4, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩
  have h2 := AddCircle.norm_le_half_period (1 : ℝ) (x := ((3 / 4 : ℝ) : AddCircle (1 : ℝ)))
    one_ne_zero
  rw [dist_eq_norm, ← AddCircle.coe_sub, Subtype.dist_eq, Real.dist_eq, sub_zero] at h1
  rw [h1] at h2
  norm_num at h2

/-- The arc `t ↦ (cos t, sin t)` of the unit circle. -/
noncomputable def circleArc (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

theorem hasUnitSpeedOn_circleArc : HasUnitSpeedOn circleArc univ := by
  refine hasConstantSpeedOnWith_iff_ordered.2 fun x _ y _ hxy => ?_
  rw [univ_inter, NNReal.coe_one, one_mul]
  have h1 : circleArc =
      Complex.orthonormalBasisOneI.repr ∘ fun t : ℝ => Complex.exp (t * Complex.I) := by
    ext t i
    fin_cases i <;> simp [circleArc, Complex.orthonormalBasisOneI_repr_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  rw [h1, eVariationOn_comp_isometry (LinearIsometryEquiv.isometry _)]
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rw [eVariationOn_eq_lintegral_of_differentiableOn
    fun t _ => (h2 t).differentiableAt.differentiableWithinAt]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) fun t ht => ?_]
  · simp
  · beta_reduce
    rw [((h2 t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hxy t ht)]
    simp [← ofReal_norm]

/-- **The arc of the unit circle preserves the length of all curves** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Section 3.5.1). -/
theorem isArcwiseIsometry_circleArc : IsArcwiseIsometry fun t : Icc (0 : ℝ) 1 => circleArc t :=
  isArcwiseIsometry_restrict_of_hasUnitSpeedOn ordConnected_Icc fun x hx y hy => by
    rw [inter_eq_self_of_subset_right (ordConnected_Icc.out hx hy), ← univ_inter (Icc x y)]
    exact hasUnitSpeedOn_circleArc trivial trivial

theorem injective_circleArc : Function.Injective fun t : Icc (0 : ℝ) 1 => circleArc t := by
  intro s t h
  have h1 : Real.cos s = Real.cos t := by
    simpa [circleArc] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have hπ := Real.two_le_pi
  exact Subtype.ext (Real.injOn_cos ⟨s.2.1, by linarith [s.2.2]⟩ ⟨t.2.1, by linarith [t.2.2]⟩ h1)

/-- The arc is not an isometry onto its image for the distance of the plane: the chord is shorter
than the arc. -/
theorem not_isometry_circleArc : ¬ Isometry fun t : Icc (0 : ℝ) 1 => circleArc t := by
  intro h
  have h1 := h.dist_eq ⟨1, by norm_num, le_rfl⟩ ⟨0, le_rfl, by norm_num⟩
  rw [Subtype.dist_eq, Real.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two] at h1
  have h2 := Real.one_sub_sq_div_two_lt_cos (x := 1) one_ne_zero
  have h3 := Real.sin_sq_add_cos_sq 1
  simp only [circleArc, Real.dist_eq, sq_abs, sub_zero, abs_one, Real.sqrt_eq_one] at h1
  simp at h1
  nlinarith

end TopComb.MetricCoverings
