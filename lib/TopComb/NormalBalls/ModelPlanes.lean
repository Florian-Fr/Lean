module

public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.MetricConvergence.ScaledGeometry
public import TopComb.NormalBalls.ModelTriangles
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Model planes

A model space for the curvature `κ` is a metric space that has curvature at most `κ` and at least
`κ` in the large. This file shows that model planes contain all comparison triangles.

* `HasModelTriangles κ M`: for all numbers `a`, `b`, `c` that satisfy the triangle inequalities and
  have a sum less than `2π / √κ` the space `M` contains a triangle with the sides `a`, `b`, `c`.
* `hasModelTriangles_euclideanPlane`, `hasModelTriangles_sphere`,
  `hasModelTriangles_hyperbolicPlane`: the plane, the unit sphere in `ℝ³` with the angular metric,
  and the hyperbolic plane.
* `exists_modelPlane`: a model plane for every `κ`, by scaling.
* `IsNormalRegion.exists_isometry_of_vertexAngle_eq`: rigidity for every `κ` with the triangle in a
  model plane.
* `fullTriangle_eq_convexHull` and `exists_flatTriangle`: for `κ = 0` a triangle with one angle
  equal to the comparison angle bounds a flat triangle, that is, an isometric copy of the convex
  hull of the vertices of the comparison triangle in the Euclidean plane.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Proposition 9.1.19 and Section 4.5.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricConvergence
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.NormalBalls

variable {κ : ℝ}

/-- The space `M` contains a triangle with the sides `a`, `b`, `c`, whenever these numbers satisfy
the triangle inequalities and `a + b + c < 2π / √κ`. -/
def HasModelTriangles (κ : ℝ) (M : Type*) [MetricSpace M] : Prop :=
  ∀ a b c, IsModelTriangle κ a b c → ∃ x y z : M, dist x y = a ∧ dist x z = b ∧ dist y z = c

/-- The law of cosines for a model triangle, also for sides of length zero. -/
theorem _root_.TopComb.LengthSpaces.IsModelTriangle.exists_angle {a b c : ℝ}
    (h : IsModelTriangle κ a b c) : ∃ θ, 2 * hav κ c = 2 * hav κ a + 2 * hav κ b -
      4 * κ * hav κ a * hav κ b - curvatureSine κ a * curvatureSine κ b * cos θ := by
  have ha : 0 ≤ a := by linarith [h.le₂, h.le₃]
  have hb : 0 ≤ b := by linarith [h.le₁, h.le₃]
  rcases ha.eq_or_lt with rfl | ha
  · have : b = c := le_antisymm (by linarith [h.le₂]) (by linarith [h.le₃])
    exact ⟨0, by rw [this]; simp⟩
  rcases hb.eq_or_lt with rfl | hb
  · have : a = c := le_antisymm (by linarith [h.le₁]) (by linarith [h.le₃])
    exact ⟨0, by rw [this]; simp⟩
  exact ⟨_, h.two_mul_hav ha hb⟩

/-- The law of cosines for `κ ≠ 0`. -/
theorem _root_.TopComb.LengthSpaces.IsModelTriangle.exists_angle_cs {a b c : ℝ}
    (h : IsModelTriangle κ a b c) : ∃ θ, curvatureCosine κ c = curvatureCosine κ a *
      curvatureCosine κ b + κ * (curvatureSine κ a * curvatureSine κ b * cos θ) := by
  obtain ⟨θ, hθ⟩ := h.exists_angle
  refine ⟨θ, ?_⟩
  rw [cs_eq_one_sub, cs_eq_one_sub, cs_eq_one_sub]
  linear_combination (-κ) * hθ

private theorem exists_unit_vectors (θ : ℝ) :
    ∃ u v : EuclideanSpace ℝ (Fin 2), ⟪u, u⟫ = 1 ∧ ⟪v, v⟫ = 1 ∧ ⟪u, v⟫ = cos θ := by
  refine ⟨!₂[1, 0], !₂[cos θ, sin θ], ?_, ?_, ?_⟩
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simpa [sq] using cos_sq_add_sin_sq θ
  · simp [PiLp.inner_apply]

/-- The Euclidean plane contains all comparison triangles for `κ = 0`. -/
theorem hasModelTriangles_euclideanPlane : HasModelTriangles 0 (EuclideanSpace ℝ (Fin 2)) := by
  intro a b c h
  have ha : 0 ≤ a := by linarith [h.le₂, h.le₃]
  have hb : 0 ≤ b := by linarith [h.le₁, h.le₃]
  have hc : 0 ≤ c := by linarith [h.le₁, h.le₂]
  obtain ⟨θ, hθ⟩ := h.exists_angle
  obtain ⟨u, v, hu, hv, huv⟩ := exists_unit_vectors θ
  have nu : ‖u‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hu; nlinarith [norm_nonneg u]
  have nv : ‖v‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hv; nlinarith [norm_nonneg v]
  refine ⟨0, a • u, b • v, ?_, ?_, ?_⟩
  · rw [dist_zero_left, norm_smul, nu, mul_one, norm_of_nonneg ha]
  · rw [dist_zero_left, norm_smul, nv, mul_one, norm_of_nonneg hb]
  · rw [← abs_of_nonneg hc, ← abs_of_nonneg (dist_nonneg (x := a • u) (y := b • v)),
      ← sq_eq_sq_iff_abs_eq_abs, dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, nu, nv,
      real_inner_smul_left, real_inner_smul_right, huv, norm_of_nonneg ha, norm_of_nonneg hb]
    simp only [hav_zero_left, curvatureSine_zero_left] at hθ
    linear_combination (-2) * hθ

/-- The unit sphere in `ℝ³` with the angular metric contains all comparison triangles for `κ = 1`.
-/
theorem hasModelTriangles_sphere :
    HasModelTriangles 1 (Discontinuity.AngSphere (EuclideanSpace ℝ (Fin 3))) := by
  intro a b c h
  have hp := h.perimeter_lt
  rw [sqrt_one, one_mul] at hp
  have ha : a ∈ Icc 0 π := ⟨by linarith [h.le₂, h.le₃], by linarith [h.le₁]⟩
  have hb : b ∈ Icc 0 π := ⟨by linarith [h.le₁, h.le₃], by linarith [h.le₂]⟩
  have hc : c ∈ Icc 0 π := ⟨by linarith [h.le₁, h.le₂], by linarith [h.le₃]⟩
  obtain ⟨θ, hθ⟩ := h.exists_angle_cs
  simp only [curvatureCosine_of_pos one_pos, curvatureSine_of_pos one_pos, sqrt_one, one_mul,
    div_one] at hθ
  have mem (v : EuclideanSpace ℝ (Fin 3)) (hv : ⟪v, v⟫ = 1) : v ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  have h1 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := mem _ (by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp)
  have h2 : (!₂[sin a, 0, cos a] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := mem _ (by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simpa [sq] using sin_sq_add_cos_sq a)
  have h3 : (!₂[sin b * cos θ, sin b * sin θ, cos b] : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere 0 1 := mem _ (by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination sin_sq_add_cos_sq b + sin b ^ 2 * sin_sq_add_cos_sq θ)
  refine ⟨Discontinuity.AngSphere.ofSphere ⟨_, h1⟩, Discontinuity.AngSphere.ofSphere ⟨_, h2⟩,
    Discontinuity.AngSphere.ofSphere ⟨_, h3⟩, ?_, ?_, ?_⟩
  · rw [Discontinuity.AngSphere.dist_eq_arccos]
    refine Eq.trans (congrArg arccos ?_) (arccos_cos ha.1 ha.2)
    change ⟪(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), !₂[sin a, 0, cos a]⟫ = cos a
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [Discontinuity.AngSphere.dist_eq_arccos]
    refine Eq.trans (congrArg arccos ?_) (arccos_cos hb.1 hb.2)
    change ⟪(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), !₂[sin b * cos θ, sin b * sin θ, cos b]⟫ =
      cos b
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [Discontinuity.AngSphere.dist_eq_arccos]
    refine Eq.trans (congrArg arccos ?_) (arccos_cos hc.1 hc.2)
    change ⟪(!₂[sin a, 0, cos a] : EuclideanSpace ℝ (Fin 3)),
      !₂[sin b * cos θ, sin b * sin θ, cos b]⟫ = cos c
    rw [hθ]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring

/-- The hyperbolic plane contains all comparison triangles for `κ = -1`. -/
theorem hasModelTriangles_hyperbolicPlane :
    HasModelTriangles (-1) (TopComb.HyperbolicSpace (EuclideanSpace ℝ (Fin 2))) := by
  intro a b c h
  have ha : 0 ≤ a := by linarith [h.le₂, h.le₃]
  have hb : 0 ≤ b := by linarith [h.le₁, h.le₃]
  have hc : 0 ≤ c := by linarith [h.le₁, h.le₂]
  obtain ⟨θ, hθ⟩ := h.exists_angle_cs
  have hneg : (-1 : ℝ) < 0 := by norm_num
  simp only [curvatureCosine_of_neg hneg, curvatureSine_of_neg hneg, neg_neg, sqrt_one, one_mul,
    div_one] at hθ
  obtain ⟨u, v, hu, hv, huv⟩ := exists_unit_vectors θ
  have mem (r : ℝ) {w : EuclideanSpace ℝ (Fin 2)} (hw : ⟪w, w⟫ = 1) :
      (cosh r, sinh r • w) ∈ hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
    refine mem_hyperboloid.2 ⟨cosh_pos r, ?_⟩
    rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_smul_right, hw]
    linear_combination cosh_sq_sub_sinh_sq r
  refine ⟨HyperbolicSpace.origin, HyperbolicSpace.ofHyperboloid ⟨_, mem a hu⟩,
    HyperbolicSpace.ofHyperboloid ⟨_, mem b hv⟩, ?_, ?_, ?_⟩
  · rw [HyperbolicSpace.dist_eq]
    refine Eq.trans (congrArg arcosh ?_) (arcosh_cosh ha)
    simp [lorentz_apply, HyperbolicSpace.ofHyperboloid]
  · rw [HyperbolicSpace.dist_eq]
    refine Eq.trans (congrArg arcosh ?_) (arcosh_cosh hb)
    simp [lorentz_apply, HyperbolicSpace.ofHyperboloid]
  · rw [HyperbolicSpace.dist_eq]
    refine Eq.trans (congrArg arcosh ?_) (arcosh_cosh hc)
    rw [hθ]
    simp only [lorentz_apply, HyperbolicSpace.ofHyperboloid, real_inner_smul_left,
      real_inner_smul_right, huv]
    ring

/-- Scaling of comparison triangles. -/
theorem HasModelTriangles.scaledSpace {M : Type*} [MetricSpace M] (h : HasModelTriangles κ M)
    {l : ℝ} [NeZero l] (hl : 0 < l) : HasModelTriangles (κ / l ^ 2) (ScaledSpace l M) := by
  intro a b c hT
  have e (r : ℝ) : l * (r / l) = r := mul_div_cancel₀ r hl.ne'
  rw [← e a, ← e b, ← e c, isModelTriangle_div_sq_mul_iff hl] at hT
  obtain ⟨x, y, z, h1, h2, h3⟩ := h _ _ _ hT
  refine ⟨toScaled l x, toScaled l y, toScaled l z, ?_, ?_, ?_⟩ <;>
    simp only [dist_toScaled, abs_of_pos hl, h1, h2, h3, e]

/-- **Model planes exist for every `κ`**: there is a metric space of curvature at most `κ` and at
least `κ` in the large that contains all comparison triangles. It is the Euclidean plane, or a
scaled sphere, or a scaled hyperbolic plane. -/
theorem exists_modelPlane (κ : ℝ) : ∃ (M : Type) (_ : MetricSpace M), IsCATSpace κ M ∧
    IsCBBSpace κ M ∧ HasModelTriangles κ M := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hs : 0 < √(-κ) := sqrt_pos.2 (neg_pos.2 hκ)
    have hl : 0 < (√(-κ))⁻¹ := inv_pos.2 hs
    have : NeZero (√(-κ))⁻¹ := ⟨hl.ne'⟩
    have e : (-1) / (√(-κ))⁻¹ ^ 2 = κ := by
      rw [inv_pow, sq_sqrt (neg_pos.2 hκ).le, div_inv_eq_mul]; ring
    refine ⟨ScaledSpace (√(-κ))⁻¹ (TopComb.HyperbolicSpace (EuclideanSpace ℝ (Fin 2))),
      inferInstance, ?_, ?_, ?_⟩
    · have := isCATSpace_scaledSpace (κ := -1)
        (X := TopComb.HyperbolicSpace (EuclideanSpace ℝ (Fin 2))) hl.ne'
      rwa [e] at this
    · have := isCBBSpace_scaledSpace (κ := -1)
        (X := TopComb.HyperbolicSpace (EuclideanSpace ℝ (Fin 2))) hl.ne'
      rwa [e] at this
    · have := hasModelTriangles_hyperbolicPlane.scaledSpace hl
      rwa [e] at this
  · exact ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
      hasModelTriangles_euclideanPlane⟩
  · have hs : 0 < √κ := sqrt_pos.2 hκ
    have hl : 0 < (√κ)⁻¹ := inv_pos.2 hs
    have : NeZero (√κ)⁻¹ := ⟨hl.ne'⟩
    have e : 1 / (√κ)⁻¹ ^ 2 = κ := by
      rw [inv_pow, sq_sqrt hκ.le, div_inv_eq_mul, one_mul]
    refine ⟨ScaledSpace (√κ)⁻¹ (Discontinuity.AngSphere (EuclideanSpace ℝ (Fin 3))),
      inferInstance, ?_, ?_, ?_⟩
    · have := isCATSpace_scaledSpace (κ := 1)
        (X := Discontinuity.AngSphere (EuclideanSpace ℝ (Fin 3))) hl.ne'
      rwa [e] at this
    · have := isCBBSpace_scaledSpace (κ := 1)
        (X := Discontinuity.AngSphere (EuclideanSpace ℝ (Fin 3))) hl.ne'
      rwa [e] at this
    · have := hasModelTriangles_sphere.scaledSpace hl
      rwa [e] at this

/-- In a space that contains all comparison triangles there is a triangle with the distances of
three given points. -/
theorem HasModelTriangles.exists_triangle {X M : Type*} [MetricSpace X] [MetricSpace M]
    (hM : HasModelTriangles κ M) {a b c : X}
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) :
    ∃ a' b' c' : M, dist a b = dist a' b' ∧ dist b c = dist b' c' ∧ dist a c = dist a' c' := by
  have hT := isModelTriangle_dist hp
  obtain ⟨x, z, y, h1, h2, h3⟩ := hM _ _ _ hT
  exact ⟨x, y, z, h2.symm, by rw [dist_comm y z, h3, dist_comm b c], by rw [h1, dist_comm a c]⟩

/-- **Rigidity for every `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 9.1.19). If one angle of a triangle in a normal region is equal to the comparison
angle, then the triangle spans a geodesically convex set that is isometric to the comparison
triangle in the model plane `M`. -/
theorem IsNormalRegion.exists_isometry_of_vertexAngle_eq {X M : Type*} [MetricSpace X]
    [MetricSpace M] {U : Set X} (hU : IsNormalRegion κ U) [IsCATSpace κ M] [IsCBBSpace κ M]
    (hM : HasModelTriangles κ M) {a b c : X} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c)) :
    ∃ (a' b' c' : M) (f : fullTriangle a' b' c' → X), Isometry f ∧ range f = fullTriangle a b c ∧
      IsGeodConvex (range f) ∧ f ⟨a', left_mem_fullTriangle a' b' c'⟩ = a ∧
      f ⟨b', apex_mem_fullTriangle a' b' c'⟩ = b ∧ f ⟨c', right_mem_fullTriangle a' b' c'⟩ = c := by
  obtain ⟨a', b', c', h1, h2, h3⟩ := hM.exists_triangle hp
  exact ⟨a', b', c', ((hU.rigidity_tfae_model ha hb hc hab hbc hac hp h1 h2 h3).out 1 5).1 h⟩

/-! ### The flat case -/

/-- In an inner product space the full triangle is the convex hull of the vertices. -/
theorem fullTriangle_eq_convexHull {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c : V) : fullTriangle a b c = convexHull ℝ {a, b, c} := by
  have hs (x y m : V) : dist x m + dist m y = dist x y ↔ m ∈ segment ℝ x y := by
    rw [dist_add_dist_eq_iff, mem_segment_iff_wbtw]
  rw [show ({a, b, c} : Set V) = {b, a, c} from Set.insert_comm a b {c},
    convexHull_insert ⟨a, by simp⟩, convexHull_pair]
  ext m
  simp only [mem_fullTriangle, hs, mem_convexJoin, mem_singleton_iff, exists_eq_left]

/-- **Flat triangles** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 9.1.19 for `κ = 0`). If one angle of a triangle in a CAT(0) space is equal to the
comparison angle, then the triangle spans a geodesically convex set that is isometric to the convex
hull of three points in the Euclidean plane. -/
theorem exists_flatTriangle {X : Type*} [MetricSpace X] [IsCATSpace 0 X] {a b c : X} (hab : a ≠ b)
    (h : vertexAngle a b c = compAngle 0 (dist a b) (dist a c) (dist b c)) :
    ∃ (a' b' c' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (∀ x ∈ convexHull ℝ {a', b', c'}, ∀ y ∈ convexHull ℝ {a', b', c'},
        dist (f x) (f y) = dist x y) ∧
      IsGeodConvex (f '' convexHull ℝ {a', b', c'}) ∧ f a' = a ∧ f b' = b ∧ f c' = c := by
  classical
  have hp : √(0 : ℝ) * (dist a b + dist b c + dist c a) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  obtain ⟨a', b', c', h1, h2, h3⟩ := hasModelTriangles_euclideanPlane.exists_triangle hp
  obtain ⟨f, hf, hc, fa, fb, fc⟩ := IsCATSpace.exists_isometry_fullTriangle hab hp h1 h2 h3 h
  refine ⟨a', b', c', fun x => if hx : x ∈ fullTriangle a' b' c' then f ⟨x, hx⟩ else a, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [← fullTriangle_eq_convexHull]
    intro x hx y hy
    simp only [hx, hy, dite_true]
    exact hf.dist_eq _ _
  · rw [← fullTriangle_eq_convexHull]
    convert hc using 1
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp only [hx, dite_true]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, by simp only [x.2, dite_true]⟩
  · simp only [left_mem_fullTriangle, dite_true, fa]
  · simp only [apex_mem_fullTriangle, dite_true, fb]
  · simp only [right_mem_fullTriangle, dite_true, fc]

end TopComb.NormalBalls
