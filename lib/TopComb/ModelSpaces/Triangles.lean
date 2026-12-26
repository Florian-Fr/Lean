module

public import TopComb.MetricCones.SpaceForms
public import TopComb.NormalBalls.ModelPlanes

/-!
# Comparison triangles in model spaces of every dimension

The model spaces of curvature `κ` are Euclidean spaces (`κ = 0`), spheres with the angular metric
(`κ > 0`) and hyperbolic spaces (`κ < 0`), with a scaled metric. The cone `KCone κ (AngSphere E)`
over the unit sphere of a real inner product space `E` is one model for all of them: it is isometric
to `E` for `κ = 0`, to the sphere of radius `1 / √κ` in `ℝ × E` for `κ > 0`, and to the hyperbolic
space over `E` with the metric multiplied by `1 / √(-κ)` for `κ < 0`
(`TopComb.MetricCones.SpaceForms`). Its dimension is that of `E`.

This file shows that model spaces of dimension at least two contain all comparison triangles, that
is, a triangle with the sides `a`, `b`, `c` whenever these numbers satisfy the triangle inequalities
and `a + b + c < 2π / √κ`.

* `exists_linearIsometry_euclideanSpace`: a space of dimension at least `n` contains `ℝⁿ`.
* `hasModelTriangles_kCone`, `hasModelTriangles_innerProductSpace`, `hasModelTriangles_angSphere`,
  `hasModelTriangles_hyperbolicSpace`: comparison triangles in the model spaces.
-/

public section

open Real Set TopComb.LengthSpaces TopComb.MetricCones TopComb.NormalBalls TopComb.Discontinuity
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.ModelSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ}

/-- A real inner product space of dimension at least `n` contains an isometric copy of `ℝⁿ`. -/
theorem exists_linearIsometry_euclideanSpace {n : ℕ} (h : (n : Cardinal) ≤ Module.rank ℝ E) :
    Nonempty (EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) := by
  obtain ⟨f, hf⟩ := (Module.le_rank_iff (R := ℝ) (M := E)).1 h
  have ho := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E :=
    b.toBasis.constr ℝ (InnerProductSpace.gramSchmidtNormed ℝ f)
  refine ⟨L.isometryOfOrthonormal (v := b.toBasis) (by simp) ?_⟩
  convert ho using 1
  ext i
  simp [L]

/-- Comparison triangles are carried along isometric embeddings. -/
theorem _root_.TopComb.NormalBalls.HasModelTriangles.of_isometry {M N : Type*} [MetricSpace M]
    [MetricSpace N] (h : HasModelTriangles κ M) {f : M → N} (hf : Isometry f) :
    HasModelTriangles κ N := by
  intro a b c hT
  obtain ⟨x, y, z, h1, h2, h3⟩ := h a b c hT
  exact ⟨f x, f y, f z, by rw [hf.dist_eq, h1], by rw [hf.dist_eq, h2], by rw [hf.dist_eq, h3]⟩

/-- The unit sphere of a space of dimension at least two contains points at every distance between
`0` and `π`. -/
theorem exists_dist_angSphere_eq (h : 1 < Module.rank ℝ E) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    ∃ x y : AngSphere E, dist x y = θ := by
  obtain ⟨L⟩ := exists_linearIsometry_euclideanSpace (E := E) (n := 2)
    (by exact_mod_cast Cardinal.natCast_add_one_le_iff.2 (by simpa using h))
  have mem (v : EuclideanSpace ℝ (Fin 2)) (hv : ⟪v, v⟫ = 1) : v ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  have h1 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := mem _ (by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp)
  have h2 : (!₂[cos θ, sin θ] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := mem _ (by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simpa [sq] using cos_sq_add_sin_sq θ)
  refine ⟨AngSphere.map L (AngSphere.ofSphere ⟨_, h1⟩),
    AngSphere.map L (AngSphere.ofSphere ⟨_, h2⟩),
    ?_⟩
  rw [(AngSphere.isometry_map L).dist_eq, AngSphere.dist_eq_arccos]
  refine Eq.trans (congrArg arccos ?_) (arccos_cos hθ.1 hθ.2)
  change ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[cos θ, sin θ]⟫ = cos θ
  simp [PiLp.inner_apply]

/-- **Comparison triangles in the model space** `KCone κ (AngSphere E)` of dimension at least two,
for every `κ`. -/
theorem hasModelTriangles_kCone (κ : ℝ) (h : 1 < Module.rank ℝ E) :
    HasModelTriangles κ (KCone κ (AngSphere E)) := by
  intro a b c hT
  obtain ⟨x, y, hxy⟩ := exists_dist_angSphere_eq h
    ⟨compAngle_nonneg κ a b c, compAngle_le_pi κ a b c⟩
  have ha := hT.nonneg₁
  have hb := hT.nonneg₂
  refine ⟨.apex, .mk κ a x, .mk κ b y, ?_, ?_, ?_⟩
  · rw [KCone.dist_apex_left, KCone.radius_mk ha hT.lt₁.le]
  · rw [KCone.dist_apex_left, KCone.radius_mk hb hT.lt₂.le]
  rw [KCone.dist_mk_mk ha hT.lt₁.le hb hT.lt₂.le, angDist_angSphere, hxy]
  rcases ha.eq_or_lt with rfl | ha
  · rw [sideDist_of_mul_eq_zero le_rfl hT.lt₁.le hb hT.lt₂.le (by simp), zero_sub, abs_neg,
      abs_of_nonneg hb]
    linarith [hT.le₂, hT.le₃]
  rcases hb.eq_or_lt with rfl | hb
  · rw [sideDist_of_mul_eq_zero ha.le hT.lt₁.le le_rfl hT.lt₂.le (by simp), sub_zero,
      abs_of_pos ha]
    linarith [hT.le₁, hT.le₃]
  exact sideDist_compAngle hT ha hb

/-- A real inner product space of dimension at least two contains all comparison triangles for
`κ = 0`. -/
theorem hasModelTriangles_innerProductSpace (h : 1 < Module.rank ℝ E) : HasModelTriangles 0 E :=
  (hasModelTriangles_kCone 0 h).of_isometry (KCone.euclideanEquiv E).isometry

/-- A hyperbolic space of dimension at least two contains all comparison triangles for `κ = -1`. -/
theorem hasModelTriangles_hyperbolicSpace (h : 1 < Module.rank ℝ E) :
    HasModelTriangles (-1) (HyperbolicSpace E) :=
  (hasModelTriangles_kCone (-1) h).of_isometry (KCone.hyperbolicEquiv E).isometry

/-- The unit sphere of a space of dimension at least three contains all comparison triangles for
`κ = 1`. -/
theorem hasModelTriangles_angSphere (h : 2 < Module.rank ℝ E) :
    HasModelTriangles 1 (AngSphere E) := by
  obtain ⟨L⟩ := exists_linearIsometry_euclideanSpace (E := E) (n := 3)
    (by exact_mod_cast Cardinal.natCast_add_one_le_iff.2 (by simpa using h))
  exact hasModelTriangles_sphere.of_isometry (AngSphere.isometry_map L)

end TopComb.ModelSpaces
