module

public import TopComb.ModelSpaces.Triangles
public import TopComb.AlexandrovSpaces.Spheres
public import TopComb.MetricCones.Lengths

/-!
# Curvature, diameter and completeness of the model spaces

Let `E` be a real inner product space. The model spaces of curvature `κ` are

* `E` for `κ = 0`;
* the sphere of radius `1 / √κ` with its angular metric for `κ > 0`, here
  `ScaledSpace (1 / √κ) (AngSphere E)`, the unit sphere of `E` with the metric multiplied by
  `1 / √κ`;
* `ScaledSpace (1 / √(-κ)) (HyperbolicSpace E)` for `κ < 0`;
* for all `κ` together, the cone `KCone κ (AngSphere E)`.

They have curvature at most `κ` and at least `κ` in the large, for triangles of perimeter less than
`2π / √κ`; the local bounds `CurvatureLE κ`, `CurvatureGE κ` follow by instances. If they
are complete and geodesic, they are Alexandrov spaces of curvature `≥ κ`. For
`κ > 0` the diameter is `π / √κ`, and for `κ ≤ 0` the spaces are unbounded.

The unscaled bounds are in `TopComb.LengthSpaces.ModelSpaces`, the cones in
`TopComb.MetricCones.Spheres`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.NormalBalls
  TopComb.Discontinuity TopComb.AlexandrovSpaces TopComb.MetricConvergence

namespace TopComb.ModelSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ}

private theorem one_div_sq (hκ : 0 < κ) : 1 / (1 / √κ) ^ 2 = κ := by
  rw [div_pow, sq_sqrt hκ.le, one_pow, one_div_one_div]

private theorem neg_one_div_sq (hκ : κ < 0) : -1 / (1 / √(-κ)) ^ 2 = κ := by
  rw [neg_div, one_div_sq (neg_pos.2 hκ), neg_neg]

/-! ### Spheres -/

/-- The sphere of radius `1 / √κ` has curvature at most `κ` in the large. -/
theorem isCATSpace_scaled_angSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hκ : 0 < κ) : IsCATSpace κ (ScaledSpace (1 / √κ) (AngSphere E)) := by
  have := isCATSpace_scaledSpace (κ := 1) (X := AngSphere E) (one_div_pos.2 (sqrt_pos.2 hκ)).ne'
  rwa [one_div_sq hκ] at this

/-- The sphere of radius `1 / √κ` has curvature at least `κ` in the large. -/
theorem isCBBSpace_scaled_angSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hκ : 0 < κ) : IsCBBSpace κ (ScaledSpace (1 / √κ) (AngSphere E)) := by
  have := isCBBSpace_scaledSpace (κ := 1) (X := AngSphere E) (one_div_pos.2 (sqrt_pos.2 hκ)).ne'
  rwa [one_div_sq hκ] at this

/-- The sphere of radius `1 / √κ` and dimension at least two contains all comparison triangles. -/
theorem hasModelTriangles_scaled_angSphere (hκ : 0 < κ) [NeZero (1 / √κ)]
    (h : 2 < Module.rank ℝ E) : HasModelTriangles κ (ScaledSpace (1 / √κ) (AngSphere E)) := by
  have := (hasModelTriangles_angSphere h).scaledSpace (one_div_pos.2 (sqrt_pos.2 hκ))
  rwa [one_div_sq hκ] at this

/-- The diameter of the sphere of radius `1 / √κ` is `π / √κ`. -/
theorem diam_scaled_angSphere [Nontrivial E] (κ : ℝ) :
    Metric.diam (univ : Set (ScaledSpace (1 / √κ) (AngSphere E))) = π / √κ := by
  rw [diam_scaledSpace, abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]
  congr 1
  refine le_antisymm (Metric.diam_le_of_forall_dist_le pi_pos.le fun x _ y _ =>
    AngSphere.dist_le_pi x y) ?_
  obtain ⟨x⟩ : Nonempty (AngSphere E) := inferInstance
  rw [← AngSphere.dist_self_neg x]
  exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.2 ⟨π, fun x _ y _ =>
    AngSphere.dist_le_pi x y⟩) (mem_univ _) (mem_univ _)

/-- The unit sphere of a complete space is complete for the angular metric. -/
instance completeSpace_angSphere [CompleteSpace E] : CompleteSpace (AngSphere E) := by
  have h : CompleteSpace (Metric.sphere (0 : E) 1) := Metric.isClosed_sphere.completeSpace_coe
  exact h

/-- **The sphere of radius `1 / √κ`** and dimension at least one is an Alexandrov space of curvature
at least `κ`. -/
theorem isAlexandrov_scaled_angSphere [CompleteSpace E] (hκ : 0 < κ) [NeZero (1 / √κ)]
    (h : 1 < Module.rank ℝ E) : IsAlexandrov κ (ScaledSpace (1 / √κ) (AngSphere E)) := by
  have := isAlexandrov_angSphere h
  have := IsAlexandrov.scaledSpace (κ := 1) (X := AngSphere E) (1 / √κ)
  rwa [one_div_sq hκ] at this

/-! ### Hyperbolic spaces -/

/-- The hyperbolic space with the metric multiplied by `1 / √(-κ)` has curvature at most `κ` in the
large. -/
theorem isCATSpace_scaled_hyperbolicSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hκ : κ < 0) :
    IsCATSpace κ (ScaledSpace (1 / √(-κ)) (HyperbolicSpace E)) := by
  have := isCATSpace_scaledSpace (κ := -1) (X := HyperbolicSpace E)
    (one_div_pos.2 (sqrt_pos.2 (neg_pos.2 hκ))).ne'
  rwa [neg_one_div_sq hκ] at this

/-- The hyperbolic space with the metric multiplied by `1 / √(-κ)` has curvature at least `κ` in the
large. -/
theorem isCBBSpace_scaled_hyperbolicSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hκ : κ < 0) :
    IsCBBSpace κ (ScaledSpace (1 / √(-κ)) (HyperbolicSpace E)) := by
  have := isCBBSpace_scaledSpace (κ := -1) (X := HyperbolicSpace E)
    (one_div_pos.2 (sqrt_pos.2 (neg_pos.2 hκ))).ne'
  rwa [neg_one_div_sq hκ] at this

/-- The hyperbolic space of dimension at least two with the metric multiplied by `1 / √(-κ)`
contains all comparison triangles. -/
theorem hasModelTriangles_scaled_hyperbolicSpace (hκ : κ < 0) [NeZero (1 / √(-κ))]
    (h : 1 < Module.rank ℝ E) :
    HasModelTriangles κ (ScaledSpace (1 / √(-κ)) (HyperbolicSpace E)) := by
  have := (hasModelTriangles_hyperbolicSpace h).scaledSpace
    (one_div_pos.2 (sqrt_pos.2 (neg_pos.2 hκ)))
  rwa [neg_one_div_sq hκ] at this

/-! ### All curvatures -/

/-- The model space `KCone κ (AngSphere E)` is a geodesic space, for every space `E ≠ 0`. -/
theorem isGeodesicSpace_kCone_angSphere [Nontrivial E] (κ : ℝ) :
    IsGeodesicSpace (KCone κ (AngSphere E)) := by
  refine KCone.isGeodesicSpace_of_isStrictlyIntrinsicBelow fun x y hxy => ?_
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff pi_pos] at hxy
  obtain ⟨γ, hγ⟩ := (IsCBBSpace.isCBBOn_univ (κ := 1)).exists_isGeodesicSegment (mem_univ x)
    (mem_univ y) (by rwa [sqrt_one, one_mul])
  exact ⟨γ, hγ.isCurveJoining, hγ.eVariationOn_eq⟩

/-- **The model space `KCone κ (AngSphere E)`** is an Alexandrov space of curvature at least `κ`, if
`E ≠ 0` is complete. For `κ = 0` this is `E`, for `κ > 0` a sphere of dimension at least one, for
`κ < 0` a hyperbolic space. -/
theorem isAlexandrov_kCone_angSphere [CompleteSpace E] [Nontrivial E] (κ : ℝ) :
    IsAlexandrov κ (KCone κ (AngSphere E)) :=
  { (inferInstance : IsCBBSpace κ (KCone κ (AngSphere E))) with
    completeSpace := inferInstance
    isGeodesicSpace := isGeodesicSpace_kCone_angSphere κ
    sqrt_mul_dist_le := KCone.sqrt_mul_dist_le }

/-- For `κ > 0` a `κ`-cone, for example the model space `KCone κ (AngSphere E)`, has the diameter
`π / √κ`. -/
theorem diam_kCone (hκ : 0 < κ) (X : Type*) [PseudoEMetricSpace X] :
    Metric.diam (univ : Set (KCone κ X)) = π / √κ := by
  have h (p q : KCone κ X) : dist p q ≤ π / √κ :=
    (sqrt_mul_le_iff hκ).1 (KCone.sqrt_mul_dist_le p q)
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun p _ q _ => h p q) ?_
  rw [← KCone.radius_coapex (X := X), ← KCone.dist_apex_left]
  exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.2 ⟨_, fun p _ q _ => h p q⟩) (mem_univ _)
    (mem_univ _)

/-- For `κ ≤ 0` a `κ`-cone over a nonempty space is unbounded. -/
theorem not_isBounded_kCone (hκ : κ ≤ 0) (X : Type*) [PseudoEMetricSpace X] [Nonempty X] :
    ¬Bornology.IsBounded (univ : Set (KCone κ X)) := by
  intro h
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 h
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have h0 : 0 ≤ C := by simpa using hC (mem_univ (.apex : KCone κ X)) (mem_univ .apex)
  have h1 := hC (mem_univ (.apex : KCone κ X)) (mem_univ (.mk κ (C + 1) x))
  rw [KCone.dist_apex_left, KCone.radius_mk (by linarith)
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos.le)] at h1
  linarith

end TopComb.ModelSpaces
