module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.Discontinuity.AngularSphere
public import TopComb.Geometry.HyperbolicSpace

/-!
# The model spaces have curvature `κ`

Euclidean spaces, spheres with the angle metric, and hyperbolic spaces satisfy the triangle
comparison for `κ = 0`, `κ = 1` and `κ = -1` with equality. So the function `cevianDist κ` is the
distance from a vertex to a point of the opposite side in the model plane, and the model spaces are
both CAT(κ) and CBB(κ).

For `κ ≠ 0` the proof is uniform (`isCATSpace_and_isCBBSpace_of_bilin`): the points are vectors `v`
of a real vector space with a bilinear form `B` and `B v v = 1`, and
`B v w = curvatureCosine κ (dist v w)`. For the sphere `B` is the inner product, for the hyperboloid
it is minus the Lorentz form. The point that divides a side of length `d = p + q` into `p` and `q`
is `(sn q • x + sn p • y) / sn d`.

* `dist_eq_cevianDist_euclidean`, `AngSphere.dist_eq_cevianDist`,
  `HyperbolicSpace.dist_eq_cevianDist`: the distance in the model spaces.
* instances of `IsCATSpace` and `IsCBBSpace` for inner product spaces (`κ = 0`), `AngSphere E`
  (`κ = 1`) and `HyperbolicSpace E` (`κ = -1`).
-/

@[expose] public section

open Real Set TauCeti

namespace TopComb.LengthSpaces

/-! ### Spaces described by a bilinear form -/

section Bilin

variable {X V : Type*} [MetricSpace X] [AddCommGroup V] [Module ℝ V] {κ : ℝ}
  {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {f : X → V}

/-- The distance condition for the vectors `f x` and the form `B`. -/
private theorem bilin_comb  (hd : ∀ x y, B (f x) (f y) = curvatureCosine κ (dist x y)) (x y : X)
    (p p' : ℝ)
    (h0 : curvatureSine κ (dist x y) ≠ 0) :
    B ((curvatureSine κ (dist x y - p) / curvatureSine κ (dist x y)) • f x +
        (curvatureSine κ p / curvatureSine κ (dist x y)) • f y)
      ((curvatureSine κ (dist x y - p') / curvatureSine κ (dist x y)) • f x +
        (curvatureSine κ p' / curvatureSine κ (dist x y)) • f y) = curvatureCosine κ (p - p') := by
  have h1 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (dist x y)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd,
    dist_self,
    curvatureCosine_zero_right, dist_comm y x]
  rw [cs_sub κ p p', sn_sub κ _ p, sn_sub κ _ p']
  field_simp
  linear_combination -(curvatureSine κ p * curvatureSine κ p') * h1

private theorem exists_comb  (hd : ∀ x y, B (f x) (f y) = curvatureCosine κ (dist x y))
    (hs : ∀ (x y : X) (s t : ℝ), 0 ≤ s → 0 ≤ t → B (s • f x + t • f y) (s • f x + t • f y) = 1 →
      ∃ m, f m = s • f x + t • f y) {x y : X} (h0 : 0 < dist x y) (hπ : √κ * dist x y < π) {p : ℝ}
    (hp : p ∈ Icc 0 (dist x y)) :
    ∃ m, f m = (curvatureSine κ (dist x y - p) / curvatureSine κ (dist x y)) • f x +
      (curvatureSine κ p / curvatureSine κ (dist x y)) • f y := by
  have h1 := sn_pos h0 hπ
  have h2 {r : ℝ} (hr : r ≤ dist x y) : √κ * r ≤ π :=
    (mul_le_mul_of_nonneg_left hr (sqrt_nonneg κ)).trans hπ.le
  refine hs x y _ _ (div_nonneg (sn_nonneg (by linarith [hp.2]) (h2 (by linarith [hp.1]))) h1.le)
    (div_nonneg (sn_nonneg hp.1 (h2 hp.2)) h1.le) ?_
  rw [bilin_comb hd x y p p h1.ne', sub_self, curvatureCosine_zero_right]

/-- **Spaces described by a bilinear form.** Let `κ ≠ 0`, let `B` be a bilinear form, and let `f`
map a metric space `X` to the vectors `v` with `B v v = 1` such that `B (f x) (f y)` is the cosine
`cs` of the distance. If the image contains the combinations `s • f x + t • f y`, `s, t ≥ 0`, with
value one, the triangle comparison holds in `X` with equality. -/
theorem dist_eq_cevianDist_of_bilin (hκ : κ ≠ 0) 
    (hd : ∀ x y, B (f x) (f y) = curvatureCosine κ (dist x y)) (hb : ∀ x y : X, √κ * dist x y ≤ π)
    (hs : ∀ (x y : X) (s t : ℝ), 0 ≤ s → 0 ≤ t → B (s • f x + t • f y) (s • f x + t • f y) = 1 →
      ∃ m, f m = s • f x + t • f y) {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    dist z m = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · exact dist_eq_cevianDist_of_left hm hp
      (le_antisymm (by linarith [dist_nonneg (x := m) (y := y)])
      dist_nonneg)
  have ht := isModelTriangle_dist hp
  have h1 := sn_pos h0 ht.lt₂
  obtain ⟨n, hn⟩ := exists_comb hd hs h0 ht.lt₂ (p := dist x m)
    ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := y)]⟩
  rw [show dist x y - dist x m = dist m y by linarith] at hn
  have h2 : dist m n = 0 := by
    refine eq_of_cs_eq hκ dist_nonneg le_rfl (hb _ _) (by simp [pi_pos.le]) ?_
    rw [← hd, hn, map_add, map_smul, map_smul, hd, hd, smul_eq_mul, smul_eq_mul, dist_comm m x,
      curvatureCosine_zero_right]
    have h3 := sn_add κ (dist x m) (dist m y)
    rw [hm] at h3
    field_simp
    linear_combination -h3
  obtain rfl := dist_eq_zero.1 h2
  refine eq_of_cs_eq hκ dist_nonneg (cevianDist_nonneg _ _ _ _ _) (hb _ _)
    (sqrt_mul_cevianDist_le _ _ _ _ _) (mul_left_cancel₀ h1.ne' ?_)
  have h3 := (isModelTriangle_dist_add hm hp).stewart_cs dist_nonneg dist_nonneg
  rw [hm] at h3
  rw [h3, ← hd, hn, map_add, map_smul, map_smul, hd, hd, smul_eq_mul, smul_eq_mul]
  field_simp

/-- **Spaces described by a bilinear form have curvature `κ`**, under the assumptions of
`dist_eq_cevianDist_of_bilin`. -/
theorem isCATSpace_and_isCBBSpace_of_bilin (hκ : κ ≠ 0) 
    (hd : ∀ x y, B (f x) (f y) = curvatureCosine κ (dist x y)) (hb : ∀ x y : X, √κ * dist x y ≤ π)
    (hs : ∀ (x y : X) (s t : ℝ), 0 ≤ s → 0 ≤ t → B (s • f x + t • f y) (s • f x + t • f y) = 1 →
      ∃ m, f m = s • f x + t • f y) : IsCATSpace κ X ∧ IsCBBSpace κ X := by
  have hgeo : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y := by
    intro x y hxy
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · obtain rfl := dist_eq_zero.1 h0.symm
      exact ⟨_, isGeodesicSegment_const x⟩
    have h1 := sn_pos h0 hxy
    have h2 (p : Icc 0 (dist x y)) := exists_comb hd hs h0 hxy p.2
    choose c hc using h2
    have hx : ∀ h, c ⟨0, h⟩ = x := by
      refine fun h => dist_eq_zero.1 (eq_of_cs_eq hκ dist_nonneg le_rfl (hb _ _)
        (by simp [pi_pos.le]) ?_)
      rw [← hd, hc]
      simp [hd, h1.ne']
    have hy : ∀ h, c ⟨dist x y, h⟩ = y := by
      refine fun h => dist_eq_zero.1 (eq_of_cs_eq hκ dist_nonneg le_rfl (hb _ _)
        (by simp [pi_pos.le]) ?_)
      rw [← hd, hc]
      simp [hd, h1.ne']
    have hdist (p p' : Icc 0 (dist x y)) : dist (c p) (c p') = |(p : ℝ) - p'| := by
      have h3 : |(p : ℝ) - p'| ≤ dist x y := abs_le.2 ⟨by linarith [p.2.1, p'.2.2], by
        linarith [p.2.2, p'.2.1]⟩
      refine eq_of_cs_eq hκ dist_nonneg (abs_nonneg _) (hb _ _)
        ((mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ)).trans hxy.le) ?_
      rw [← hd, hc, hc, bilin_comb hd x y p p' h1.ne']
      rcases abs_choice ((p : ℝ) - p') with h4 | h4 <;> rw [h4]
      rw [curvatureCosine_neg]
    have hsh : IsShortestOn (fun t => c (projIcc 0 (dist x y) h0.le t)) (Icc 0 (dist x y)) := by
      intro u hu v hv
      rw [hdist, projIcc_of_mem _ hu, projIcc_of_mem _ hv]
    have := hsh.isGeodesicSegment h0.le
    rw [projIcc_left, projIcc_right, hx, hy] at this
    exact ⟨_, this⟩
  exact ⟨⟨⟨fun {x y} _ _ => hgeo x y, fun _ _ _ hm hp =>
      (dist_eq_cevianDist_of_bilin hκ hd hb hs hm hp).le⟩⟩,
    ⟨⟨fun {x y} _ _ => hgeo x y, fun _ _ _ hm hp =>
      (dist_eq_cevianDist_of_bilin hκ hd hb hs hm hp).ge⟩⟩⟩

end Bilin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Euclidean space -/

/-- In a Euclidean space the distance from a vertex to a point of the opposite side is
`cevianDist 0`. -/
theorem dist_eq_cevianDist_euclidean {x y z m : E} (hm : dist x m + dist m y = dist x y) :
    dist z m = cevianDist 0 (dist z x) (dist z y) (dist x m) (dist m y) := by
  have h : √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  exact le_antisymm ((IsCATSpace.isCATOn univ).dist_le (mem_univ x) (mem_univ y) (mem_univ z) hm h)
    ((IsCBBSpace.isCBBOn univ).le_dist (mem_univ x) (mem_univ y) (mem_univ z) hm h)

/-! ### Spheres -/

namespace AngSphere

open Discontinuity

private theorem curvatureCosine_one (r : ℝ) : curvatureCosine 1 r = cos r := by
  rw [curvatureCosine_of_pos one_pos, sqrt_one, one_mul]

private theorem inner_eq (x y : AngSphere E) :
    innerₗ E (x : E) (y : E) = curvatureCosine 1 (dist x y) := by
  rw [curvatureCosine_one, AngSphere.dist_eq_angle, InnerProductGeometry.cos_angle, x.coe_norm,
    y.coe_norm,
    mul_one, div_one]
  rfl

private theorem exists_eq (x y : AngSphere E) (s t : ℝ) (_ : 0 ≤ s) (_ : 0 ≤ t)
    (h : innerₗ E (s • (x : E) + t • (y : E)) (s • (x : E) + t • (y : E)) = 1) :
    ∃ m : AngSphere E, (m : E) = s • (x : E) + t • (y : E) := by
  refine ⟨AngSphere.ofSphere ⟨s • (x : E) + t • (y : E), ?_⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖s • (x : E) + t • (y : E)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

private theorem dist_bound (x y : AngSphere E) : √1 * dist x y ≤ π := by
  rw [sqrt_one, one_mul]; exact AngSphere.dist_le_pi x y

private theorem curvature_one : IsCATSpace 1 (AngSphere E) ∧ IsCBBSpace 1 (AngSphere E) :=
  isCATSpace_and_isCBBSpace_of_bilin (B := innerₗ E) (f := fun x : AngSphere E => (x : E))
  one_ne_zero
    inner_eq dist_bound exists_eq

/-- The unit sphere with the angle metric is a CAT(1) space. -/
instance : IsCATSpace 1 (AngSphere E) := curvature_one.1

/-- The unit sphere with the angle metric is a CBB(1) space. -/
instance : IsCBBSpace 1 (AngSphere E) := curvature_one.2

/-- In a sphere the distance from a vertex to a point of the opposite side is `cevianDist 1`. -/
theorem dist_eq_cevianDist {x y z m : AngSphere E} (hm : dist x m + dist m y = dist x y)
    (h : dist x y + dist y z + dist z x < 2 * π) :
    dist z m = cevianDist 1 (dist z x) (dist z y) (dist x m) (dist m y) :=
  dist_eq_cevianDist_of_bilin (B := innerₗ E) (f := fun x : AngSphere E => (x : E)) one_ne_zero
    inner_eq dist_bound exists_eq hm (by rwa [sqrt_one, one_mul])

end AngSphere

/-! ### Hyperbolic spaces -/

namespace HyperbolicSpace

open TopComb.HyperbolicSpace

private theorem lorentz_eq (x y : HyperbolicSpace E) :
    (-lorentz E) (x : ℝ × E) (y : ℝ × E) = curvatureCosine (-1) (dist x y) := by
  rw [curvatureCosine_of_neg (by norm_num), neg_neg, sqrt_one, one_mul, cosh_dist]
  rfl

private theorem exists_eq (x y : HyperbolicSpace E) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : (-lorentz E) (s • (x : ℝ × E) + t • (y : ℝ × E)) (s • (x : ℝ × E) + t • (y : ℝ × E)) = 1) :
    ∃ m : HyperbolicSpace E, (m : ℝ × E) = s • (x : ℝ × E) + t • (y : ℝ × E) := by
  have h1 : minkowskiNormSq (s • (x : ℝ × E) + t • (y : ℝ × E)) = 1 := by
    have h2 : -lorentz E (s • (x : ℝ × E) + t • (y : ℝ × E))
        (s • (x : ℝ × E) + t • (y : ℝ × E)) = 1 := h
    rw [lorentz_self] at h2
    rw [minkowskiNormSq_def]
    linarith
  refine ⟨ofHyperboloid ⟨s • (x : ℝ × E) + t • (y : ℝ × E), mem_hyperboloid.2 ⟨?_, h1⟩⟩, rfl⟩
  have hx := (mem_hyperboloid.1 x.coe_mem).1
  have hy := (mem_hyperboloid.1 y.coe_mem).1
  have h2 : 0 ≤ (s • (x : ℝ × E) + t • (y : ℝ × E)).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    positivity
  refine h2.lt_of_ne fun h3 => ?_
  rw [minkowskiNormSq_def, ← h3] at h1
  nlinarith [sq_nonneg ‖(s • (x : ℝ × E) + t • (y : ℝ × E)).2‖]

private theorem dist_bound (x y : HyperbolicSpace E) : √(-1) * dist x y ≤ π := by
  rw [sqrt_eq_zero_of_nonpos (by norm_num), zero_mul]; exact pi_pos.le

private theorem curvature_neg_one :
    IsCATSpace (-1) (HyperbolicSpace E) ∧ IsCBBSpace (-1) (HyperbolicSpace E) :=
  isCATSpace_and_isCBBSpace_of_bilin (B := -lorentz E)
  (f := fun x : HyperbolicSpace E => (x : ℝ × E))
    (by norm_num) lorentz_eq dist_bound exists_eq

/-- Hyperbolic space is a CAT(-1) space. -/
instance : IsCATSpace (-1) (HyperbolicSpace E) := curvature_neg_one.1

/-- Hyperbolic space is a CBB(-1) space. -/
instance : IsCBBSpace (-1) (HyperbolicSpace E) := curvature_neg_one.2

/-- In hyperbolic space the distance from a vertex to a point of the opposite side is
`cevianDist (-1)`. -/
theorem dist_eq_cevianDist {x y z m : HyperbolicSpace E} (hm : dist x m + dist m y = dist x y) :
    dist z m = cevianDist (-1) (dist z x) (dist z y) (dist x m) (dist m y) :=
  dist_eq_cevianDist_of_bilin (B := -lorentz E) (f := fun x : HyperbolicSpace E => (x : ℝ × E))
    (by norm_num) lorentz_eq dist_bound exists_eq hm
    (by rw [sqrt_eq_zero_of_nonpos (by norm_num), zero_mul]; positivity)

end HyperbolicSpace

end TopComb.LengthSpaces
