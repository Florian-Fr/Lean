module

public import TopComb.MetricCones.Topology
public import TopComb.Discontinuity.AngularSphere
public import TopComb.Geometry.HyperbolicSpace
public import TopComb.LengthSpaces.ModelSpaces
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TopComb.MetricCones.Sectors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Cones over spheres are the model spaces

Let `E` be a real inner product space with unit sphere `AngSphere E`, with the angular metric.

* `KCone.euclideanEquiv`: the Euclidean cone over the sphere is `E`.
* `KCone.sphereEquiv`: the spherical suspension of the sphere of `E` is the sphere of `ℝ × E`.
  `KCone.nonempty_suspension_sphere`: **the suspension of `Sⁿ` is isometric to `Sⁿ⁺¹`**
  (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.6.22 (1)).
* `KCone.hyperbolicEquiv`: the hyperbolic cone over the sphere is the hyperbolic space over `E`.
* `KCone.dist_eq_cevianDist`: for every `κ` the `κ`-cone over the sphere is a **model space of
  curvature `κ`**: the distance from a vertex of a triangle to a point of the opposite side is the
  distance in the plane of curvature `κ`. It has curvature `≤ κ` and `≥ κ`, in the large
  (`KCone.isCATSpace_and_isCBBSpace_angSphere`).
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.Discontinuity
open scoped RealInnerProductSpace

noncomputable section

namespace TopComb.MetricCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem angDist_angSphere (x y : AngSphere E) : angDist x y = dist x y :=
  angDist_eq_dist (AngSphere.dist_le_pi x y)

theorem cos_angDist_angSphere (x y : AngSphere E) : cos (angDist x y) = ⟪(x : E), y⟫ := by
  have h := abs_le.1 (abs_real_inner_le_norm (x : E) y)
  rw [AngSphere.coe_norm, AngSphere.coe_norm, one_mul] at h
  rw [angDist_angSphere, AngSphere.dist_eq_arccos, cos_arccos h.1 h.2]

/-- Every vector is a nonnegative multiple of a unit vector. -/
theorem eq_zero_or_exists_smul (z : E) : z = 0 ∨ ∃ (r : ℝ) (x : AngSphere E), 0 < r ∧ r = ‖z‖ ∧
    r • (x : E) = z := by
  rcases eq_or_ne z 0 with h | h
  · exact .inl h
  · refine .inr ⟨‖z‖, AngSphere.normalize z h, norm_pos_iff.2 h, rfl, ?_⟩
    rw [AngSphere.coe_normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

namespace KCone

/-! ### The Euclidean cone -/

theorem isPolarMap_euclidean :
    IsPolarMap 0 (fun r (x : AngSphere E) => r • (x : E)) (0 : E) (0 : E) where
  dist_eq r x s y hr _ hs _ := by
    rw [← sq_eq_sq₀ dist_nonneg (sideDist_nonneg _ _ _ _), sideDist_zero_curvature_sq hr hs,
      cos_angDist_angSphere, dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, AngSphere.coe_norm, AngSphere.coe_norm, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg hs]
    simp only [conj_trivial]
    ring
  dist_apex r x hr _ := by
    rw [dist_zero_left, norm_smul, AngSphere.coe_norm, Real.norm_of_nonneg hr, mul_one]
  dist_coapex r x hr _ := by
    rw [dist_zero_left, norm_smul, AngSphere.coe_norm, Real.norm_eq_abs]
    simp
  dist_poles := by simp

/-- **The Euclidean cone over the unit sphere** of `E` is `E`. -/
def euclideanEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    KCone 0 (AngSphere E) ≃ᵢ E :=
  equivOfPolar isPolarMap_euclidean fun z => by
    rcases eq_zero_or_exists_smul z with h | ⟨r, x, hr, -, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨r, x, hr.le, by simp [pi_pos.le], h⟩)

theorem euclideanEquiv_mk {r : ℝ} (hr : 0 ≤ r) (x : AngSphere E) :
    euclideanEquiv E (mk 0 r x) = r • (x : E) :=
  equivOfPolar_mk _ _ hr (by simp [pi_pos.le]) x

@[simp] theorem euclideanEquiv_apex : euclideanEquiv E apex = 0 := equivOfPolar_apex _ _

/-! ### The spherical suspension -/

/-- The point of the unit sphere of `ℝ × E` at the distance `r` from the pole `(1, 0)`, over the
point `x` of the equator. -/
def suspensionPoint (r : ℝ) (x : AngSphere E) : AngSphere (WithLp 2 (ℝ × E)) :=
  .ofSphere ⟨WithLp.toLp 2 (cos r, sin r • (x : E)), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul]⟩

/-- The poles of the unit sphere of `ℝ × E`. -/
def spherePole (E : Type*) [NormedAddCommGroup E] :
    AngSphere (WithLp 2 (ℝ × E)) :=
  .ofSphere ⟨WithLp.toLp 2 (1, 0), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp⟩

theorem coe_suspensionPoint (r : ℝ) (x : AngSphere E) :
    (suspensionPoint r x : WithLp 2 (ℝ × E)) = WithLp.toLp 2 (cos r, sin r • (x : E)) :=
  AngSphere.coe_ofSphere _

omit [InnerProductSpace ℝ E] in
theorem coe_spherePole : (spherePole E : WithLp 2 (ℝ × E)) = WithLp.toLp 2 (1, 0) :=
  AngSphere.coe_ofSphere _

theorem isPolarMap_sphere :
    IsPolarMap 1 (suspensionPoint (E := E)) (spherePole E) (-spherePole E) where
  dist_eq r x s y hr hr' hs hs' := by
    have h := sqrt_mul_sideDist_le 1 r s (angDist x y)
    rw [sqrt_one, one_mul] at h hr' hs'
    rw [AngSphere.dist_eq_arccos, ← arccos_cos (sideDist_nonneg _ _ _ _) h,
      cos_sideDist_one hr hr' hs hs', cos_angDist_angSphere, coe_suspensionPoint,
      coe_suspensionPoint, WithLp.prod_inner_apply]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, RCLike.inner_apply]
    congr 1
    ring
  dist_apex r x hr hr' := by
    rw [sqrt_one, one_mul] at hr'
    rw [AngSphere.dist_eq_arccos, coe_suspensionPoint, coe_spherePole, WithLp.prod_inner_apply]
    simp [arccos_cos hr hr']
  dist_coapex r x hr hr' := by
    rw [sqrt_one, one_mul] at hr'
    rw [AngSphere.dist_neg_left, AngSphere.dist_eq_arccos, coe_suspensionPoint, coe_spherePole,
      WithLp.prod_inner_apply, sqrt_one, div_one, abs_of_nonneg (sub_nonneg.2 hr')]
    simp [arccos_cos hr hr']
  dist_poles := by simp

/-- **The spherical suspension of the unit sphere** of `E` is the unit sphere of `ℝ × E`. -/
def sphereEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    KCone 1 (AngSphere E) ≃ᵢ AngSphere (WithLp 2 (ℝ × E)) :=
  equivOfPolar isPolarMap_sphere fun z => by
    have hz : (z : WithLp 2 (ℝ × E)).fst ^ 2 + ‖(z : WithLp 2 (ℝ × E)).snd‖ ^ 2 = 1 := by
      have := WithLp.prod_norm_sq_eq_of_L2 (z : WithLp 2 (ℝ × E))
      rw [AngSphere.coe_norm, Real.norm_eq_abs, sq_abs] at this
      linarith
    have h1 : (z : WithLp 2 (ℝ × E)) = WithLp.toLp 2
      ((z : WithLp 2 (ℝ × E)).fst, (z : WithLp 2 (ℝ × E)).snd) := rfl
    rcases eq_zero_or_exists_smul (z : WithLp 2 (ℝ × E)).snd with h | ⟨r, x, hr, hr', h⟩
    · rw [h, norm_zero, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at hz
      rcases hz with hz | hz
      · exact .inl (AngSphere.ext (by rw [h1, hz, h, coe_spherePole]))
      · refine .inr (.inl (AngSphere.ext ?_))
        rw [h1, hz, h, AngSphere.coe_neg, coe_spherePole, ← WithLp.toLp_neg]
        simp
    · obtain ⟨ρ, h2, h3, h4, h5⟩ := exists_cs_sn_eq (κ := 1)
        (A := (z : WithLp 2 (ℝ × E)).fst) hr.le (fun h => by linarith)
        (by rw [hr', one_mul]; exact hz)
      refine .inr (.inr ⟨ρ, x, h2, h3, AngSphere.ext ?_⟩)
      rw [curvatureCosine_of_pos one_pos, sqrt_one, one_mul] at h4
      rw [curvatureSine_of_pos one_pos, sqrt_one, one_mul, div_one] at h5
      rw [h1, coe_suspensionPoint, h4, h5, h]

theorem sphereEquiv_mk {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ π) (x : AngSphere E) :
    sphereEquiv E (mk 1 r x) = suspensionPoint r x :=
  equivOfPolar_mk _ _ hr (by simpa using hr') x

@[simp] theorem sphereEquiv_apex : sphereEquiv E apex = spherePole E := equivOfPolar_apex _ _

/-- **The suspension of the sphere `Sⁿ` is isometric to the sphere `Sⁿ⁺¹`** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.6.22 (1)). -/
theorem nonempty_suspension_sphere (n : ℕ) :
    Nonempty (KCone 1 (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) ≃ᵢ
      AngSphere (EuclideanSpace ℝ (Fin (n + 2)))) := by
  have h : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) = n + 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    ring
  exact ⟨(sphereEquiv _).trans (AngSphere.mapEquiv
    ((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr)⟩

/-! ### The hyperbolic cone -/

/-- The point of the hyperbolic space at the distance `r` from the origin in the direction `x`. -/
def hyperbolicPoint (r : ℝ) (x : AngSphere E) : HyperbolicSpace E :=
  .ofHyperboloid ⟨(cosh r, sinh r • (x : E)), by
    rw [mem_hyperboloid, minkowskiNormSq_def]
    refine ⟨cosh_pos r, ?_⟩
    simp only [norm_smul, AngSphere.coe_norm, mul_one, Real.norm_eq_abs, sq_abs]
    exact cosh_sq_sub_sinh_sq r⟩

theorem coe_hyperbolicPoint (r : ℝ) (x : AngSphere E) :
    (hyperbolicPoint r x : ℝ × E) = (cosh r, sinh r • (x : E)) := rfl

private theorem sqrt_neg_one : √(-1 : ℝ) = 0 := sqrt_eq_zero_of_nonpos (by norm_num)

theorem isPolarMap_hyperbolic :
    IsPolarMap (-1) (hyperbolicPoint (E := E)) .origin .origin where
  dist_eq r x s y hr _ hs _ := by
    refine (cosh_strictMonoOn.injOn.eq_iff dist_nonneg (sideDist_nonneg _ _ _ _)).1 ?_
    rw [HyperbolicSpace.cosh_dist, lorentz_apply, cosh_sideDist_neg_one hr hs,
      cos_angDist_angSphere, coe_hyperbolicPoint, coe_hyperbolicPoint]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  dist_apex r x hr _ := by
    refine (cosh_strictMonoOn.injOn.eq_iff dist_nonneg hr).1 ?_
    rw [← HyperbolicSpace.fst_eq_cosh_dist, coe_hyperbolicPoint]
  dist_coapex r x hr _ := by
    refine (cosh_strictMonoOn.injOn.eq_iff dist_nonneg (abs_nonneg _)).1 ?_
    rw [← HyperbolicSpace.fst_eq_cosh_dist, coe_hyperbolicPoint, cosh_abs, sqrt_neg_one, div_zero,
      zero_sub, cosh_neg]
  dist_poles := by simp [sqrt_neg_one]

/-- **The hyperbolic cone over the unit sphere** of `E` is the hyperbolic space over `E`. -/
def hyperbolicEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    KCone (-1) (AngSphere E) ≃ᵢ HyperbolicSpace E :=
  equivOfPolar isPolarMap_hyperbolic fun z => by
    obtain ⟨h1, h2⟩ := mem_hyperboloid.1 z.coe_mem
    rw [minkowskiNormSq_def] at h2
    rcases eq_zero_or_exists_smul (z : ℝ × E).2 with h | ⟨r, x, hr, hr', h⟩
    · refine .inl (HyperbolicSpace.coe_injective (Prod.ext ?_ h))
      rw [h, norm_zero] at h2
      change (z : ℝ × E).1 = 1
      nlinarith
    · refine .inr (.inr ⟨arsinh r, x, arsinh_nonneg_iff.2 hr.le, by simp [sqrt_neg_one, pi_pos.le],
        HyperbolicSpace.coe_injective (Prod.ext ?_ ?_)⟩)
      · change cosh (arsinh r) = _
        rw [cosh_arsinh, hr', show 1 + ‖(z : ℝ × E).2‖ ^ 2 = (z : ℝ × E).1 ^ 2 by linarith,
          sqrt_sq h1.le]
      · change sinh (arsinh r) • (x : E) = _
        rw [sinh_arsinh, h]

theorem hyperbolicEquiv_mk {r : ℝ} (hr : 0 ≤ r) (x : AngSphere E) :
    hyperbolicEquiv E (mk (-1) r x) = hyperbolicPoint r x :=
  equivOfPolar_mk _ _ hr (by simp [sqrt_neg_one, pi_pos.le]) x

@[simp] theorem hyperbolicEquiv_apex : hyperbolicEquiv E apex = .origin := equivOfPolar_apex _ _

/-! ### The model space for every curvature -/

section Model

variable (E) in
/-- The form `ab + κ⟨v, w⟩` on `ℝ × E`. The cone over the sphere is a part of its unit sphere. -/
def modelForm (κ : ℝ) : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => p.1 * q.1 + κ * ⟪p.2, q.2⟫)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, smul_eq_mul, conj_trivial]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring)

theorem modelForm_apply (κ : ℝ) (p q : ℝ × E) :
    modelForm E κ p q = p.1 * q.1 + κ * ⟪p.2, q.2⟫ := rfl

variable [Nontrivial E] {κ : ℝ}

instance : Nonempty (AngSphere E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨AngSphere.normalize x hx⟩

/-- The point of `ℝ × E` that represents a point of the cone over the sphere. -/
def modelVector (p : KCone κ (AngSphere E)) : ℝ × E :=
  (curvatureCosine κ (radius p), curvatureSine κ (radius p) • (p.exists_eq_mk.choose : E))

theorem modelForm_modelVector (p q : KCone κ (AngSphere E)) :
    modelForm E κ (modelVector p) (modelVector q) = curvatureCosine κ (dist p q) := by
  have hp := p.exists_eq_mk.choose_spec
  have hq := q.exists_eq_mk.choose_spec
  conv_rhs => rw [hp, hq]
  rw [dist_mk_mk (radius_nonneg p) (sqrt_mul_radius_le p) (radius_nonneg q) (sqrt_mul_radius_le q),
    cs_sideDist (radius_nonneg p) (sqrt_mul_radius_le p) (radius_nonneg q) (sqrt_mul_radius_le q),
    cos_angDist_angSphere, modelForm_apply]
  simp only [modelVector, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Every vector `v` with `modelForm E κ v v = 1`, and with a positive first coordinate if `κ ≤ 0`,
represents a point of the cone. -/
theorem exists_modelVector_eq {v : ℝ × E} (h : modelForm E κ v v = 1) (hv : κ ≤ 0 → 0 < v.1) :
    ∃ p : KCone κ (AngSphere E), modelVector p = v := by
  rw [modelForm_apply, real_inner_self_eq_norm_sq, ← sq] at h
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_cs_sn_eq (norm_nonneg v.2) hv h
  obtain ⟨x, hx⟩ : ∃ x : AngSphere E, ‖v.2‖ • (x : E) = v.2 := by
    rcases eq_zero_or_exists_smul v.2 with h | ⟨r, x, -, h, h'⟩
    · exact ⟨Classical.arbitrary _, by rw [h, norm_zero, zero_smul]⟩
    · exact ⟨x, h ▸ h'⟩
  refine ⟨mk κ ρ x, Prod.ext ?_ ?_⟩
  · change curvatureCosine κ (radius (mk κ ρ x)) = _
    rw [radius_mk h1 h2, h3]
  · have h5 := (mk κ ρ x).exists_eq_mk.choose_spec
    simp only [modelVector]
    generalize (mk κ ρ x).exists_eq_mk.choose = y at h5 ⊢
    rw [radius_mk h1 h2] at h5 ⊢
    rcases ((mk_eq_mk_iff h1 h2 h1 h2).1 h5).2 with h6 | h6 | h6
    · rw [← hx, ← h4, h6, curvatureSine_zero_right, zero_smul, zero_smul]
    · rw [← hx, ← h4, (sn_eq_zero_iff h1 h2).2 (.inr h6), zero_smul, zero_smul]
    · rw [← edist_eq_zero.1 h6, h4, hx]

private theorem exists_modelVector_comb (p q : KCone κ (AngSphere E)) (s t : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : modelForm E κ (s • modelVector p + t • modelVector q)
      (s • modelVector p + t • modelVector q) = 1) :
    ∃ m : KCone κ (AngSphere E), modelVector m = s • modelVector p + t • modelVector q := by
  refine exists_modelVector_eq h fun hκ => ?_
  have h1 (p : KCone κ (AngSphere E)) : 0 < (modelVector p).1 :=
    cs_pos (radius_nonneg p) (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)
  have h2 := h1 p
  have h3 := h1 q
  have h4 : 0 ≤ (s • modelVector p + t • modelVector q).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    positivity
  rw [modelForm_apply, real_inner_self_eq_norm_sq] at h
  nlinarith [mul_nonneg (neg_nonneg.2 hκ) (sq_nonneg ‖(s • modelVector p + t • modelVector q).2‖)]

/-- **The cone over the unit sphere is the model space of curvature `κ`**: it has curvature at most
`κ` and at least `κ`, in the large. -/
theorem isCATSpace_and_isCBBSpace_angSphere (κ : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    IsCATSpace κ (KCone κ (AngSphere E)) ∧ IsCBBSpace κ (KCone κ (AngSphere E)) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · exact ⟨.of_isometryEquiv (euclideanEquiv E).symm, .of_isometryEquiv (euclideanEquiv E).symm⟩
  · exact isCATSpace_and_isCBBSpace_of_bilin hκ modelForm_modelVector sqrt_mul_dist_le
      exists_modelVector_comb

instance : IsCATSpace κ (KCone κ (AngSphere E)) := (isCATSpace_and_isCBBSpace_angSphere κ E).1
instance : IsCBBSpace κ (KCone κ (AngSphere E)) := (isCATSpace_and_isCBBSpace_angSphere κ E).2

/-- In the cone over the unit sphere the distance from a vertex of a triangle to a point of the
opposite side is the distance in the plane of curvature `κ`. -/
theorem dist_eq_cevianDist {x y z m : KCone κ (AngSphere E)}
    (hm : dist x m + dist m y = dist x y) (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    dist z m = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h := dist_eq_cevianDist_euclidean (x := euclideanEquiv E x) (y := euclideanEquiv E y)
      (z := euclideanEquiv E z) (m := euclideanEquiv E m)
    simp only [IsometryEquiv.dist_eq] at h
    exact h hm
  · exact dist_eq_cevianDist_of_bilin hκ modelForm_modelVector sqrt_mul_dist_le
      exists_modelVector_comb hm hp

end Model

end KCone

end TopComb.MetricCones
