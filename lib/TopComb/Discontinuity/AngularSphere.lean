module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Modulus

@[expose] public section

/-!
# Angular unit spheres

The unit sphere of a real inner product space carries its geodesic metric while retaining the
topology and uniformity of the norm metric. Normalization and linear isometries respect these
structures. This is the sphere metric used for the moduli of discontinuity in arXiv:2511.07636.
-/

noncomputable section

open Set Topology Filter InnerProductGeometry
open scoped Real Uniformity

namespace TopComb.Discontinuity

/-- The unit sphere with geodesic distance. -/
def AngSphere (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

namespace AngSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

instance : CoeOut (AngSphere E) E := ⟨fun x => x.val⟩

/-- Regard an angular unit vector as a point of the sphere with its norm metric. -/
def toSphere (x : AngSphere E) : Metric.sphere (0 : E) 1 := x

/-- Regard a point of the unit sphere as an angular unit vector. -/
def ofSphere (x : Metric.sphere (0 : E) 1) : AngSphere E := x

@[simp] theorem ofSphere_toSphere (x : AngSphere E) : ofSphere x.toSphere = x := rfl
@[simp] theorem toSphere_ofSphere (x : Metric.sphere (0 : E) 1) :
    (ofSphere x).toSphere = x := rfl
@[simp] theorem coe_toSphere (x : AngSphere E) : (x.toSphere : E) = x := rfl
@[simp] theorem coe_ofSphere (x : Metric.sphere (0 : E) 1) : (ofSphere x : E) = x := rfl

@[ext] theorem ext {x y : AngSphere E} (h : (x : E) = y) : x = y := Subtype.ext h

@[simp] theorem coe_norm (x : AngSphere E) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

theorem coe_ne_zero (x : AngSphere E) : (x : E) ≠ 0 := by
  intro h
  simpa [h] using coe_norm x

instance : InvolutiveNeg (AngSphere E) :=
  inferInstanceAs (InvolutiveNeg (Metric.sphere (0 : E) 1))

@[simp] theorem coe_neg (x : AngSphere E) : ((-x : AngSphere E) : E) = -(x : E) := rfl
@[simp] theorem toSphere_neg (x : AngSphere E) : (-x).toSphere = -x.toSphere := rfl
@[simp] theorem ofSphere_neg (x : Metric.sphere (0 : E) 1) :
    ofSphere (-x) = -ofSphere x := rfl

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

theorem chord_sq_eq (x y : Metric.sphere (0 : E) 1) :
    dist x y ^ 2 = 2 - 2 * Real.cos (angle (x : E) y) := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hx, hy,
    inner_eq_cos_angle_of_norm_eq_one hx hy]
  ring

theorem chord_eq_two_mul_sin (x y : Metric.sphere (0 : E) 1) :
    dist x y = 2 * Real.sin (angle (x : E) y / 2) := by
  have h := chord_sq_eq x y
  have ht := Real.cos_two_mul_eq_one_sub (angle (x : E) y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  have hn := angle_nonneg (x : E) y
  have hp := angle_le_pi (x : E) y
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0 ≤ angle (x : E) y / 2)
    (by linarith : angle (x : E) y / 2 ≤ Real.pi)
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem chord_le_angle (x y : Metric.sphere (0 : E) 1) :
    dist x y ≤ angle (x : E) y := by
  rw [chord_eq_two_mul_sin]
  have hn := angle_nonneg (x : E) y
  linarith [Real.sin_le (by linarith : 0 ≤ angle (x : E) y / 2)]

theorem angle_le_mul_chord (x y : Metric.sphere (0 : E) 1) :
    angle (x : E) y ≤ Real.pi / 2 * dist x y := by
  have hn := angle_nonneg (x : E) y
  have hp := angle_le_pi (x : E) y
  have h : angle (x : E) y / Real.pi ≤ Real.sin (angle (x : E) y / 2) := by
    simpa using Real.mul_le_sin (by linarith : 0 ≤ angle (x : E) y / 2)
      (by linarith : angle (x : E) y / 2 ≤ Real.pi / 2)
  rw [chord_eq_two_mul_sin]
  linarith [(div_le_iff₀ Real.pi_pos).mp h]

theorem angle_eq_zero_iff (x y : Metric.sphere (0 : E) 1) :
    angle (x : E) y = 0 ↔ x = y := by
  constructor
  · intro h
    exact dist_le_zero.mp ((chord_le_angle x y).trans_eq h)
  · rintro rfl
    exact angle_self (coe_ne_zero (ofSphere x))

@[instance_reducible] def angleMetric (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : MetricSpace (Metric.sphere (0 : E) 1) where
  dist x y := angle (x : E) y
  dist_self x := angle_self (coe_ne_zero (ofSphere x))
  dist_comm x y := angle_comm (x : E) y
  dist_triangle x y z := angle_le_angle_add_angle (x : E) y z
  eq_of_dist_eq_zero := (angle_eq_zero_iff _ _).mp

theorem uniformity_eq :
    𝓤 (Metric.sphere (0 : E) 1) = 𝓤[(angleMetric E).toUniformSpace] := by
  have hc := Metric.uniformity_basis_dist (α := Metric.sphere (0 : E) 1)
  have ha := @Metric.uniformity_basis_dist (Metric.sphere (0 : E) 1)
    (angleMetric E).toPseudoMetricSpace
  apply le_antisymm
  · apply (hc.le_basis_iff ha).mpr
    intro ε hε
    refine ⟨ε / (Real.pi / 2), by positivity, ?_⟩
    rintro ⟨x, y⟩ h
    exact (angle_le_mul_chord x y).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < Real.pi / 2)).mp h)
  · apply (ha.le_basis_iff hc).mpr
    exact fun ε hε => ⟨ε, hε, fun ⟨x, y⟩ h => (chord_le_angle x y).trans_lt h⟩

instance : MetricSpace (AngSphere E) := (angleMetric E).replaceUniformity uniformity_eq

instance [FiniteDimensional ℝ E] : CompactSpace (AngSphere E) :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : E) 1))

theorem dist_eq_angle (x y : AngSphere E) : dist x y = angle (x : E) y := rfl

theorem dist_eq_arccos (x y : AngSphere E) :
    dist x y = Real.arccos (inner ℝ (x : E) y) := by
  simp [dist_eq_angle, angle]

theorem dist_le_pi (x y : AngSphere E) : dist x y ≤ Real.pi := angle_le_pi _ _

theorem dist_neg_left (x y : AngSphere E) : dist (-x) y = Real.pi - dist x y :=
  angle_neg_left _ _

theorem dist_neg_right (x y : AngSphere E) : dist x (-y) = Real.pi - dist x y :=
  angle_neg_right _ _

@[simp] theorem dist_neg_neg (x y : AngSphere E) : dist (-x) (-y) = dist x y :=
  angle_neg_neg _ _

@[simp] theorem dist_self_neg (x : AngSphere E) : dist x (-x) = Real.pi := by
  rw [dist_neg_right, dist_self, sub_zero]

theorem isometry_neg : Isometry (fun x : AngSphere E => -x) :=
  Isometry.of_dist_eq dist_neg_neg

instance : ContinuousNeg (AngSphere E) := ⟨isometry_neg.continuous⟩

/-- Angular and norm metrics induce the same topology on the unit sphere. -/
def homeomorph : AngSphere E ≃ₜ Metric.sphere (0 : E) 1 where
  toFun := toSphere
  invFun := ofSphere
  left_inv := ofSphere_toSphere
  right_inv := toSphere_ofSphere
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

theorem continuous_coe : Continuous (fun x : AngSphere E => (x : E)) :=
  continuous_subtype_val

/-- Radial projection of a nonzero vector to the angular unit sphere. -/
def normalize (x : E) (hx : x ≠ 0) : AngSphere E :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp] theorem coe_normalize (x : E) (hx : x ≠ 0) :
    (normalize x hx : E) = ‖x‖⁻¹ • x := rfl

@[simp] theorem normalize_coe (x : AngSphere E) : normalize (x : E) x.coe_ne_zero = x := by
  apply ext
  simp

@[simp] theorem normalize_neg (x : E) (hx : x ≠ 0) :
    normalize (-x) (neg_ne_zero.mpr hx) = -normalize x hx := by
  apply ext
  simp

theorem continuous_normalize :
    Continuous (fun x : {x : E // x ≠ 0} => normalize (x : E) x.property) := by
  change Continuous (fun x : {x : E // x ≠ 0} =>
    (⟨‖(x : E)‖⁻¹ • (x : E), _⟩ : Metric.sphere (0 : E) 1))
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.norm.inv₀
    (fun x => norm_ne_zero_iff.mpr x.property)).smul continuous_subtype_val

/-- A linear isometry acts by an isometry on angular unit spheres. -/
def map (e : E →ₗᵢ[ℝ] F) (x : AngSphere E) : AngSphere F :=
  ⟨e (x : E), by rw [mem_sphere_zero_iff_norm, e.norm_map, coe_norm]⟩

@[simp] theorem coe_map (e : E →ₗᵢ[ℝ] F) (x : AngSphere E) :
    (map e x : F) = e (x : E) := rfl

theorem isometry_map (e : E →ₗᵢ[ℝ] F) : Isometry (map e) := by
  apply Isometry.of_dist_eq
  intro x y
  exact e.angle_map _ _

@[simp] theorem map_neg (e : E →ₗᵢ[ℝ] F) (x : AngSphere E) : map e (-x) = -map e x := by
  apply ext
  exact e.map_neg _

theorem normalize_map (e : E →ₗᵢ[ℝ] F) (x : E) (hx : x ≠ 0) :
    normalize (e x) (fun h => hx (e.injective (h.trans e.map_zero.symm))) =
      map e (normalize x hx) := by
  apply ext
  simp [e.norm_map]

/-- A linear isometric equivalence identifies the corresponding angular unit spheres. -/
def mapEquiv (e : E ≃ₗᵢ[ℝ] F) : AngSphere E ≃ᵢ AngSphere F where
  toFun := map e.toLinearIsometry
  invFun := map e.symm.toLinearIsometry
  left_inv x := by apply ext; exact e.symm_apply_apply _
  right_inv x := by apply ext; exact e.apply_symm_apply _
  isometry_toFun := isometry_map _

/-- The angular sphere agrees isometrically with the geodesic sphere in Euclidean space. -/
def geoSphereIsometry (n : ℕ) :
    Rips.GeoSphere n ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun x := ofSphere x.toSphere
  invFun x := Rips.GeoSphere.ofSphere x.toSphere
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

@[simp] theorem geoSphereIsometry_neg (n : ℕ) (x : Rips.GeoSphere n) :
    geoSphereIsometry n (-x) = -geoSphereIsometry n x := rfl

end AngSphere

/-- Postcomposition by an isometry preserves the modulus of discontinuity. -/
theorem modDisc_comp_isometry {X Y Z : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] (f : X → Y) {e : Y → Z}
    (he : Isometry e) : Rips.modDisc (e ∘ f) = Rips.modDisc f := by
  unfold Rips.modDisc
  simp_rw [Set.image_comp, he.ediam_image]

end TopComb.Discontinuity
