module

public import TopComb.Rips.Angular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The geodesic metric on the unit sphere

The angular and chordal metrics give the same uniformity. The type synonym
`GeoSphere` uses the angular distance and retains the unit sphere's uniformity
and topology definitionally.
-/

noncomputable section

open Set Topology Filter TopComb TopComb.Examples InnerProductGeometry
open scoped Real Uniformity

namespace TopComb.Rips

/-- The unit sphere in dimension `n+1`, equipped below with geodesic distance. -/
def GeoSphere (n : ℕ) := Sphere n

namespace GeoSphere

variable {n : ℕ}

/-- The same point on the sphere with its Euclidean subspace metric. -/
def toSphere (x : GeoSphere n) : Sphere n := x

/-- Regard a point on the Euclidean unit sphere as a point of the geodesic sphere. -/
def ofSphere (x : Sphere n) : GeoSphere n := x

instance : InvolutiveNeg (GeoSphere n) := inferInstanceAs (InvolutiveNeg (Sphere n))
instance : Nonempty (GeoSphere n) := sphere_nonempty n

@[simp] theorem ofSphere_toSphere (x : GeoSphere n) : ofSphere x.toSphere = x := rfl
@[simp] theorem toSphere_ofSphere (x : Sphere n) : (ofSphere x).toSphere = x := rfl
@[simp] theorem toSphere_neg (x : GeoSphere n) : (-x).toSphere = -x.toSphere := rfl
@[simp] theorem ofSphere_neg (x : Sphere n) : ofSphere (-x) = -ofSphere x := rfl

theorem chord_sq_eq (x y : Sphere n) :
    dist x y ^ 2 = 2 - 2 * Real.cos (Rips.θ x y) := by
  change ‖x.val - y.val‖ ^ 2 = _
  rw [norm_sub_sq_real, Rips.unit, Rips.unit,
    inner_eq_cos_angle_of_norm_eq_one (Rips.unit x) (Rips.unit y)]
  unfold Rips.θ
  ring

theorem chord_eq_two_mul_sin (x y : Sphere n) :
    dist x y = 2 * Real.sin (Rips.θ x y / 2) := by
  have h := chord_sq_eq x y
  have ht := Real.cos_two_mul_eq_one_sub (Rips.θ x y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  have hn : 0 ≤ Rips.θ x y := angle_nonneg _ _
  have hp : Rips.θ x y ≤ Real.pi := angle_le_pi _ _
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Rips.θ x y / 2)
    (by linarith : Rips.θ x y / 2 ≤ Real.pi)
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem chord_le_theta (x y : Sphere n) : dist x y ≤ Rips.θ x y := by
  rw [chord_eq_two_mul_sin]
  have hn : 0 ≤ Rips.θ x y := angle_nonneg _ _
  linarith [Real.sin_le (by linarith : 0 ≤ Rips.θ x y / 2)]

theorem theta_le_mul_chord (x y : Sphere n) : Rips.θ x y ≤ Real.pi / 2 * dist x y := by
  have hn : 0 ≤ Rips.θ x y := angle_nonneg _ _
  have hp : Rips.θ x y ≤ Real.pi := angle_le_pi _ _
  have h : Rips.θ x y / Real.pi ≤ Real.sin (Rips.θ x y / 2) := by
    simpa using Real.mul_le_sin (by linarith : 0 ≤ Rips.θ x y / 2) (by linarith : Rips.θ x y / 2 ≤ Real.pi / 2)
  rw [chord_eq_two_mul_sin]
  linarith [(div_le_iff₀ Real.pi_pos).mp h]

theorem theta_eq_zero_iff (x y : Sphere n) : Rips.θ x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact dist_le_zero.mp ((chord_le_theta x y).trans_eq h)
  · rintro rfl
    exact Rips.self _

@[instance_reducible] def angleMetric (n : ℕ) : MetricSpace (Sphere n) where
  dist := Rips.θ
  dist_self := Rips.self
  dist_comm := Rips.comm
  dist_triangle := Rips.triangle
  eq_of_dist_eq_zero := (theta_eq_zero_iff _ _).mp

theorem uniformity_eq (n : ℕ) :
    𝓤 (Sphere n) = 𝓤[(angleMetric n).toUniformSpace] := by
  have hc := Metric.uniformity_basis_dist (α := Sphere n)
  have ha := @Metric.uniformity_basis_dist (Sphere n) (angleMetric n).toPseudoMetricSpace
  apply le_antisymm
  · apply (hc.le_basis_iff ha).mpr
    intro ε hε
    refine ⟨ε / (Real.pi / 2), by positivity, ?_⟩
    rintro ⟨x,y⟩ h
    exact (theta_le_mul_chord x y).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < Real.pi / 2)).mp h)
  · apply (ha.le_basis_iff hc).mpr
    exact fun ε hε => ⟨ε, hε, fun ⟨x,y⟩ h => (chord_le_theta x y).trans_lt h⟩

instance : MetricSpace (GeoSphere n) :=
  (angleMetric n).replaceUniformity (uniformity_eq n)

instance : CompactSpace (GeoSphere n) := inferInstanceAs (CompactSpace (Sphere n))

theorem dist_eq_theta (x y : GeoSphere n) : dist x y = Rips.θ x.toSphere y.toSphere := rfl

theorem dist_le_pi (x y : GeoSphere n) : dist x y ≤ Real.pi := angle_le_pi _ _

theorem dist_neg_left (x y : GeoSphere n) : dist (-x) y = Real.pi - dist x y :=
  Rips.neg_left _ _

theorem dist_neg_right (x y : GeoSphere n) : dist x (-y) = Real.pi - dist x y :=
  Rips.neg_right _ _

@[simp] theorem dist_neg_neg (x y : GeoSphere n) : dist (-x) (-y) = dist x y :=
  Rips.neg_both _ _

@[simp] theorem dist_self_neg (x : GeoSphere n) : dist x (-x) = Real.pi := by
  rw [dist_neg_right, dist_self, sub_zero]

theorem isometry_neg : Isometry (fun x : GeoSphere n => -x) :=
  Isometry.of_dist_eq dist_neg_neg

theorem diam_univ (n : ℕ) : Metric.diam (univ : Set (GeoSphere n)) = Real.pi := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le Real.pi_pos.le
    (fun x _ y _ => dist_le_pi x y)) ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty (GeoSphere n))
  simpa using Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ (-x))

/-- Changing between the chordal and angular metrics preserves the topology. -/
def homeomorph (n : ℕ) : GeoSphere n ≃ₜ Sphere n where
  toFun := toSphere
  invFun := ofSphere
  left_inv := ofSphere_toSphere
  right_inv := toSphere_ofSphere
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

end GeoSphere
end TopComb.Rips
