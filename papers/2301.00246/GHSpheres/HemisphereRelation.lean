module

public import GHSpheres.HemisphereData
public import TopComb.Rips.Critical.GeoSphere
public import GHSpheres.BoundedStretch

@[expose] public section

/-! # The antipodally extended hemisphere correspondence -/

namespace GHSpheres.HemisphereGeometry

open TopComb.Rips

open TopComb Real
open scoped ENNReal

variable {n : ℕ} (G : HemisphereGeometry n)

/-- In the equatorial belt, relate each point to a nearby equatorial point.
In the polar cap, use the nearby members of the landmark set. -/
def upper (y : Rips.S n) (x : Rips.S (n+1)) : Prop :=
  (π/3 < Rips.θ x G.pole ∧ Rips.θ x G.pole ≤ π/2 ∧ Rips.θ x (G.equator y) ≤ π/6) ∨
  (Rips.θ x G.pole ≤ π/3 ∧ y ∈ G.landmarks ∧ Rips.θ x (G.equator y) ≤ π/2)

/-- Extend the upper-hemisphere relation simultaneously by both antipodes. -/
def related (y : Rips.S n) (x : Rips.S (n+1)) : Prop := G.upper y x ∨ G.upper (-y) (-x)

private theorem upper_total (x : Rips.S (n+1)) (h : Rips.θ x G.pole ≤ π/2) : ∃ y, G.upper y x := by
  by_cases cap : Rips.θ x G.pole ≤ π/3
  · obtain ⟨y, mark, near⟩ := G.cap x cap
    exact ⟨y, Or.inr ⟨cap, mark, near⟩⟩
  · obtain ⟨y, near⟩ := G.belt x (lt_of_not_ge cap) h
    exact ⟨y, Or.inl ⟨lt_of_not_ge cap, h, near⟩⟩

theorem related_left_total (y : Rips.S n) : ∃ x, G.related y x := by
  refine ⟨G.equator y, Or.inl (Or.inl ?_)⟩
  rw [G.equator_pole, Rips.self]
  exact ⟨by linarith [pi_pos], le_rfl, by linarith [pi_pos]⟩

theorem related_right_total (x : Rips.S (n+1)) : ∃ y, G.related y x := by
  by_cases h : Rips.θ x G.pole ≤ π/2
  · obtain ⟨y, hy⟩ := G.upper_total x h
    exact ⟨y, Or.inl hy⟩
  · have hneg : Rips.θ (-x) G.pole ≤ π/2 := by rw [Rips.neg_left]; linarith
    obtain ⟨y, hy⟩ := G.upper_total (-x) hneg
    exact ⟨-y, Or.inr (by simpa only [neg_neg] using hy)⟩

private theorem stretch (x x' : Rips.S (n+1)) (y y' : Rips.S n) :
    |Rips.θ y y' - Rips.θ x x'| ≤ Rips.θ x (G.equator y) + Rips.θ x' (G.equator y') := by
  let e (z : GeoSphere n) := GeoSphere.ofSphere (G.equator z.toSphere)
  have isometry : Isometry e := Isometry.of_dist_eq fun a b => G.equator_dist a.toSphere b.toSphere
  rw [abs_sub_comm]
  exact displacement_bound isometry (GeoSphere.ofSphere x) (GeoSphere.ofSphere x')
    (GeoSphere.ofSphere y) (GeoSphere.ofSphere y')

/-- The belt and the mixed cases follow from a displacement estimate at each
endpoint. When both endpoints are in the cap, each of the two distances is at
most 2π/3. -/
theorem upper_error {x x' : Rips.S (n+1)} {y y' : Rips.S n} (hy : G.upper y x) (hy' : G.upper y' x') :
    |Rips.θ y y' - Rips.θ x x'| ≤ 2*π/3 := by
  have four := G.stretch x x' y y'
  rcases hy with ⟨_, _, near⟩ | ⟨rad, marker, near⟩ <;> rcases hy' with ⟨_, _, near'⟩ | ⟨rad', marker', near'⟩
  · linarith [pi_pos]
  · linarith
  · linarith
  · have cap := Rips.triangle x G.pole x'
    rw [Rips.comm G.pole x'] at cap
    have labels := G.landmark_dist y marker y' marker'
    have small : 0 ≤ Rips.θ y y' := InnerProductGeometry.angle_nonneg _ _
    have large : 0 ≤ Rips.θ x x' := InnerProductGeometry.angle_nonneg _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Simultaneous antipodal extension preserves the same absolute distortion. -/
theorem related_error {x x' : Rips.S (n+1)} {y y' : Rips.S n} (hy : G.related y x) (hy' : G.related y' x') :
    |Rips.θ y y' - Rips.θ x x'| ≤ 2*π/3 := by
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · exact G.upper_error hy hy'
  · have h := G.upper_error hy hy'
    rw [Rips.neg_right, Rips.neg_right] at h
    rw [abs_sub_comm, show Rips.θ x x' - Rips.θ y y' = (π - Rips.θ y y') - (π - Rips.θ x x') by ring]
    exact h
  · have h := G.upper_error hy hy'
    rw [Rips.neg_left, Rips.neg_left] at h
    rw [abs_sub_comm, show Rips.θ x x' - Rips.θ y y' = (π - Rips.θ y y') - (π - Rips.θ x x') by ring]
    exact h
  · simpa only [Rips.neg_both] using G.upper_error hy hy'

include G

/-- The geodesic spheres admit a surjective relation of distortion at most
2π/3. No continuity or choice of a nearest landmark is required. -/
theorem exists_correspondence :
    ∃ R : Set (GeoSphere n × GeoSphere (n+1)), Metric.IsCorrespondence R ∧
      Metric.edistortion R ≤ ENNReal.ofReal (2*π/3) := by
  let R : Set (GeoSphere n × GeoSphere (n+1)) := {p | G.related p.1.toSphere p.2.toSphere}
  refine ⟨R, ⟨?_, ?_⟩, Metric.edistortion_le_iff.mpr ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := G.related_left_total y.toSphere
    exact ⟨GeoSphere.ofSphere x, hx⟩
  · intro x
    obtain ⟨y, hy⟩ := G.related_right_total x.toSphere
    exact ⟨GeoSphere.ofSphere y, hy⟩
  · rintro ⟨y,x⟩ h ⟨y',x'⟩ h'
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (G.related_error h h')

/-- The correspondence bound in the normalization of Mathlib's
Gromov–Hausdorff distance. -/
theorem two_ghDist_le :
    2 * GromovHausdorff.ghDist (GeoSphere n) (GeoSphere (n+1)) ≤ 2*π/3 := by
  obtain ⟨R, hR, bound⟩ := G.exists_correspondence
  have finite := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π/3), ← Metric.distortion_def] at finite
  linarith [GromovHausdorff.ghDist_le_half_distortion hR]

end GHSpheres.HemisphereGeometry
