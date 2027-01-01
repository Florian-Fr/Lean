module

public import TopComb.RipsOperations.Upper
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Concrete metrics on round spheres and real projective spaces

The spherical distance is the angle between unit vectors. The projective
distance is twice the angle between unoriented lines. Compactness identifies
the resulting topologies with the usual sphere and antipodal quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace TauCeti Topology
open TauCeti.RealProjectiveSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {n : ℕ}

/-- A unit sphere equipped below with its intrinsic length metric. -/
structure ArcSphere (n : ℕ) where
  /-- The underlying unit vector. -/
  vec : Surface n

/-- A real projective space equipped below with the quotient metric at radius two. -/
structure ArcProjective (n : ℕ) where
  /-- The underlying line. -/
  line : RealProjectiveSpace n

/-- Angular separation on the unit sphere. -/
def separationAngle (x y : Surface n) := arccos ⟪x.val, y.val⟫

theorem separationAngle_triangle (x y z : Surface n) :
    separationAngle x z ≤ separationAngle x y + separationAngle y z := by
  simpa only [separationAngle, InnerProductGeometry.angle, unit_norm, one_mul, div_one] using
    InnerProductGeometry.angle_le_angle_add_angle x.val y.val z.val

theorem separationAngle_eq_zero (x y : Surface n) (h : separationAngle x y = 0) : x = y := by
  rw [separationAngle, arccos_eq_zero] at h
  apply Subtype.ext
  have he := norm_sub_sq_real x.val y.val
  rw [unit_norm, unit_norm] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖x.val - y.val‖]

instance : MetricSpace (ArcSphere n) where
  dist x y := separationAngle x.vec y.vec
  dist_self x := by simp [separationAngle]
  dist_comm x y := by rw [separationAngle, separationAngle, real_inner_comm]
  dist_triangle x y z := separationAngle_triangle _ _ _
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg ArcSphere.mk (separationAngle_eq_zero x y h)

/-- Identification of the round sphere with the usual sphere. -/
def ArcSphere.model (n : ℕ) : Round (ArcSphere n) n := by
  let e : Surface n ≃ ArcSphere n := ⟨ArcSphere.mk, ArcSphere.vec, fun _ => rfl, fun _ => rfl⟩
  have he : Continuous e := by
    apply Metric.continuous_iff'.mpr
    intro y ε hε
    have hc : Continuous (fun x => separationAngle x y) := by unfold separationAngle; fun_prop
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simpa [separationAngle, unit_self]
  exact ⟨he.homeoOfEquivCompactToT2.symm, fun _ _ => rfl⟩

/-- Twice the least angle between representatives of two lines. -/
def lineAngle (x y : RealProjectiveSpace n) := 2 * arccos |⟪(rep x).val, (rep y).val⟫|

theorem lineAngle_rep (x y : Surface n) :
    lineAngle (RealProjectiveSpace.mk n x) (RealProjectiveSpace.mk n y) =
      2 * arccos |⟪x.val, y.val⟫| := by
  unfold lineAngle
  rcases rep_mk x with hx | hx <;> rcases rep_mk y with hy | hy <;> simp [hx, hy]

theorem lineAngle_comm (x y : RealProjectiveSpace n) : lineAngle x y = lineAngle y x := by
  rw [lineAngle, lineAngle, real_inner_comm]

theorem lineAngle_facing (x y : RealProjectiveSpace n) :
    lineAngle x y = 2 * separationAngle (rep x) (facing (rep x) y) := by
  rw [separationAngle, inner_facing, lineAngle]

theorem lineAngle_triangle (x y z : RealProjectiveSpace n) :
    lineAngle x z ≤ lineAngle x y + lineAngle y z := by
  let u := facing (rep y) x
  let v := facing (rep y) z
  have he : lineAngle x z = 2 * arccos |⟪u.val, v.val⟫| := by
    have h := lineAngle_rep u v
    rwa [show RealProjectiveSpace.mk n u = x from mk_facing _ _,
      show RealProjectiveSpace.mk n v = z from mk_facing _ _] at h
  rw [he, lineAngle_comm x y, lineAngle_facing y x, lineAngle_facing y z]
  change _ ≤ 2 * separationAngle (rep y) u + 2 * separationAngle (rep y) v
  have hc := separationAngle_triangle u (rep y) v
  have hl : arccos |⟪u.val, v.val⟫| ≤ separationAngle u v :=
    arccos_le_arccos (le_abs_self _)
  have hs : separationAngle u (rep y) = separationAngle (rep y) u := by
    rw [separationAngle, separationAngle, real_inner_comm]
  linarith

theorem lineAngle_eq_zero (x y : RealProjectiveSpace n) (h : lineAngle x y = 0) : x = y := by
  rw [lineAngle_facing] at h
  have he := separationAngle_eq_zero (rep x) (facing (rep x) y) (by linarith)
  exact (mk_rep x).symm.trans ((congrArg (RealProjectiveSpace.mk n) he).trans (mk_facing _ _))

instance : MetricSpace (ArcProjective n) where
  dist x y := lineAngle x.line y.line
  dist_self x := by simp [lineAngle]
  dist_comm x y := lineAngle_comm _ _
  dist_triangle x y z := lineAngle_triangle _ _ _
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg ArcProjective.mk (lineAngle_eq_zero x y h)

/-- The antipodal quotient with the specified scaled distance. -/
def ArcProjective.model (n : ℕ) : Projective (ArcProjective n) n := by
  let e : RealProjectiveSpace n ≃ ArcProjective n :=
    ⟨ArcProjective.mk, ArcProjective.line, fun _ => rfl, fun _ => rfl⟩
  have he : Continuous e := by
    apply (isQuotientMap_mk n).continuous_iff.mpr
    apply Metric.continuous_iff'.mpr
    intro y ε hε
    have hc : Continuous (fun x : Surface n => 2 * arccos |⟪x.val, y.val⟫|) := by fun_prop
    have hp := hc.continuousAt (x := y) |>.eventually
      (gt_mem_nhds (show 2 * arccos |⟪y.val, y.val⟫| < ε by simpa [unit_self]))
    exact hp.mono fun x hx => (lineAngle_rep x y).trans_lt hx
  exact ⟨he.homeoOfEquivCompactToT2.symm, lineAngle_rep⟩

end TopComb.RipsOperations
