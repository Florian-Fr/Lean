module

public import TopComb.HadamardSpaces.DistanceFunctions
public import TopComb.LengthSpaces.Angles
import Mathlib.Tactic.Ring

/-!
# The projection onto a convex set

Let `C` be a nonempty complete convex set in a CAT(0) space. Every point `x` has exactly one nearest
point in `C`; `nearestPoint C x` is this point.

* `eq_nearestPoint_iff`: `p ∈ C` is the nearest point of `x` if and only if
  `d(x, p)² + d(p, y)² ≤ d(x, y)²` for all `y ∈ C`, that is, if the comparison angle at `p` in the
  triangle `x p y` is at least `π / 2`.
* `pi_div_two_le_upperAngle_nearestPoint`: a shortest path from the nearest point `p` to `x` and a
  shortest path from `p` to a point of `C` form an angle of at least `π / 2`.
* `lipschitzWith_nearestPoint`: the projection does not increase distances.
* `nearestPoint_eq_of_between`: all points between `x` and its projection have the same projection.
* `dist_nearestPoint_nearestPoint_sq_le`: the four point inequality for two points and their
  projections.
* `nearestPoint_isometryEquiv`: the projection commutes with the isometries that preserve `C`.

The existence of the projection is `TopComb.LengthSpaces.exists_projection`. Compare M. Bridson, A.
Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.2.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.HadamardSpaces

variable {X : Type*} [MetricSpace X] {C : Set X} {x y p : X}

open scoped Classical in
/-- The point of `C` nearest to `x`. If there is no nearest point, the value is `x`. -/
noncomputable def nearestPoint (C : Set X) (x : X) : X :=
  if h : ∃ p, p ∈ C ∧ IsMinOn (dist x) C p then h.choose else x

variable [IsCATZeroSpace X]

theorem nearestPoint_spec (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty) (x : X) :
    nearestPoint C x ∈ C ∧ IsMinOn (dist x) C (nearestPoint C x) := by
  have h := (existsUnique_isMinOn_dist hC hcomp hne x).exists
  rw [nearestPoint, dite_eq_left h]
  exact h.choose_spec

theorem nearestPoint_mem (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty) (x : X) :
    nearestPoint C x ∈ C := (nearestPoint_spec hC hcomp hne x).1

/-- The distance from the nearest point is the distance from the set. -/
theorem dist_nearestPoint (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty) (x : X) :
    dist x (nearestPoint C x) = infDist x C :=
  have h := nearestPoint_spec hC hcomp hne x
  le_antisymm ((le_infDist hne).2 fun _ hy => h.2 hy) (infDist_le_dist_of_mem h.1)

/-- The angle at the nearest point is at least `π / 2`, in terms of distances. -/
theorem dist_nearestPoint_sq_add_le (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty)
    (x : X) (hy : y ∈ C) :
    dist x (nearestPoint C x) ^ 2 + dist (nearestPoint C x) y ^ 2 ≤ dist x y ^ 2 :=
  have h := nearestPoint_spec hC hcomp hne x
  dist_sq_add_dist_sq_le_of_isMinOn hC h.1 h.2 hy

/-- **Characterization of the nearest point**: a point `p` of `C` is the nearest point of `x` if and
only if `d(x, p)² + d(p, y)² ≤ d(x, y)²` for all `y` in `C`. -/
theorem eq_nearestPoint_iff (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty)
    (hp : p ∈ C) :
    p = nearestPoint C x ↔ ∀ y ∈ C, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  refine ⟨fun h y hy => h ▸ dist_nearestPoint_sq_add_le hC hcomp hne x hy, fun h => ?_⟩
  refine (existsUnique_isMinOn_dist hC hcomp hne x).unique ⟨hp, fun y hy => ?_⟩
    (nearestPoint_spec hC hcomp hne x)
  exact le_of_sq_le_sq (by linarith [h y hy, sq_nonneg (dist p y)]) dist_nonneg

/-- The projection is the identity on `C`. -/
theorem nearestPoint_of_mem (hC : IsGeodConvex C) (hcomp : IsComplete C) (hx : x ∈ C) :
    nearestPoint C x = x :=
  ((eq_nearestPoint_iff hC hcomp ⟨x, hx⟩ hx).2 fun y _ => by simp).symm

/-- **Two points and their projections**: the squares of the diagonals of the quadrilateral formed
by `x`, `y` and their projections `p`, `q` satisfy
`d(x, p)² + 2 d(p, q)² + d(y, q)² ≤ d(x, q)² + d(y, p)²`. -/
theorem dist_nearestPoint_nearestPoint_sq_le (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) (x y : X) :
    dist x (nearestPoint C x) ^ 2 + 2 * dist (nearestPoint C x) (nearestPoint C y) ^ 2 +
      dist y (nearestPoint C y) ^ 2 ≤
        dist x (nearestPoint C y) ^ 2 + dist y (nearestPoint C x) ^ 2 := by
  have h1 := dist_nearestPoint_sq_add_le hC hcomp hne x (nearestPoint_mem hC hcomp hne y)
  have h2 := dist_nearestPoint_sq_add_le hC hcomp hne y (nearestPoint_mem hC hcomp hne x)
  rw [dist_comm (nearestPoint C y) (nearestPoint C x)] at h2
  linarith

/-- **The projection does not increase distances.** -/
theorem lipschitzWith_nearestPoint (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty) :
    LipschitzWith 1 (nearestPoint C) := by
  obtain ⟨P, hP, -, hd, -, hL⟩ := exists_projection hC hcomp hne
  have : nearestPoint C = P := funext fun x =>
    (existsUnique_isMinOn_dist hC hcomp hne x).unique (nearestPoint_spec hC hcomp hne x)
      ⟨hP x, fun y hy => (hd x).trans_le (infDist_le_dist_of_mem hy)⟩
  exact this ▸ hL

/-- **All points between `x` and its projection have the same projection.** -/
theorem nearestPoint_eq_of_between (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty)
    {z : X} (hz : dist x z + dist z (nearestPoint C x) = dist x (nearestPoint C x)) :
    nearestPoint C z = nearestPoint C x := by
  have h := nearestPoint_spec hC hcomp hne x
  refine (existsUnique_isMinOn_dist hC hcomp hne z).unique (nearestPoint_spec hC hcomp hne z)
    ⟨h.1, fun y hy => ?_⟩
  have h1 : dist x (nearestPoint C x) ≤ dist x y := h.2 hy
  change dist z (nearestPoint C x) ≤ dist z y
  linarith [dist_triangle x z y]

/-- A triangle with `a² + b² ≤ c²` has an angle of at least `π / 2` opposite `c`. -/
private theorem pi_div_two_le_compAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsModelTriangle 0 a b c) (hc : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    Real.pi / 2 ≤ compAngle 0 a b c := by
  by_contra! hlt
  have h1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [compAngle_nonneg 0 a b c, Real.pi_pos], hlt⟩
  rw [h.cos_compAngle_zero ha hb, div_pos_iff_of_pos_right (by positivity)] at h1
  linarith

/-- **The angle at the nearest point**: let `p` be the nearest point of `x` in `C`, and `y ∈ C`,
where `x ≠ p` and `y ≠ p`. Shortest paths from `p` to `x` and from `p` to `y` form an angle of at
least `π / 2`. -/
theorem pi_div_two_le_upperAngle_nearestPoint (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) {γ η : ℝ → X} (hy : y ∈ C) (hx : x ≠ nearestPoint C x)
    (hy' : y ≠ nearestPoint C x) (hγ : IsGeodesicSegment γ (nearestPoint C x) x)
    (hη : IsGeodesicSegment η (nearestPoint C x) y) : Real.pi / 2 ≤ upperAngle γ η := by
  have hp := nearestPoint_mem hC hcomp hne x
  have key : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), Real.pi / 2 ≤ compAngleAt 0 γ η q := by
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)] with q hq
    obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hq
    have m1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨h1.le, h1'.le⟩
    have m2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨h2.le, h2'.le⟩
    -- the point `γ q.1` has the same nearest point
    have h3 : nearestPoint C (γ q.1) = nearestPoint C x :=
      nearestPoint_eq_of_between hC hcomp hne (by
        linarith [hγ.dist_add_dist m1, dist_comm x (γ q.1), dist_comm x (nearestPoint C x),
          dist_comm (γ q.1) (nearestPoint C x)])
    have h4 := dist_nearestPoint_sq_add_le hC hcomp hne (γ q.1) (hC.apply_mem hη hp hy m2)
    rw [h3, dist_comm (γ q.1) (nearestPoint C x)] at h4
    rw [compAngleAt, hγ.source, hη.source]
    refine pi_div_two_le_compAngle ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ h4
    · rw [hγ.dist_source_apply m1]
      exact mul_pos h1 (dist_pos.2 hx.symm)
    · rw [hη.dist_source_apply m2]
      exact mul_pos h2 (dist_pos.2 hy'.symm)
    · exact dist_triangle_right _ _ (η q.2)
    · exact dist_triangle _ (γ q.1) _
    · exact dist_triangle_left _ _ _
    · rw [Real.sqrt_zero, zero_mul]
      exact Real.two_pi_pos
  exact le_limsup_of_frequently_le key.frequently
    (isBoundedUnder_of ⟨Real.pi, compAngleAt_le_pi 0 γ η⟩)

/-- **The projection commutes with the isometries that preserve `C`.** -/
theorem nearestPoint_isometryEquiv (hC : IsGeodConvex C) (hcomp : IsComplete C) (hne : C.Nonempty)
    (g : X ≃ᵢ X) (hg : g '' C = C) (x : X) : nearestPoint C (g x) = g (nearestPoint C x) := by
  have h := nearestPoint_spec hC hcomp hne x
  refine (existsUnique_isMinOn_dist hC hcomp hne (g x)).unique (nearestPoint_spec hC hcomp hne _)
    ⟨hg.subset (mem_image_of_mem g h.1), fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hg.superset hy
  change dist (g x) (g _) ≤ dist (g x) (g z)
  rw [g.dist_eq, g.dist_eq]
  exact h.2 hz

/-- If a function does not increase under the projection onto `C`, then its minimum points on `C`
are minimum points on the whole space. -/
theorem isMinOn_univ_of_nearestPoint_le (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) {f : X → ℝ} (h : ∀ x, f (nearestPoint C x) ≤ f x) (hp : IsMinOn f C p) :
    IsMinOn f univ p := fun x _ => (hp (nearestPoint_mem hC hcomp hne x)).trans (h x)

/-- **The displacement does not increase under the projection** onto a convex set that the isometry
`g` preserves. In particular the infimum of the displacement on `C` is the infimum on `X`. -/
theorem displacement_nearestPoint_le (hC : IsGeodConvex C) (hcomp : IsComplete C)
    (hne : C.Nonempty) (g : X ≃ᵢ X) (hg : g '' C = C) (x : X) :
    dist (nearestPoint C x) (g (nearestPoint C x)) ≤ dist x (g x) := by
  rw [← nearestPoint_isometryEquiv hC hcomp hne g hg]
  simpa using (lipschitzWith_nearestPoint hC hcomp hne).dist_le_mul x (g x)

end TopComb.HadamardSpaces
