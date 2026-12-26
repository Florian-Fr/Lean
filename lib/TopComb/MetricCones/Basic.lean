module

public import TopComb.MetricCones.ModelTriangle
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Metric cones

Let `X` be a (pseudo) extended metric space and `κ` a real number. The `κ`-cone `KCone κ X` consists
of the points `mk r x` with `x : X` and a radius `0 ≤ r`, where `r ≤ π / √κ` if `0 < κ`. The
distance of `mk r x` and `mk s y` is the third side of the triangle in the plane of curvature `κ`
with sides `r`, `s` and the angle `angDist x y = min (d(x, y)) π` between them. All points with
radius `0` are the same point `apex`; for `0 < κ` all points with radius `π / √κ` are the same point
`coapex`.

* For `κ = 0` this is the Euclidean cone, with
  `d² = r² + s² - 2 r s cos (min (d(x, y)) π)` (`dist_mk_mk_sq`).
* For `κ = 1` it is the spherical suspension (`cos_dist_mk_mk`).
* For `κ = -1` it is the hyperbolic cone (`cosh_dist_mk_mk`).

The distances of `X` may be infinite; points at distance at least `π` are treated alike. The poles
exist also if `X` is empty: then the cone is a point for `κ ≤ 0` and consists of two points at
distance `π / √κ` for `0 < κ`. With this convention the cone over the unit sphere of a Euclidean
space `E` is `E` in all dimensions.

## Main definitions

* `angDist x y`: the distance, truncated at `π`.
* `KCone κ X` with its `MetricSpace` structure, `KCone.mk`, `KCone.apex`, `KCone.coapex`,
  `KCone.radius`.
* `KCone.map`, `KCone.congr`: maps induced by maps and bijections of the bases.
* `KCone.IsPolarMap`, `KCone.ofPolar`, `KCone.equivOfPolar`: recognition of a cone by polar
  coordinates.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Subsections 3.6.2,
  3.6.3 and Example 10.2.2.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces
open scoped ENNReal NNReal

noncomputable section

namespace TopComb.MetricCones

/-! ### The truncated distance -/

section AngDist

variable {X : Type*} [PseudoEMetricSpace X] {x y z : X}

/-- The distance of `x` and `y`, truncated at `π`: the angle of two rays in the cone. -/
def angDist (x y : X) : ℝ := (min (edist x y) (ENNReal.ofReal π)).toReal

theorem ofReal_angDist (x y : X) :
    ENNReal.ofReal (angDist x y) = min (edist x y) (ENNReal.ofReal π) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))

theorem angDist_mem (x y : X) : angDist x y ∈ Icc 0 π :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal pi_pos.le (min_le_right _ _)⟩

theorem angDist_nonneg (x y : X) : 0 ≤ angDist x y := (angDist_mem x y).1

theorem angDist_le_pi (x y : X) : angDist x y ≤ π := (angDist_mem x y).2

@[simp] theorem angDist_self (x : X) : angDist x x = 0 := by simp [angDist]

theorem angDist_comm (x y : X) : angDist x y = angDist y x := by rw [angDist, edist_comm, angDist]

theorem angDist_triangle (x y z : X) : angDist x z ≤ angDist x y + angDist y z := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (angDist_nonneg _ _) (angDist_nonneg _ _)),
    ENNReal.ofReal_add (angDist_nonneg _ _) (angDist_nonneg _ _), ofReal_angDist, ofReal_angDist,
    ofReal_angDist]
  rcases min_choice (edist x y) (ENNReal.ofReal π) with h | h <;> rw [h]
  · rcases min_choice (edist y z) (ENNReal.ofReal π) with h' | h' <;> rw [h']
    · exact (min_le_left _ _).trans (edist_triangle x y z)
    · exact (min_le_right _ _).trans le_add_self
  · exact (min_le_right _ _).trans le_self_add

/-- If the distance is at most `π`, then it is not changed. -/
theorem angDist_of_le (h : edist x y ≤ ENNReal.ofReal π) : angDist x y = (edist x y).toReal := by
  rw [angDist, min_eq_left h]

theorem angDist_of_ge (h : ENNReal.ofReal π ≤ edist x y) : angDist x y = π := by
  rw [angDist, min_eq_right h, ENNReal.toReal_ofReal pi_pos.le]

theorem ofReal_angDist_of_lt (h : angDist x y < π) : ENNReal.ofReal (angDist x y) = edist x y := by
  rw [ofReal_angDist, min_eq_left]
  by_contra! h'
  exact h.ne (angDist_of_ge h'.le)

theorem angDist_lt_iff {c : ℝ} (hc : c ≤ π) : angDist x y < c ↔ edist x y < ENNReal.ofReal c := by
  rcases le_or_gt c 0 with h0 | h0
  · exact iff_of_false (h0.trans (angDist_nonneg x y)).not_gt
      (by simp [ENNReal.ofReal_of_nonpos h0])
  rw [← ENNReal.ofReal_lt_ofReal_iff h0, ofReal_angDist, min_lt_iff, or_iff_left]
  exact (ENNReal.ofReal_le_ofReal hc).not_gt

theorem angDist_eq_zero_iff : angDist x y = 0 ↔ edist x y = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [angDist, h]⟩
  rw [← ofReal_angDist_of_lt (h.trans_lt pi_pos), h, ENNReal.ofReal_zero]

theorem ofReal_angDist_le (x y : X) : ENNReal.ofReal (angDist x y) ≤ edist x y := by
  rw [ofReal_angDist]; exact min_le_left _ _

theorem angDist_eq_min {X : Type*} [PseudoMetricSpace X] (x y : X) :
    angDist x y = min (dist x y) π := by
  rcases le_total (dist x y) π with h | h
  · rw [angDist_of_le (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h), min_eq_left h,
      dist_edist]
  · rw [angDist_of_ge (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h), min_eq_right h]

/-- In a space of diameter at most `π` the distances are not changed. -/
theorem angDist_eq_dist {X : Type*} [PseudoMetricSpace X] {x y : X} (h : dist x y ≤ π) :
    angDist x y = dist x y := by
  rw [angDist_eq_min, min_eq_left h]

theorem angDist_le_dist {X : Type*} [PseudoMetricSpace X] (x y : X) : angDist x y ≤ dist x y := by
  rw [angDist_eq_min]; exact min_le_left _ _

theorem continuous_angDist : Continuous fun p : X × X => angDist p.1 p.2 :=
  ENNReal.continuousOn_toReal.comp_continuous
    ((continuous_fst.edist continuous_snd).min continuous_const)
    fun _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)

end AngDist

/-! ### Radii -/

section Radius

variable {κ r s : ℝ}

/-- The projection of the real line to the interval of the possible radii: `[0, π / √κ]` for
`0 < κ`, and `[0, ∞)` for `κ ≤ 0`. -/
def clampRadius (κ r : ℝ) : ℝ := if 0 < κ then max 0 (min r (π / √κ)) else max 0 r

theorem clampRadius_nonneg (κ r : ℝ) : 0 ≤ clampRadius κ r := by
  unfold clampRadius; split_ifs <;> exact le_max_left _ _

theorem sqrt_mul_le_iff (hκ : 0 < κ) : √κ * r ≤ π ↔ r ≤ π / √κ :=
  (le_div_iff₀' (sqrt_pos.2 hκ)).symm

theorem sqrt_mul_pi_div_le (κ : ℝ) : √κ * (π / √κ) ≤ π := by
  rcases (sqrt_nonneg κ).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact pi_pos.le
  · rw [mul_div_cancel₀ _ h.ne']

theorem sqrt_mul_clampRadius_le (κ r : ℝ) : √κ * clampRadius κ r ≤ π := by
  unfold clampRadius
  split_ifs with h
  · rw [sqrt_mul_le_iff h]; exact max_le (by positivity) (min_le_right _ _)
  · rw [sqrt_eq_zero_of_nonpos (not_lt.1 h), zero_mul]; exact pi_pos.le

theorem clampRadius_of_mem (h : 0 ≤ r) (h' : √κ * r ≤ π) : clampRadius κ r = r := by
  unfold clampRadius
  split_ifs with hκ
  · rw [min_eq_left ((sqrt_mul_le_iff hκ).1 h'), max_eq_right h]
  · exact max_eq_right h

theorem continuous_clampRadius (κ : ℝ) : Continuous (clampRadius κ) := by
  unfold clampRadius; split_ifs <;> fun_prop

/-- The model sine vanishes only at the ends of the interval of radii. -/
theorem sn_eq_zero_iff (h : 0 ≤ r) (h' : √κ * r ≤ π) :
    curvatureSine κ r = 0 ↔ r = 0 ∨ √κ * r = π := by
  refine ⟨fun h0 => ?_, ?_⟩
  · by_contra! h1
    exact (sn_pos (h.lt_of_ne h1.1.symm) (h'.lt_of_ne h1.2)).ne' h0
  · rintro (rfl | h1)
    · simp
    · have : 0 < κ := by
        by_contra hκ
        rw [sqrt_eq_zero_of_nonpos (not_lt.1 hκ), zero_mul] at h1
        exact pi_pos.ne h1
      rw [curvatureSine_of_pos this, h1, sin_pi, zero_div]

theorem sn_pos_iff (h : 0 ≤ r) (h' : √κ * r ≤ π) : 0 < curvatureSine κ r ↔ 0 < r ∧ √κ * r < π := by
  rw [(sn_nonneg h h').lt_iff_ne', Ne, sn_eq_zero_iff h h', not_or, h.lt_iff_ne', h'.lt_iff_ne]

theorem eq_pi_div_sqrt (h : √κ * r = π) : r = π / √κ := by
  have : √κ ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact pi_pos.ne h
  rw [← h, mul_div_cancel_left₀ _ this]

end Radius

/-! ### The cone -/

/-- Points of the cone before the identifications: a radius and a point of `X`, which may be missing
if the radius is the one of a pole. -/
structure PreCone (κ : ℝ) (X : Type*) where
  /-- the distance from the apex -/
  radius : ℝ
  /-- the point of the base -/
  base : Option X
  radius_nonneg : 0 ≤ radius
  sqrt_mul_radius_le : √κ * radius ≤ π
  sn_radius_of_none : base = none → curvatureSine κ radius = 0

namespace PreCone

variable {κ : ℝ} {X : Type*} [PseudoEMetricSpace X]

/-- The angle between two rays; it has no meaning if one of the points is a pole. -/
def angle : Option X → Option X → ℝ
  | some x, some y => angDist x y
  | _, _ => 0

theorem angle_mem : ∀ a b : Option X, angle a b ∈ Icc 0 π
  | some x, some y => angDist_mem x y
  | none, _ => ⟨le_rfl, pi_pos.le⟩
  | some _, none => ⟨le_rfl, pi_pos.le⟩

omit [PseudoEMetricSpace X] in
private theorem sideDist_congr (p q : PreCone κ X) (h : p.base = none ∨ q.base = none) (θ θ' : ℝ) :
    sideDist κ p.radius q.radius θ = sideDist κ p.radius q.radius θ' := by
  have : curvatureSine κ p.radius * curvatureSine κ q.radius = 0 := by
    rcases h with h | h
    · rw [p.sn_radius_of_none h, zero_mul]
    · rw [q.sn_radius_of_none h, mul_zero]
  rw [sideDist, sideDist, this, zero_mul, zero_mul]

instance : PseudoMetricSpace (PreCone κ X) where
  dist p q := sideDist κ p.radius q.radius (angle p.base q.base)
  dist_self p := by
    have : angle p.base p.base = 0 := by
      cases p.base with
      | none => rfl
      | some x => exact angDist_self x
    change sideDist _ _ _ _ = _
    rw [this, sideDist_of_mul_eq_zero p.radius_nonneg p.sqrt_mul_radius_le p.radius_nonneg
      p.sqrt_mul_radius_le (by simp), sub_self, abs_zero]
  dist_comm p q := by
    have : angle p.base q.base = angle q.base p.base := by
      cases p.base <;> cases q.base <;> first | rfl | exact angDist_comm _ _
    change sideDist _ _ _ _ = sideDist _ _ _ _
    rw [this, sideDist_comm]
  dist_triangle p q r := by
    -- the angle that is used at `q` if `q` is a pole
    suffices h : ∃ α ∈ Icc 0 π, ∃ β ∈ Icc 0 π, angle p.base r.base ≤ α + β ∧
        sideDist κ p.radius q.radius (angle p.base q.base) = sideDist κ p.radius q.radius α ∧
        sideDist κ q.radius r.radius (angle q.base r.base) = sideDist κ q.radius r.radius β by
      obtain ⟨α, hα, β, hβ, h1, h2, h3⟩ := h
      rw [h2, h3]
      exact sideDist_triangle p.radius_nonneg p.sqrt_mul_radius_le q.radius_nonneg
        q.sqrt_mul_radius_le r.radius_nonneg r.sqrt_mul_radius_le hα hβ (angle_mem _ _) h1
    rcases hq : q.base with - | y
    · exact ⟨_, angle_mem p.base r.base, 0, ⟨le_rfl, pi_pos.le⟩, by simp,
        sideDist_congr p q (.inr hq) _ _, sideDist_congr q r (.inl hq) _ _⟩
    · refine ⟨_, angle_mem _ _, _, angle_mem _ _, ?_, rfl, rfl⟩
      rcases p.base with - | x
      · exact add_nonneg (angle_mem _ _).1 (angle_mem _ _).1
      · rcases r.base with - | z
        · exact add_nonneg (angle_mem _ _).1 (angle_mem _ _).1
        · exact angDist_triangle x y z

theorem dist_def (p q : PreCone κ X) :
    dist p q = sideDist κ p.radius q.radius (angle p.base q.base) := rfl

omit [PseudoEMetricSpace X] in
/-- The radius of a point without a base point. -/
theorem radius_of_none (p : PreCone κ X) (h : p.base = none) : p.radius = 0 ∨ p.radius = π / √κ :=
  ((sn_eq_zero_iff p.radius_nonneg p.sqrt_mul_radius_le).1 (p.sn_radius_of_none h)).imp_right
    eq_pi_div_sqrt

end PreCone

/-- **The `κ`-cone over `X`**: pairs of a radius `0 ≤ r`, with `r ≤ π / √κ` if `0 < κ`, and a point
of `X`, with the distance given by the law of cosines in the plane of curvature `κ` for the angle
`min (d(x, y)) π`; points at distance `0` are identified. (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definitions 3.6.12, 3.6.16 and Example 10.2.2.) -/
def KCone (κ : ℝ) (X : Type*) [PseudoEMetricSpace X] : Type _ := SeparationQuotient (PreCone κ X)

namespace KCone

variable {κ : ℝ} {X : Type*} [PseudoEMetricSpace X] {r s : ℝ} {x y : X}

instance : MetricSpace (KCone κ X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (PreCone κ X)))

/-- The class of a point given by polar coordinates. -/
def ofPre (p : PreCone κ X) : KCone κ X := SeparationQuotient.mk p

theorem dist_ofPre (p q : PreCone κ X) : dist (ofPre p) (ofPre q) = dist p q :=
  SeparationQuotient.dist_mk p q

theorem ofPre_surjective : Function.Surjective (ofPre : PreCone κ X → KCone κ X) :=
  SeparationQuotient.surjective_mk

/-- The point of the cone on the ray of `x` at the distance `r` from the apex. A number `r` outside
the interval of the possible radii is replaced by the nearest end of this interval. -/
def mk (κ r : ℝ) (x : X) : KCone κ X :=
  ofPre ⟨clampRadius κ r, some x, clampRadius_nonneg κ r, sqrt_mul_clampRadius_le κ r, nofun⟩

/-- The apex of the cone, the point with the radius `0`. -/
def apex : KCone κ X := ofPre ⟨0, none, le_rfl, by simp [pi_pos.le], by simp⟩

/-- The other pole of the cone for `0 < κ`, the point with the radius `π / √κ`. For `κ ≤ 0` it is
the apex. -/
def coapex : KCone κ X :=
  ofPre ⟨π / √κ, none, by positivity, sqrt_mul_pi_div_le κ, by simp⟩

instance : Inhabited (KCone κ X) := ⟨apex⟩

/-- The distance from the apex. -/
def radius (p : KCone κ X) : ℝ := dist apex p

theorem dist_mk_mk' (κ r s : ℝ) (x y : X) : dist (mk κ r x) (mk κ s y) =
    sideDist κ (clampRadius κ r) (clampRadius κ s) (angDist x y) :=
  dist_ofPre _ _

/-- **The distance in the cone.** -/
theorem dist_mk_mk (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) (x y : X) :
    dist (mk κ r x) (mk κ s y) = sideDist κ r s (angDist x y) := by
  rw [dist_mk_mk', clampRadius_of_mem hr hr', clampRadius_of_mem hs hs']

theorem radius_ofPre (p : PreCone κ X) : radius (ofPre p) = p.radius := by
  rw [radius, apex, dist_ofPre, PreCone.dist_def, sideDist_of_mul_eq_zero le_rfl
    (by simp [pi_pos.le]) p.radius_nonneg p.sqrt_mul_radius_le (by simp), zero_sub, abs_neg,
    abs_of_nonneg p.radius_nonneg]

theorem radius_mk (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (x : X) : radius (mk κ r x) = r := by
  rw [mk, radius_ofPre]; exact clampRadius_of_mem hr hr'

@[simp] theorem radius_apex : radius (apex : KCone κ X) = 0 := radius_ofPre _

@[simp] theorem radius_coapex : radius (coapex : KCone κ X) = π / √κ := radius_ofPre _

theorem radius_nonneg (p : KCone κ X) : 0 ≤ radius p := dist_nonneg

theorem sqrt_mul_radius_le (p : KCone κ X) : √κ * radius p ≤ π := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  rw [radius_ofPre]
  exact p.sqrt_mul_radius_le

@[simp] theorem dist_apex_left (p : KCone κ X) : dist apex p = radius p := rfl

@[simp] theorem dist_apex_right (p : KCone κ X) : dist p apex = radius p := dist_comm _ _

/-- The distance from the other pole. -/
theorem dist_coapex_left (p : KCone κ X) : dist coapex p = |π / √κ - radius p| := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  rw [coapex, dist_ofPre, radius_ofPre, PreCone.dist_def, sideDist_of_mul_eq_zero (by positivity)
    (sqrt_mul_pi_div_le κ) p.radius_nonneg p.sqrt_mul_radius_le (by simp)]

theorem radius_eq_zero_iff {p : KCone κ X} : radius p = 0 ↔ p = apex := by
  rw [← dist_apex_right, dist_eq_zero]

theorem radius_eq_pi_div_iff {p : KCone κ X} : radius p = π / √κ ↔ p = coapex := by
  rw [eq_comm (a := p), ← dist_eq_zero (x := (coapex : KCone κ X)), dist_coapex_left, abs_eq_zero,
    sub_eq_zero, eq_comm]

/-- The radius is a function with Lipschitz constant `1`. -/
theorem abs_radius_sub_le (p q : KCone κ X) : |radius p - radius q| ≤ dist p q := by
  rw [← dist_apex_right, ← dist_apex_right]; exact abs_dist_sub_le p q apex

theorem continuous_radius : Continuous (radius : KCone κ X → ℝ) :=
  continuous_const.dist continuous_id

theorem dist_le_add (p q : KCone κ X) : dist p q ≤ radius p + radius q := by
  rw [← dist_apex_right, ← dist_apex_left q]; exact dist_triangle _ _ _

/-- For `0 < κ` the diameter of the cone is at most `π / √κ`. -/
theorem sqrt_mul_dist_le (p q : KCone κ X) : √κ * dist p q ≤ π := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  obtain ⟨q, rfl⟩ := ofPre_surjective q
  rw [dist_ofPre]
  exact sqrt_mul_sideDist_le _ _ _ _

/-- The point with polar coordinates `(r, x)`, for a radius of a pole. -/
theorem mk_zero (x : X) : mk κ 0 x = apex :=
  radius_eq_zero_iff.1 (radius_mk le_rfl (by simp [pi_pos.le]) x)

theorem mk_pi_div (x : X) : mk κ (π / √κ) x = coapex :=
  radius_eq_pi_div_iff.1 (radius_mk (by positivity) (sqrt_mul_pi_div_le κ) x)

/-- Every point of the cone is a pole or has polar coordinates `(r, x)` with a radius `r` strictly
between those of the poles. -/
theorem eq_apex_or_eq_coapex_or_exists (p : KCone κ X) :
    p = apex ∨ p = coapex ∨ ∃ r x, 0 < r ∧ √κ * r < π ∧ p = mk κ r x := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  rcases p.radius_nonneg.eq_or_lt with h | h
  · exact .inl (radius_eq_zero_iff.1 (by rw [radius_ofPre, h]))
  rcases p.sqrt_mul_radius_le.eq_or_lt with h' | h'
  · exact .inr (.inl (radius_eq_pi_div_iff.1 (by rw [radius_ofPre, eq_pi_div_sqrt h'])))
  refine .inr (.inr ?_)
  rcases hb : p.base with - | x
  · exact absurd (p.sn_radius_of_none hb) (sn_pos h h').ne'
  · refine ⟨p.radius, x, h, h', ?_⟩
    obtain ⟨ρ, b, h1, h2, h3⟩ := p
    subst hb
    simp only [mk, clampRadius_of_mem h1 h2]

/-- Every point of a cone over a nonempty space has polar coordinates. -/
theorem exists_eq_mk [Nonempty X] (p : KCone κ X) :
    ∃ x, p = mk κ (radius p) x := by
  rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, h, h', rfl⟩
  · exact ⟨Classical.arbitrary X, by rw [radius_apex, mk_zero]⟩
  · exact ⟨Classical.arbitrary X, by rw [radius_coapex, mk_pi_div]⟩
  · exact ⟨x, by rw [radius_mk h.le h'.le]⟩

/-- The identifications in the cone. -/
theorem mk_eq_mk_iff (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) :
    mk κ r x = mk κ s y ↔ r = s ∧ (r = 0 ∨ √κ * r = π ∨ edist x y = 0) := by
  constructor
  · intro h
    have h1 : r = s := by rw [← radius_mk hr hr' x, h, radius_mk hs hs']
    subst h1
    refine ⟨rfl, ?_⟩
    have h2 := (dist_mk_mk hr hr' hr hr' x y).symm
    rw [h, dist_self] at h2
    have h3 := (sideDist_eq_abs_sub_iff hr hr' hr hr').1 (h2.trans (by simp))
    rw [← or_assoc, ← sn_eq_zero_iff hr hr']
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact .inl (mul_self_eq_zero.1 h4)
    · right
      have h5 := angDist_mem x y
      rw [← angDist_eq_zero_iff]
      have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [h5.1, pi_pos])
        (by linarith [h5.2, pi_pos])).1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
      linarith
  · rintro ⟨rfl, h⟩
    rw [← dist_eq_zero, dist_mk_mk hr hr' hr hr', sideDist_of_mul_eq_zero hr hr' hr hr', sub_self,
      abs_zero]
    rcases or_assoc.2 h with h | h
    · rw [(sn_eq_zero_iff hr hr').2 h, zero_mul, zero_mul]
    · rw [angDist_eq_zero_iff.2 h]; simp

/-! ### The law of cosines -/

/-- **The distance in the Euclidean cone** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, formula (3.1)). -/
theorem dist_mk_mk_sq (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : X) :
    dist (mk 0 r x) (mk 0 s y) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (angDist x y) := by
  rw [dist_mk_mk hr (by simp [pi_pos.le]) hs (by simp [pi_pos.le]),
    sideDist_zero_curvature_sq hr hs]

/-- **The distance in the spherical suspension.** -/
theorem cos_dist_mk_mk (hr : r ∈ Icc 0 π) (hs : s ∈ Icc 0 π) (x y : X) :
    cos (dist (mk 1 r x) (mk 1 s y)) = cos r * cos s + sin r * sin s * cos (angDist x y) := by
  rw [dist_mk_mk hr.1 (by simpa using hr.2) hs.1 (by simpa using hs.2),
    cos_sideDist_one hr.1 hr.2 hs.1 hs.2]

/-- **The distance in the hyperbolic cone.** -/
theorem cosh_dist_mk_mk (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : X) :
    cosh (dist (mk (-1) r x) (mk (-1) s y)) =
      cosh r * cosh s - sinh r * sinh s * cos (angDist x y) := by
  have h0 : √(-1 : ℝ) = 0 := sqrt_eq_zero_of_nonpos (by norm_num)
  rw [dist_mk_mk hr (by simp [h0, pi_pos.le]) hs (by simp [h0, pi_pos.le]),
    cosh_sideDist_neg_one hr hs]

/-- The angle at the apex: the comparison angle of two points is the truncated distance of their
base points. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 10.2.2.)
-/
theorem compAngle_mk_mk (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π) (x y : X) :
    compAngle κ r s (dist (mk κ r x) (mk κ s y)) = angDist x y := by
  rw [dist_mk_mk hr.le hr'.le hs.le hs'.le, compAngle_sideDist hr hr' hs hs' (angDist_mem x y)]

/-! ### Maps between cones -/

section Lift

variable {Z : Type*} [MetricSpace Z]

/-- A map that does not increase the distances of points given by polar coordinates defines a map on
the cone. -/
def lift (f : PreCone κ X → Z) (hf : ∀ p q, dist (f p) (f q) ≤ dist p q) : KCone κ X → Z :=
  SeparationQuotient.lift f fun p q h => dist_le_zero.1 ((hf p q).trans_eq
    (Metric.inseparable_iff.1 h))

theorem lift_ofPre (f : PreCone κ X → Z) (hf : ∀ p q, dist (f p) (f q) ≤ dist p q)
    (p : PreCone κ X) : lift f hf (ofPre p) = f p := rfl

end Lift

variable {Y : Type*} [PseudoEMetricSpace Y] {f : X → Y}

/-- The point with the same radius over the image of the base point. -/
def _root_.TopComb.MetricCones.PreCone.map (f : X → Y) (p : PreCone κ X) : PreCone κ Y :=
  ⟨p.radius, p.base.map f, p.radius_nonneg, p.sqrt_mul_radius_le,
    fun h => p.sn_radius_of_none (Option.map_eq_none_iff.1 h)⟩

theorem angle_map_le (hf : ∀ x y, angDist (f x) (f y) ≤ angDist x y) :
    ∀ a b : Option X, PreCone.angle (a.map f) (b.map f) ≤ PreCone.angle a b
  | none, _ => le_rfl
  | some _, none => le_rfl
  | some x, some y => hf x y

theorem dist_preCone_map_le (hf : ∀ x y, angDist (f x) (f y) ≤ angDist x y) (p q : PreCone κ X) :
    dist (ofPre (p.map f)) (ofPre (q.map f)) ≤ dist p q := by
  rw [dist_ofPre]
  exact sideDist_le_sideDist p.radius_nonneg p.sqrt_mul_radius_le q.radius_nonneg
    q.sqrt_mul_radius_le (PreCone.angle_mem _ _).1 (angle_map_le hf _ _) (PreCone.angle_mem _ _).2

/-- The map between cones induced by a map of the bases that does not increase the truncated
distances. -/
def map (f : X → Y) (hf : ∀ x y, angDist (f x) (f y) ≤ angDist x y) : KCone κ X → KCone κ Y :=
  lift (fun p => ofPre (p.map f)) (dist_preCone_map_le hf)

variable (hf : ∀ x y, angDist (f x) (f y) ≤ angDist x y)

@[simp] theorem map_mk (r : ℝ) (x : X) : map f hf (mk κ r x) = mk κ r (f x) := rfl

@[simp] theorem map_apex : map f hf (apex : KCone κ X) = apex := rfl

@[simp] theorem map_coapex : map f hf (coapex : KCone κ X) = coapex := rfl

@[simp] theorem radius_map (p : KCone κ X) : radius (map f hf p) = radius p := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  rw [map, lift_ofPre, radius_ofPre, radius_ofPre, PreCone.map]

theorem dist_map_map_le (p q : KCone κ X) : dist (map f hf p) (map f hf q) ≤ dist p q := by
  obtain ⟨p, rfl⟩ := ofPre_surjective p
  obtain ⟨q, rfl⟩ := ofPre_surjective q
  rw [dist_ofPre]
  exact dist_preCone_map_le hf p q

theorem lipschitzWith_map : LipschitzWith 1 (map f hf : KCone κ X → KCone κ Y) :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using dist_map_map_le hf p q

/-- A map that preserves the truncated distances induces an isometry of the cones. -/
theorem isometry_map (h : ∀ x y, angDist (f x) (f y) = angDist x y) :
    Isometry (map f (fun x y => (h x y).le) : KCone κ X → KCone κ Y) :=
  Isometry.of_dist_eq fun p q => by
    obtain ⟨p, rfl⟩ := ofPre_surjective p
    obtain ⟨q, rfl⟩ := ofPre_surjective q
    have h' : ∀ a b : Option X, PreCone.angle (a.map f) (b.map f) = PreCone.angle a b
      | none, _ => rfl
      | some _, none => rfl
      | some x, some y => h x y
    rw [dist_ofPre, map, lift_ofPre, lift_ofPre, dist_ofPre]
    exact congrArg (sideDist κ p.radius q.radius) (h' _ _)

/-- An isometry preserves the truncated distances. -/
theorem _root_.Isometry.angDist_eq (h : Isometry f) (x y : X) :
    angDist (f x) (f y) = angDist x y := by rw [angDist, h.edist_eq, angDist]

/-- A bijection that preserves the truncated distances induces an isometry of the cones. In
particular the cone over `X` depends only on the metric `min d π`. -/
def congr (κ : ℝ) (e : X ≃ Y) (h : ∀ x y, angDist (e x) (e y) = angDist x y) :
    KCone κ X ≃ᵢ KCone κ Y where
  toFun := map e fun x y => (h x y).le
  invFun := map e.symm fun x y => by
    have := h (e.symm x) (e.symm y)
    simp only [e.apply_symm_apply] at this
    exact this.ge
  left_inv p := by
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, -, -, rfl⟩ <;> simp
  right_inv p := by
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, -, -, rfl⟩ <;> simp
  isometry_toFun := isometry_map h

@[simp] theorem congr_mk (e : X ≃ Y) (h : ∀ x y, angDist (e x) (e y) = angDist x y) (r : ℝ)
    (x : X) : congr κ e h (mk κ r x) = mk κ r (e x) := rfl

@[simp] theorem congr_apex (e : X ≃ Y) (h : ∀ x y, angDist (e x) (e y) = angDist x y) :
    congr κ e h apex = apex := rfl

/-! ### Recognition of cones -/

section Polar

variable {Z : Type*} [MetricSpace Z] {F : ℝ → X → Z} {o o' : Z}

/-- The map `F` gives polar coordinates of the type of the `κ`-cone over `X` in the metric space
`Z`, with the poles `o` and, for `0 < κ`, `o'`. -/
structure IsPolarMap (κ : ℝ) (F : ℝ → X → Z) (o o' : Z) : Prop where
  dist_eq : ∀ r x s y, 0 ≤ r → √κ * r ≤ π → 0 ≤ s → √κ * s ≤ π →
    dist (F r x) (F s y) = sideDist κ r s (angDist x y)
  dist_apex : ∀ r x, 0 ≤ r → √κ * r ≤ π → dist o (F r x) = r
  dist_coapex : ∀ r x, 0 ≤ r → √κ * r ≤ π → dist o' (F r x) = |π / √κ - r|
  dist_poles : dist o o' = π / √κ

/-- The point of `Z` with the given polar coordinates. -/
def polarPre (F : ℝ → X → Z) (o o' : Z) (p : PreCone κ X) : Z :=
  match p.base with
  | some x => F p.radius x
  | none => if p.radius = 0 then o else o'

theorem dist_polarPre (h : IsPolarMap κ F o o') (p q : PreCone κ X) :
    dist (polarPre F o o' p) (polarPre F o o' q) = dist p q := by
  -- a pole and any other point
  have key (p q : PreCone κ X) (hp : p.base = none) :
      dist (polarPre F o o' p) (polarPre F o o' q) = dist p q := by
    rw [PreCone.dist_def, sideDist_of_mul_eq_zero p.radius_nonneg p.sqrt_mul_radius_le
      q.radius_nonneg q.sqrt_mul_radius_le (by rw [p.sn_radius_of_none hp]; simp)]
    have hpq := p.radius_of_none hp
    rcases hq : q.base with - | y
    · have hq' := q.radius_of_none hq
      simp only [polarPre, hp, hq]
      split_ifs with h1 h2 h2
      · simp [h1, h2]
      · rw [h1, hq'.resolve_left h2, h.dist_poles, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      · rw [h2, hpq.resolve_left h1, dist_comm, h.dist_poles, sub_zero,
          abs_of_nonneg (by positivity)]
      · rw [hpq.resolve_left h1, hq'.resolve_left h2]; simp
    · simp only [polarPre, hp, hq]
      split_ifs with h1
      · rw [h.dist_apex _ _ q.radius_nonneg q.sqrt_mul_radius_le, h1, zero_sub, abs_neg,
          abs_of_nonneg q.radius_nonneg]
      · rw [h.dist_coapex _ _ q.radius_nonneg q.sqrt_mul_radius_le, hpq.resolve_left h1]
  rcases hp : p.base with - | x
  · exact key p q hp
  rcases hq : q.base with - | y
  · rw [dist_comm, key q p hq, dist_comm]
  · simp only [polarPre, hp, hq, PreCone.dist_def]
    exact h.dist_eq _ _ _ _ p.radius_nonneg p.sqrt_mul_radius_le q.radius_nonneg
      q.sqrt_mul_radius_le

/-- The isometric embedding of the cone given by polar coordinates. -/
def ofPolar (h : IsPolarMap κ F o o') : KCone κ X → Z :=
  lift (polarPre F o o') fun p q => (dist_polarPre h p q).le

theorem isometry_ofPolar (h : IsPolarMap κ F o o') : Isometry (ofPolar h) :=
  Isometry.of_dist_eq fun p q => by
    obtain ⟨p, rfl⟩ := ofPre_surjective p
    obtain ⟨q, rfl⟩ := ofPre_surjective q
    rw [dist_ofPre]
    exact dist_polarPre h p q

theorem ofPolar_mk (h : IsPolarMap κ F o o') (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (x : X) :
    ofPolar h (mk κ r x) = F r x := by
  change F (clampRadius κ r) x = _
  rw [clampRadius_of_mem hr hr']

@[simp] theorem ofPolar_apex (h : IsPolarMap κ F o o') : ofPolar h apex = o :=
  ite_eq_left rfl

theorem ofPolar_coapex (h : IsPolarMap κ F o o') : ofPolar h coapex = o' := by
  change (if π / √κ = 0 then o else o') = o'
  split_ifs with h0
  · rw [← dist_eq_zero, h.dist_poles, h0]
  · rfl

/-- **Recognition of a cone.** A metric space with polar coordinates that reach every point except
possibly the poles is isometric to the cone. -/
def equivOfPolar (h : IsPolarMap κ F o o')
    (hF : ∀ z, z = o ∨ z = o' ∨ ∃ r x, 0 ≤ r ∧ √κ * r ≤ π ∧ F r x = z) : KCone κ X ≃ᵢ Z where
  toEquiv := Equiv.ofBijective (ofPolar h) ⟨(isometry_ofPolar h).injective, fun z => by
    rcases hF z with rfl | rfl | ⟨r, x, hr, hr', rfl⟩
    exacts [⟨apex, ofPolar_apex h⟩, ⟨coapex, ofPolar_coapex h⟩, ⟨mk κ r x, ofPolar_mk h hr hr' x⟩]⟩
  isometry_toFun := isometry_ofPolar h

variable (h : IsPolarMap κ F o o')
  (hF : ∀ z, z = o ∨ z = o' ∨ ∃ r x, 0 ≤ r ∧ √κ * r ≤ π ∧ F r x = z)

theorem equivOfPolar_mk (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (x : X) :
    equivOfPolar h hF (mk κ r x) = F r x := ofPolar_mk h hr hr' x

@[simp] theorem equivOfPolar_apex : equivOfPolar h hF apex = o := ofPolar_apex h

end Polar

end KCone

end TopComb.MetricCones
