module

public import TopComb.AlexandrovSpaces.Basic
public import TopComb.AlexandrovVolume.ModelShells
import TopComb.AlexandrovSpaces.Hinge

/-!
# Homotheties of Alexandrov spaces

Let `X` be an Alexandrov space of curvature at least `κ`, let `p` be a point, and let `x'` and `y'`
be points of shortest paths from `p` to `x` and to `y`. The comparison angle at `p` for `x'`, `y'`
is at least that for `x`, `y`. `IsAlexandrov.hav_hinge_le` states this with the law of cosines, for
all points at distance less than `π / √κ` from `p`, without a condition on the perimeters.

A map `f` is a homothety with factor `l` towards `p` (`IsHomothetyToward p l f`) if `f x` is a point
of a shortest path from `p` to `x` at distance `l * dist p x` from `p`. Such a map exists for every
`l` between `0` and `1` in a geodesic space; it is not unique and need not be continuous. In an
Alexandrov space of curvature at least `κ ≤ 0` it multiplies the distances in the ball of radius `R`
at least by the factor `sn (l R) / sn R` (`IsHomothetyToward.mul_dist_le`), which is `l` for `κ = 0`
(`IsHomothetyToward.mul_dist_le_zero`).

These are Lemma 10.6.2 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces

namespace TopComb.AlexandrovVolume

/-! ### Points of shortest paths -/

section Between

variable {X : Type*} [PseudoMetricSpace X]

/-- On a shortest path from `p` to `x` there is a point at any distance `r ≤ dist p x` from `p`. -/
theorem _root_.TauCeti.IsGeodesicSegment.exists_dist_eq_and_dist_eq_sub {γ : ℝ → X} {p x : X}
    (hγ : IsGeodesicSegment γ p x) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ dist p x) :
    ∃ x', dist p x' = r ∧ dist x' x = dist p x - r := by
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
  · exact ⟨p, by rw [dist_self]; linarith, by linarith⟩
  have ht : r / dist p x ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 hr'⟩
  refine ⟨γ (r / dist p x), ?_, ?_⟩
  · rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ h0.ne']
  · rw [hγ.dist_apply_target ht]
    field_simp

/-- In a geodesic space there is a point between `p` and `x` at any distance `r ≤ dist p x`
from `p`. -/
theorem exists_dist_eq_and_dist_eq_sub [IsGeodesicSpace X] (p x : X) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ dist p x) : ∃ x', dist p x' = r ∧ dist x' x = dist p x - r :=
  (IsGeodesicSpace.exists_isGeodesicSegment p x).elim fun _ hγ =>
    hγ.exists_dist_eq_and_dist_eq_sub hr hr'

/-- A **homothety towards `p`** with factor `l`: every `x` is mapped to a point of a shortest path
from `p` to `x`, at distance `l * dist p x` from `p`. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 10.6.2 and the text after it.) -/
structure IsHomothetyToward (p : X) (l : ℝ) (f : X → X) : Prop where
  dist_center (x : X) : dist p (f x) = l * dist p x
  dist_self (x : X) : dist (f x) x = (1 - l) * dist p x

/-- In a geodesic space there is a homothety towards every point with every factor between `0` and
`1`. -/
theorem exists_isHomothetyToward [IsGeodesicSpace X] (p : X) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃ f : X → X, IsHomothetyToward p l f := by
  choose f h1 h2 using fun x => exists_dist_eq_and_dist_eq_sub p x (r := l * dist p x)
    (mul_nonneg hl.1 dist_nonneg) (mul_le_of_le_one_left dist_nonneg hl.2)
  exact ⟨f, h1, fun x => by rw [h2]; ring⟩

theorem IsHomothetyToward.dist_add {p : X} {l : ℝ} {f : X → X} (hf : IsHomothetyToward p l f)
    (x : X) : dist p (f x) + dist (f x) x = dist p x := by
  rw [hf.dist_center, hf.dist_self]; ring

theorem IsHomothetyToward.mapsTo_ball {p : X} {l : ℝ} {f : X → X} (hf : IsHomothetyToward p l f)
    (hl : 0 < l) (R : ℝ) : MapsTo f (Metric.ball p R) (Metric.ball p (l * R)) := fun x hx => by
  rw [Metric.mem_ball, dist_comm] at *
  rw [hf.dist_center]
  exact mul_lt_mul_of_pos_left hx hl

end Between

/-! ### Two sides at a point -/

section Hinge

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p x y x' y' : X}

/-- The law of cosines for the comparison triangle of `p`, `x`, `y`, also for `x = p`
or `y = p`. -/
theorem hav_dist_eq_add_compHav (hx : √κ * dist p x < π) (hy : √κ * dist p y < π) :
    hav κ (dist x y) = hav κ (dist p x - dist p y) + curvatureSine κ (dist p x) *
      curvatureSine κ (dist p y) * compHav κ (dist p x) (dist p y) (dist x y) := by
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h | h
  · obtain rfl := dist_eq_zero.1 h.symm
    simp
  rcases (dist_nonneg (x := p) (y := y)).eq_or_lt with h' | h'
  · obtain rfl := dist_eq_zero.1 h'.symm
    simp [dist_comm]
  rw [mul_comm _ (compHav _ _ _ _), compHav_mul (sn_pos h hx).ne' (sn_pos h' hy).ne']
  ring

theorem compHav_dist_nonneg (hx : √κ * dist p x ≤ π) (hy : √κ * dist p y ≤ π)
    (hxy : √κ * dist x y ≤ π) : 0 ≤ compHav κ (dist p x) (dist p y) (dist x y) := by
  rw [compHav, mul_comm, ← show (dist x y + (dist p x - dist p y)) / 2 =
    (dist x y + dist p x - dist p y) / 2 by ring, ← show (dist x y - (dist p x - dist p y)) / 2 =
    (dist x y - dist p x + dist p y) / 2 by ring, mul_comm (curvatureSine _ _), ← hav_sub_hav,
    ← hav_abs κ (dist p x - dist p y)]
  refine div_nonneg (sub_nonneg.2 (hav_le_hav (abs_nonneg _) ?_ hxy))
    (mul_nonneg (sn_nonneg dist_nonneg hx) (sn_nonneg dist_nonneg hy))
  rw [dist_comm p x, dist_comm p y]
  exact abs_dist_sub_le x y p

/-- One side of a hinge is shortened; the hypothesis `h1` is the comparison for the point `x'` of
the side from `p` to `x`. -/
private theorem hav_hinge_le_aux {S : ℝ} (hx : dist p x' + dist x' x = dist p x)
    (hpx : √κ * dist p x < π) (hpx' : √κ * dist p x' ≤ π)
    (hS : hav κ (dist p x - dist p y) + curvatureSine κ (dist p x) *
      curvatureSine κ (dist p y) * S ≤ hav κ (dist x y))
    (h1 : curvatureSine κ (dist x' x) * hav κ (dist y p) + curvatureSine κ (dist p x') *
        hav κ (dist y x) - 2 * (curvatureSine κ (dist p x / 2) * curvatureSine κ (dist p x' / 2) *
          curvatureSine κ (dist x' x / 2)) ≤ curvatureSine κ (dist p x) * hav κ (dist y x')) :
    hav κ (dist p x' - dist p y) + curvatureSine κ (dist p x') * curvatureSine κ (dist p y) * S ≤
      hav κ (dist x' y) := by
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
  · have h2 : dist p x' = 0 := by
      linarith [dist_nonneg (x := p) (y := x'), dist_nonneg (x := x') (y := x)]
    obtain rfl := dist_eq_zero.1 h2
    simp
  have h2 := stewart_aux κ (dist p y) (dist p x') (dist x' x)
  have h3 : 0 ≤ curvatureSine κ (dist p x') := sn_nonneg dist_nonneg hpx'
  rw [hx] at h2
  rw [dist_comm y p, dist_comm y x, dist_comm y x'] at h1
  refine le_of_mul_le_mul_left ?_ (sn_pos h0 hpx)
  rw [hav_sub_comm κ _ (dist p y)] at hS ⊢
  nlinarith [mul_le_mul_of_nonneg_left hS h3]

/-- **Monotonicity of comparison angles** in an Alexandrov space, as an inequality between
distances. Let `x'` and `y'` be points of shortest paths from `p` to `x` and `y`. The distance of
`x'` and `y'` is at least that in a triangle with the same sides at `p` and the comparison angle of
`x` and `y`. Only `dist p x` and `dist p y` must be less than `π / √κ`; there is no condition on the
perimeter. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.hav_hinge_le [h : IsAlexandrov κ X]
    (hx : dist p x' + dist x' x = dist p x) (hy : dist p y' + dist y' y = dist p y)
    (hpx : √κ * dist p x < π) (hpy : √κ * dist p y < π) :
    hav κ (dist p x' - dist p y') + curvatureSine κ (dist p x') * curvatureSine κ (dist p y') *
      compHav κ (dist p x) (dist p y) (dist x y) ≤ hav κ (dist x' y') := by
  have h1 := hav_hinge_le_aux hx hpx (h.sqrt_mul_dist_le _ _) (hav_dist_eq_add_compHav hpx hpy).ge
    (h.stewart_le κ hx)
  rw [hav_sub_comm, dist_comm x' y, mul_comm (curvatureSine κ (dist p x'))] at h1
  have h2 := hav_hinge_le_aux hy hpy (h.sqrt_mul_dist_le _ _) h1 (h.stewart_le κ hy)
  rwa [hav_sub_comm, dist_comm y' x', mul_comm (curvatureSine κ (dist p y'))] at h2

/-- The comparison in a set of curvature at least `κ ≤ 0`, in the form of Stewart's theorem. -/
private theorem isCBBOn_stewart_le {U : Set X} (h : IsCBBOn κ U) (hκ : κ ≤ 0) {z m : X}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hm : dist x m + dist m y = dist x y) :
    curvatureSine κ (dist m y) * hav κ (dist z x) + curvatureSine κ (dist x m) * hav κ (dist z y) -
        2 * (curvatureSine κ (dist x y / 2) * curvatureSine κ (dist x m / 2) *
          curvatureSine κ (dist m y / 2)) ≤ curvatureSine κ (dist x y) * hav κ (dist z m) := by
  have h0 : √κ = 0 := sqrt_eq_zero_of_nonpos hκ
  have hp : √κ * (dist x y + dist y z + dist z x) < 2 * π := by rw [h0, zero_mul]; positivity
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h1 | h1
  · obtain rfl : x = m := dist_eq_zero.1 (by
      linarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := m) (y := y)])
    simp
  rw [← hm]
  exact (cevianDist_le_iff_stewart (isModelTriangle_dist_add hm hp) dist_nonneg dist_nonneg
    (by rwa [hm]) dist_nonneg (by rw [h0, zero_mul]; exact pi_pos.le)).1 (h.le_dist hx hy hz hm hp)

/-- Monotonicity of comparison angles in a set `U` of curvature at least `κ ≤ 0`, as an inequality
between distances. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.hav_hinge_le {U : Set X} (h : IsCBBOn κ U) (hκ : κ ≤ 0)
    (hpU : p ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hxU' : x' ∈ U)
    (hx : dist p x' + dist x' x = dist p x) (hy : dist p y' + dist y' y = dist p y) :
    hav κ (dist p x' - dist p y') + curvatureSine κ (dist p x') * curvatureSine κ (dist p y') *
      compHav κ (dist p x) (dist p y) (dist x y) ≤ hav κ (dist x' y') := by
  have hbd (t : ℝ) : √κ * t < π := by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  have h1 := hav_hinge_le_aux hx (hbd _) (hbd _).le (hav_dist_eq_add_compHav (hbd _) (hbd _)).ge
    (isCBBOn_stewart_le h hκ hpU hxU hyU hx)
  rw [hav_sub_comm, dist_comm x' y, mul_comm (curvatureSine κ (dist p x'))] at h1
  have h2 := hav_hinge_le_aux hy (hbd _) (hbd _).le h1 (isCBBOn_stewart_le h hκ hpU hyU hxU' hy)
  rwa [hav_sub_comm, dist_comm y' x', mul_comm (curvatureSine κ (dist p y'))] at h2

end Hinge

/-! ### Homotheties -/

section Homothety

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p : X} {l R : ℝ} {f : X → X}

private theorem mul_dist_le_aux (hκ : κ ≤ 0) (hl : l ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {x y x' y' : X}
    (hx : dist p x ≤ R) (hy : dist p y ≤ R) (hx' : dist p x' = l * dist p x)
    (hy' : dist p y' = l * dist p y)
    (h : hav κ (dist p x' - dist p y') + curvatureSine κ (dist p x') *
      curvatureSine κ (dist p y') * compHav κ (dist p x) (dist p y) (dist x y) ≤
        hav κ (dist x' y')) :
    curvatureSine κ (l * R) / curvatureSine κ R * dist x y ≤ dist x' y' := by
  have hbd (t : ℝ) : √κ * t < π := by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  rw [hx', hy'] at h
  exact curvatureSine_div_mul_le hκ hl.1 hl.2 hR dist_nonneg hx dist_nonneg hy
    (compHav_dist_nonneg (κ := κ) (hbd _).le (hbd _).le (hbd _).le) dist_nonneg dist_nonneg
    (hav_dist_eq_add_compHav (hbd _) (hbd _)).le h

/-- **Homotheties do not decrease distances much**: in an Alexandrov space of curvature at least
`κ ≤ 0` a homothety with factor `l` towards `p` satisfies
`dist (f x) (f y) ≥ sn (l R) / sn R * dist x y` in the ball of radius `R` about `p`. (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 10.6.2 (2).) -/
theorem IsHomothetyToward.mul_dist_le [h : IsAlexandrov κ X] (hκ : κ ≤ 0)
    (hf : IsHomothetyToward p l f) (hl : l ∈ Icc (0 : ℝ) 1) (hR : 0 < R) {x y : X}
    (hx : x ∈ Metric.closedBall p R) (hy : y ∈ Metric.closedBall p R) :
    curvatureSine κ (l * R) / curvatureSine κ R * dist x y ≤ dist (f x) (f y) := by
  have hbd (t : ℝ) : √κ * t < π := by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos
  exact mul_dist_le_aux hκ hl hR (Metric.mem_closedBall'.1 hx) (Metric.mem_closedBall'.1 hy)
    (hf.dist_center x) (hf.dist_center y)
    (h.hav_hinge_le (hf.dist_add x) (hf.dist_add y) (hbd _) (hbd _))

/-- The estimate for homotheties in a set `U` of curvature at least `κ ≤ 0`, for points `x'`, `y'`
of shortest paths from `p` to `x` and `y`. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.mul_dist_le {U : Set X} (h : IsCBBOn κ U) (hκ : κ ≤ 0)
    (hl : l ∈ Icc (0 : ℝ) 1) (hR : 0 < R) (hpU : p ∈ U) {x y x' y' : X} (hxU : x ∈ U) (hyU : y ∈ U)
    (hxU' : x' ∈ U) (hx : dist p x ≤ R) (hy : dist p y ≤ R) (hx' : dist p x' = l * dist p x)
    (hxx : dist x' x = (1 - l) * dist p x) (hy' : dist p y' = l * dist p y)
    (hyy : dist y' y = (1 - l) * dist p y) :
    curvatureSine κ (l * R) / curvatureSine κ R * dist x y ≤ dist x' y' :=
  mul_dist_le_aux hκ hl hR hx hy hx' hy' (h.hav_hinge_le hκ hpU hxU hyU hxU'
    (by rw [hx', hxx]; ring) (by rw [hy', hyy]; ring))

/-- In an Alexandrov space of curvature at least `0` a homothety with factor `l` satisfies
`dist (f x) (f y) ≥ l * dist x y` for all points. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 10.6.2 (1).) -/
theorem IsHomothetyToward.mul_dist_le_zero [IsAlexandrov 0 X] (hf : IsHomothetyToward p l f)
    (hl : l ∈ Icc (0 : ℝ) 1) (x y : X) : l * dist x y ≤ dist (f x) (f y) := by
  have h1 := dist_nonneg (x := x) (y := p)
  have h2 := dist_nonneg (x := y) (y := p)
  have hR : 0 < dist x p + dist y p + 1 := by positivity
  have := hf.mul_dist_le (κ := 0) le_rfl hl hR (x := x) (y := y)
    (Metric.mem_closedBall.2 (by linarith)) (Metric.mem_closedBall.2 (by linarith))
  rwa [curvatureSine_zero_left, curvatureSine_zero_left, mul_div_cancel_right₀ _ hR.ne'] at this

end Homothety

end TopComb.AlexandrovVolume
