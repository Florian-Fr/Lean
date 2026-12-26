module

public import TopComb.AlexandrovCones.ConeBases
public import TopComb.AlexandrovCones.MaximalDiameter
public import TopComb.MetricCones.Scaling
import TopComb.AlexandrovSpaces.Spheres
import TopComb.MetricCones.Topology

/-!
# Spaces of maximal diameter and spherical suspensions

* `isAlexandrov_or_isAntipodalPair_equator`: in an Alexandrov space of curvature at least `1` with
  points `p`, `q` at distance `π`, the equator (the points at distance `π / 2` from `p` and `q`) is
  an Alexandrov space of curvature at least `1`, or consists of two points at distance `π`.
* `isAlexandrov_and_exists_dist_eq_pi_iff`: **the Alexandrov spaces of curvature at least `1` with
  two points at distance `π` are the spherical suspensions over spaces of these two kinds**. (D.
  Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.4.3.)
* `IsAntipodalPair.nonempty_circle_equiv`, `isAlexandrov_equator`: the second kind occurs only for
  the circle of length `2π`.
* `isAntipodalPair_of_circle_equiv`: the circle is not the suspension over an Alexandrov space, so
  the second kind is necessary.
* `equatorEquiv`: the base of a suspension is the equator of its poles. In particular, it is
  determined by the space and the poles.
* `exists_kCone_equiv_of_dist_eq`: the statement for curvature at least `κ > 0` and points at
  distance `π / √κ`.
-/

@[expose] public section

open Real Set Module TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovSpaces TopComb.MetricConvergence TopComb.Discontinuity
open scoped InnerProductSpace

universe u

namespace TopComb.AlexandrovCones

variable {X : Type*} [MetricSpace X]

/-! ### The equator -/

section Alexandrov

variable [h : IsAlexandrov 1 X] {p q : X}

/-- The equator of two points at distance `π` in an Alexandrov space of curvature at least `1` is an
Alexandrov space of curvature at least `1`, or consists of two points at distance `π`. -/
theorem isAlexandrov_or_isAntipodalPair_equator (hpq : dist p q = π) :
    IsAlexandrov 1 (equator p q) ∨ IsAntipodalPair (equator p q) := by
  obtain ⟨e, -⟩ := exists_kCone_equator_equiv hpq
  have : IsAlexandrov 1 (KCone 1 (equator p q)) := .of_isometryEquiv e.symm
  refine isAlexandrov_or_isAntipodalPair 1 fun x y => ?_
  have h1 := h.sqrt_mul_dist_le (x : X) y
  rwa [sqrt_one, one_mul] at h1

end Alexandrov

/-! ### The base of a suspension is its equator -/

/-- The distance of two points of the cone at distance `π / 2` from the first pole of a spherical
suspension. -/
theorem dist_mk_pi_div_two {Y : Type*} [MetricSpace Y] (hY : ∀ x y : Y, dist x y ≤ π) (x y : Y) :
    dist (mk 1 (π / 2) x) (mk 1 (π / 2) y) = dist x y := by
  have hm : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  refine injOn_cos ⟨dist_nonneg, by simpa using KCone.sqrt_mul_dist_le (mk 1 (π / 2) x) (mk 1 _ y)⟩
    ⟨dist_nonneg, hY _ _⟩ ?_
  rw [cos_dist_mk_mk hm hm, angDist_eq_dist (hY x y)]
  simp

/-- The points `(π / 2, y)` of a spherical suspension lie on the equator of the poles. -/
theorem mk_mem_equator {Y : Type*} [MetricSpace Y] (y : Y) :
    mk 1 (π / 2) y ∈ equator (apex : KCone 1 Y) coapex := by
  have h : radius (mk 1 (π / 2) y) = π / 2 :=
    radius_mk (by positivity) (by rw [sqrt_one]; linarith [pi_pos]) y
  refine ⟨by rw [dist_apex_left, h], ?_⟩
  rw [dist_coapex_left, h, sqrt_one, div_one, abs_of_nonneg] <;> linarith [pi_pos]

/-- **The base of a spherical suspension is the equator of its poles**: the map `y ↦ (π / 2, y)` is
an isometry. -/
noncomputable def equatorEquiv {Y : Type*} [MetricSpace Y] (hY : ∀ x y : Y, dist x y ≤ π) :
    Y ≃ᵢ equator (apex : KCone 1 Y) coapex where
  toEquiv := Equiv.ofBijective (fun y => ⟨mk 1 (π / 2) y, mk_mem_equator y⟩) <| by
    refine ⟨fun x y hxy => ?_, fun ⟨z, hz, hz'⟩ => ?_⟩
    · rw [← dist_eq_zero, ← dist_mk_pi_div_two hY, dist_eq_zero]
      exact congrArg Subtype.val hxy
    · rw [dist_apex_left] at hz
      rcases z.eq_apex_or_eq_coapex_or_exists with h | h | ⟨r, y, hr0, hr1, h⟩
      · rw [h, radius_apex] at hz
        linarith [pi_pos]
      · rw [h, radius_coapex, sqrt_one] at hz
        linarith [pi_pos]
      · refine ⟨y, Subtype.ext ?_⟩
        rw [h, radius_mk hr0.le hr1.le] at hz
        exact (h.trans (by rw [hz])).symm
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_mk_pi_div_two hY x y

/-- An isometry maps the equator of `p` and `q` onto the equator of the images. -/
def equatorCongr {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) (p q : X) :
    equator p q ≃ᵢ equator (e p) (e q) where
  toEquiv := e.toEquiv.subtypeEquiv fun x => by
    change x ∈ equator p q ↔ e x ∈ equator (e p) (e q)
    simp [equator, e.dist_eq]
  isometry_toFun := Isometry.of_dist_eq fun x y => e.dist_eq x y

/-! ### Suspensions -/

/-- **Spaces of maximal diameter.** A metric space is an Alexandrov space of curvature at least `1`
with two points at distance `π` if and only if it is isometric to the spherical suspension over a
nonempty space that is an Alexandrov space of curvature at least `1` or consists of two points at
distance `π`. The base can be taken as a subset of the space. (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 10.4.3, where the space is compact.) -/
theorem isAlexandrov_and_exists_dist_eq_pi_iff : (IsAlexandrov 1 X ∧ ∃ p q : X, dist p q = π) ↔
    ∃ Y : Set X, Y.Nonempty ∧ (IsAlexandrov 1 Y ∨ IsAntipodalPair Y) ∧
      Nonempty (KCone 1 Y ≃ᵢ X) := by
  constructor
  · rintro ⟨h, p, q, hpq⟩
    obtain ⟨e, -⟩ := exists_kCone_equator_equiv hpq
    exact ⟨_, nonempty_equator hpq, isAlexandrov_or_isAntipodalPair_equator hpq, ⟨e⟩⟩
  · rintro ⟨Y, hY, h, ⟨e⟩⟩
    have := hY.to_subtype
    have : IsAlexandrov 1 (KCone 1 Y) :=
      h.elim (fun _ => isAlexandrov_kCone 1) fun h => h.isAlexandrov_kCone 1
    refine ⟨.of_isometryEquiv e, e apex, e coapex, ?_⟩
    rw [e.dist_eq, dist_apex_left, radius_coapex, sqrt_one, div_one]

/-! ### The circle -/

/-- The unit sphere of `ℝ × ℝ` is the unit circle of the complex plane. -/
private theorem nonempty_angSphere_prod_equiv :
    Nonempty (AngSphere (WithLp 2 (ℝ × ℝ)) ≃ᵢ AngSphere ℂ) := by
  have h : finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  exact ⟨AngSphere.mapEquiv (((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr.trans
    Complex.orthonormalBasisOneI.repr.symm)⟩

/-- The suspension over two points at distance `π` is the unit circle with the angular metric. -/
theorem IsAntipodalPair.nonempty_circle_equiv (h : IsAntipodalPair X) :
    Nonempty (KCone 1 X ≃ᵢ AngSphere ℂ) := by
  obtain ⟨e⟩ := h.exists_equiv_angSphere
  obtain ⟨f⟩ := nonempty_angSphere_prod_equiv
  exact ⟨((KCone.congr 1 e.toEquiv e.isometry.angDist_eq).trans (sphereEquiv ℝ)).trans f⟩

/-- If an Alexandrov space of curvature at least `1` with points `p`, `q` at distance `π` is not
isometric to the circle of length `2π`, then the equator is an Alexandrov space of curvature at
least `1`. -/
theorem isAlexandrov_equator [IsAlexandrov 1 X] {p q : X} (hpq : dist p q = π)
    (hX : IsEmpty (X ≃ᵢ AngSphere ℂ)) : IsAlexandrov 1 (equator p q) := by
  refine (isAlexandrov_or_isAntipodalPair_equator hpq).resolve_right fun h => ?_
  obtain ⟨e, -⟩ := exists_kCone_equator_equiv hpq
  obtain ⟨f⟩ := h.nonempty_circle_equiv
  exact hX.false (e.symm.trans f)

/-- The circle of length `2π`, as the unit circle of the complex plane with the angular metric, is
an Alexandrov space of curvature at least `1`. -/
theorem isAlexandrov_circle : IsAlexandrov 1 (AngSphere ℂ) :=
  isAlexandrov_angSphere (by
    rw [← finrank_eq_rank, Complex.finrank_real_complex]
    norm_num)

/-- The equator of two opposite points of the circle consists of two opposite points. -/
theorem isAntipodalPair_equator_circle {p q : AngSphere ℂ} (hpq : dist p q = π) :
    IsAntipodalPair (equator p q) := by
  have := isAlexandrov_circle
  obtain ⟨y, hy⟩ := nonempty_equator hpq
  have hn (z : AngSphere ℂ) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.sq_norm (z : ℂ)
    rw [z.coe_norm, Complex.normSq_apply] at h1
    linarith
  -- a point of the equator is `p` multiplied by `i` or `-i`
  have key {z : AngSphere ℂ} (hz : z ∈ equator p q) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      (z : ℂ).re = -t * (p : ℂ).im ∧ (z : ℂ).im = t * (p : ℂ).re := by
    have h0 : ⟪(p : ℂ), z⟫_ℝ = 0 := by
      rw [← cos_angDist_angSphere, angDist_angSphere, hz.1, cos_pi_div_two]
    rw [Complex.inner] at h0
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h0
    have h1 := hn p
    have h2 := hn z
    refine ⟨(p : ℂ).re * (z : ℂ).im - (p : ℂ).im * (z : ℂ).re,
      sq_eq_sq_iff_eq_or_eq_neg.1 (?_ : _ = (1 : ℝ) ^ 2), ?_, ?_⟩
    · linear_combination (z : ℂ).re ^ 2 * h1 + (z : ℂ).im ^ 2 * h1 + h2 -
        ((p : ℂ).re * (z : ℂ).re + (p : ℂ).im * (z : ℂ).im) * h0
    · linear_combination -(z : ℂ).re * h1 + (p : ℂ).re * h0
    · linear_combination -(z : ℂ).im * h1 + (p : ℂ).im * h0
  have hy' : -y ∈ equator p q :=
    ⟨by rw [AngSphere.dist_neg_right, hy.1]; ring, by rw [AngSphere.dist_neg_right, hy.2]; ring⟩
  refine ⟨⟨y, hy⟩, ⟨-y, hy'⟩, AngSphere.dist_self_neg y, fun z => ?_⟩
  obtain ⟨t, ht, h1, h2⟩ := key hy
  obtain ⟨u, hu, h3, h4⟩ := key z.2
  have h5 : u = t ∨ u = -t := by
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num
  refine h5.imp (fun h => Subtype.ext (AngSphere.ext (Complex.ext ?_ ?_))) fun h =>
    Subtype.ext (AngSphere.ext (Complex.ext ?_ ?_))
  · rw [h3, h1, h]
  · rw [h4, h2, h]
  · rw [h3, AngSphere.coe_neg, Complex.neg_re, h1, h]; ring
  · rw [h4, AngSphere.coe_neg, Complex.neg_im, h2, h]; ring

/-- **The circle is not the suspension over an Alexandrov space**: if the suspension over a space
with distances at most `π` is isometric to the circle of length `2π`, then the space consists of two
points at distance `π`. -/
theorem isAntipodalPair_of_circle_equiv (hX : ∀ x y : X, dist x y ≤ π)
    (e : KCone 1 X ≃ᵢ AngSphere ℂ) : IsAntipodalPair X := by
  have hpq : dist (e apex) (e coapex) = π := by
    rw [e.dist_eq, dist_apex_left, radius_coapex, sqrt_one, div_one]
  exact (isAntipodalPair_equator_circle hpq).of_isometryEquiv
    ((equatorEquiv hX).trans (equatorCongr e apex coapex)).symm

/-! ### Curvature at least `κ` -/

/-- **Maximal diameter for curvature at least `κ > 0`**: an Alexandrov space of curvature at least
`κ` with points `p`, `q` at distance `π / √κ` is isometric to the `κ`-suspension, with the poles `p`
and `q`, over a nonempty space that is an Alexandrov space of curvature at least `1` or consists of
two points at distance `π`. The base is compact if the space is compact. -/
theorem exists_kCone_equiv_of_dist_eq {X : Type u} [MetricSpace X] {κ : ℝ} (hκ : 0 < κ)
    [IsAlexandrov κ X] {p q : X} (hpq : dist p q = π / √κ) :
    ∃ (Y : Type u) (_ : MetricSpace Y), Nonempty Y ∧ (CompactSpace X → CompactSpace Y) ∧
      (IsAlexandrov 1 Y ∨ IsAntipodalPair Y) ∧
        ∃ e : KCone κ Y ≃ᵢ X, e apex = p ∧ e coapex = q := by
  have hc : 0 < √κ := sqrt_pos.2 hκ
  have : NeZero √κ := ⟨hc.ne'⟩
  have h1 : κ / √κ ^ 2 = 1 := by rw [sq_sqrt hκ.le, div_self hκ.ne']
  have : IsAlexandrov 1 (ScaledSpace √κ X) := h1 ▸ IsAlexandrov.scaledSpace (κ := κ) √κ
  have hd : dist (toScaled √κ p) (toScaled √κ q) = π := by
    rw [dist_toScaled, abs_of_pos hc, hpq, mul_div_cancel₀ _ hc.ne']
  obtain ⟨e, he, he', -⟩ := exists_kCone_equator_equiv hd
  have hY := nonempty_equator hd
  obtain ⟨y, hy⟩ := hY
  -- the cone for `κ`, scaled by `√κ`, is the cone for `1`
  obtain ⟨f, hf, hf'⟩ : ∃ f : KCone 1 (equator (toScaled √κ p) (toScaled √κ q)) ≃ᵢ
      ScaledSpace √κ (KCone κ (equator (toScaled √κ p) (toScaled √κ q))),
      f apex = toScaled √κ apex ∧ f coapex = toScaled √κ coapex := by
    have h2 := scaleEquiv_mk (κ := κ) hc le_rfl (by rw [mul_zero]; positivity)
      (⟨y, hy⟩ : equator (toScaled √κ p) (toScaled √κ q))
    have h3 := scaleEquiv_mk (κ := κ) hc pi_pos.le le_rfl
      (⟨y, hy⟩ : equator (toScaled √κ p) (toScaled √κ q))
    rw [zero_div, KCone.mk_zero, KCone.mk_zero] at h2
    rw [KCone.mk_pi_div] at h3
    generalize scaleEquiv κ (equator (toScaled √κ p) (toScaled √κ q)) hc = g at h2 h3
    revert g
    rw [h1]
    intro g h2 h3
    refine ⟨g, h2, ?_⟩
    rw [← h3, ← KCone.mk_pi_div ⟨y, hy⟩, sqrt_one, div_one]
  refine ⟨_, inferInstance, ⟨⟨y, hy⟩⟩, fun _ => ?_, isAlexandrov_or_isAntipodalPair_equator hd,
    ⟨((toScaled √κ).trans (f.symm.trans e).toEquiv).trans (toScaled √κ).symm, ?_⟩, ?_, ?_⟩
  · exact isCompact_iff_compactSpace.1 (isClosed_equator _ _).isCompact
  · refine Isometry.of_dist_eq fun x y => ?_
    refine mul_left_cancel₀ (abs_pos.2 hc.ne').ne' ?_
    rw [← dist_toScaled, ← dist_toScaled]
    exact (f.symm.trans e).dist_eq _ _
  · change (toScaled √κ).symm (e (f.symm (toScaled √κ apex))) = p
    rw [← hf, f.symm_apply_apply, he, Equiv.symm_apply_apply]
  · change (toScaled √κ).symm (e (f.symm (toScaled √κ coapex))) = q
    rw [← hf', f.symm_apply_apply, he', Equiv.symm_apply_apply]

end TopComb.AlexandrovCones
