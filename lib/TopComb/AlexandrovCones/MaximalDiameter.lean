module

public import TopComb.AlexandrovSpaces.Hinge
public import TopComb.MetricCones.Basic

/-!
# Alexandrov spaces of curvature at least one with maximal diameter

Let `X` be an Alexandrov space of curvature at least `1` and let `p`, `q` be points at the largest
possible distance `π`. Then `X` is the spherical suspension over the set of points at distance
`π / 2` from `p` and `q` (`exists_kCone_equator_equiv`). (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 10.4.3.) The space need not be compact.

The proof uses no angles. By the bound for perimeters, every point lies on a shortest path from `p`
to `q`. For two points `x`, `x'` of such a path and a third point `z` the triangle comparison, once
for `x` between `p` and `x'`, once for `x'` between `q` and `x`, gives two opposite inequalities
(`sin_mul_cos_dist_eq`). So `cos d(z, ·)` is a combination of `cos` and `sin` along the path, and
the distance of any two points is given by the law of cosines on the sphere
(`cos_dist_of_meridians`).

* `equator p q`: the points at distance `π / 2` from `p` and `q`.
* `exists_meridian`: shortest paths from `p` to `q` through a given point.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovSpaces

namespace TopComb.AlexandrovCones

variable {X : Type*} [MetricSpace X]

/-- The points at distance `π / 2` from two given points. If the points are the poles of a spherical
suspension, this is its equator. -/
def equator (p q : X) : Set X := {y | dist p y = π / 2 ∧ dist q y = π / 2}

theorem isClosed_equator (p q : X) : IsClosed (equator p q) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

section Alexandrov

variable [h : IsAlexandrov 1 X]

/-- The distance condition for curvature at least `1`, in terms of cosines. -/
theorem cos_dist_mul_sin_le {x y z m : X} (hm : dist x m + dist m y = dist x y) :
    cos (dist z m) * sin (dist x y) ≤
      sin (dist m y) * cos (dist z x) + sin (dist x m) * cos (dist z y) := by
  have h1 := h.stewart_le 1 (z := z) hm
  simp only [hav, curvatureSine_of_pos one_pos, sqrt_one, one_mul, div_one] at h1
  have hs (u : ℝ) : sin (u / 2) ^ 2 = (1 - cos u) / 2 := by
    have h4 := cos_two_mul' (u / 2)
    rw [mul_div_cancel₀ u two_ne_zero] at h4
    linarith [sin_sq_add_cos_sq (u / 2)]
  have h2 : 4 * (sin (dist x y / 2) * sin (dist x m / 2) * sin (dist m y / 2)) =
      sin (dist x m) + sin (dist m y) - sin (dist x y) := by
    rw [← hm, add_div, sin_add, sin_add]
    have e1 := sin_two_mul (dist x m / 2)
    have e2 := cos_two_mul' (dist x m / 2)
    have e3 := sin_two_mul (dist m y / 2)
    have e4 := cos_two_mul' (dist m y / 2)
    have e5 := sin_sq_add_cos_sq (dist x m / 2)
    have e6 := sin_sq_add_cos_sq (dist m y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at e1 e2 e3 e4
    have e7 : cos (dist x m) = 1 - 2 * sin (dist x m / 2) ^ 2 := by linarith
    have e8 : cos (dist m y) = 1 - 2 * sin (dist m y / 2) ^ 2 := by linarith
    rw [e7, e8, e1, e3]
    ring
  rw [hs, hs, hs] at h1
  linarith

variable {p q : X} (hpq : dist p q = π)
include hpq

/-- If `p` and `q` have distance `π`, then every point lies between them. -/
theorem dist_add_dist_eq_pi (x : X) : dist p x + dist x q = π := by
  have h1 := h.perimeter_le 1 p x q
  rw [sqrt_one, one_mul, dist_comm q p, hpq] at h1
  linarith [dist_triangle p x q]

/-- **Distances along a meridian.** Let `p` and `q` have distance `π`, let `x` lie between `p` and
`x'`, and let `z` be any point. The triangle comparison holds with equality. -/
theorem sin_mul_cos_dist_eq {x x' : X} (hx : dist p x + dist x x' = dist p x') (z : X) :
    sin (dist p x') * cos (dist z x) =
      sin (dist x x') * cos (dist p z) + sin (dist p x) * cos (dist z x') := by
  have h1 := dist_add_dist_eq_pi hpq x
  have h2 := dist_add_dist_eq_pi hpq x'
  have h3 := dist_add_dist_eq_pi hpq z
  have h4 := cos_dist_mul_sin_le (z := z) hx
  have h5 := cos_dist_mul_sin_le (x := q) (m := x') (y := x) (z := z) (by
    rw [dist_comm q x', dist_comm x' x, dist_comm q x]
    linarith)
  rw [dist_comm q x', dist_comm x' x, dist_comm q x, show dist x q = π - dist p x by linarith,
    show dist x' q = π - dist p x' by linarith, show dist z q = π - dist p z by linarith,
    sin_pi_sub, sin_pi_sub, cos_pi_sub] at h5
  rw [dist_comm z p] at h4
  linarith

/-- **Meridians**: through every point there is a shortest path from `p` to `q`. -/
theorem exists_meridian (x : X) : ∃ σ : ℝ → X, IsShortestOn σ (Icc 0 π) ∧ σ 0 = p ∧ σ π = q ∧
    σ (dist p x) = x := by
  have := h.isGeodesicSpace
  obtain ⟨τ, hτ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq (x := p) (y := q) (m := x)
    ((dist_add_dist_eq_pi hpq x).trans hpq.symm)
  have h1 := hτ.isShortestOn
  rw [hpq] at h1
  have h0 : τ (0 / π) = p := by rw [zero_div, hτ.source]
  have h2 := h1.dist_zero (t := t * π) ⟨mul_nonneg ht.1 pi_pos.le, by nlinarith [ht.2, pi_pos]⟩
  simp only [h0, mul_div_cancel_right₀ t pi_ne_zero] at h2
  exact ⟨_, h1, h0, by rw [div_self pi_ne_zero, hτ.target],
    by rw [h2, mul_div_cancel_right₀ t pi_ne_zero]⟩

/-- The cosine of the distance from a point `z` to the points of a meridian. -/
theorem cos_dist_meridian {σ : ℝ → X} (hσ : IsShortestOn σ (Icc 0 π)) (h0 : σ 0 = p) (z : X) {r : ℝ}
    (hr : r ∈ Icc 0 π) :
    cos (dist z (σ r)) = cos r * cos (dist p z) + sin r * cos (dist z (σ (π / 2))) := by
  have hm : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hd {t : ℝ} (ht : t ∈ Icc 0 π) : dist p (σ t) = t := h0 ▸ hσ.dist_zero ht
  rcases le_total r (π / 2) with hle | hle
  · have h1 : dist (σ r) (σ (π / 2)) = π / 2 - r := by
      rw [hσ r hr _ hm, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h2 := sin_mul_cos_dist_eq hpq (x := σ r) (x' := σ (π / 2))
      (by rw [hd hr, hd hm, h1]; ring) z
    rw [hd hr, hd hm, h1, sin_pi_div_two, sin_pi_div_two_sub] at h2
    linarith
  · have h1 : dist (σ (π / 2)) (σ r) = r - π / 2 := by
      rw [hσ _ hm r hr, abs_sub_comm, abs_of_nonneg (by linarith)]
    have h2 := sin_mul_cos_dist_eq hpq (x := σ (π / 2)) (x' := σ r)
      (by rw [hd hr, hd hm, h1]; ring) z
    rw [hd hr, hd hm, h1, sin_pi_div_two, ← neg_sub, sin_neg, sin_pi_div_two_sub] at h2
    linarith

/-- **The law of cosines for two meridians**: distances are those of a spherical suspension. -/
theorem cos_dist_of_meridians {σ τ : ℝ → X} (hσ : IsShortestOn σ (Icc 0 π)) (hσ0 : σ 0 = p)
    (hτ : IsShortestOn τ (Icc 0 π)) (hτ0 : τ 0 = p) {r s : ℝ} (hr : r ∈ Icc 0 π)
    (hs : s ∈ Icc 0 π) : cos (dist (σ r) (τ s)) =
      cos r * cos s + sin r * sin s * cos (dist (σ (π / 2)) (τ (π / 2))) := by
  have hm : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have h1 := cos_dist_meridian hpq hσ hσ0 (τ s) hr
  have h2 := cos_dist_meridian hpq hτ hτ0 (σ (π / 2)) hs
  rw [show dist p (τ s) = s from hτ0 ▸ hτ.dist_zero hs, dist_comm (τ s) (σ r),
    dist_comm (τ s) (σ (π / 2))] at h1
  rw [show dist p (σ (π / 2)) = π / 2 from hσ0 ▸ hσ.dist_zero hm, cos_pi_div_two] at h2
  rw [h1, h2]
  ring

/-- The middle point of a meridian lies on the equator. -/
theorem meridian_mem_equator {σ : ℝ → X} (hσ : IsShortestOn σ (Icc 0 π)) (h0 : σ 0 = p) :
    σ (π / 2) ∈ equator p q := by
  have h1 : dist p (σ (π / 2)) = π / 2 :=
    h0 ▸ hσ.dist_zero ⟨by positivity, by linarith [pi_pos]⟩
  have h2 := dist_add_dist_eq_pi hpq (σ (π / 2))
  exact ⟨h1, by rw [dist_comm]; linarith⟩

/-- The equator is not empty. -/
theorem nonempty_equator : (equator p q).Nonempty := by
  obtain ⟨σ, hσ, h0, -⟩ := exists_meridian hpq p
  exact ⟨_, meridian_mem_equator hpq hσ h0⟩

/-- **Alexandrov spaces of curvature at least `1` with maximal diameter are suspensions.** If `p`
and `q` have distance `π`, then there is an isometry of the spherical suspension over the equator
onto the space. It maps the poles to `p` and `q`, and is the identity on the equator. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.4.3.) -/
theorem exists_kCone_equator_equiv : ∃ e : KCone 1 (equator p q) ≃ᵢ X, e apex = p ∧ e coapex = q ∧
    ∀ y : equator p q, e (mk 1 (π / 2) y) = y := by
  choose σ hσ h0 hπ hx using exists_meridian (h := h) hpq
  have hm : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hle (x y : X) : dist x y ≤ π := by simpa using h.sqrt_mul_dist_le x y
  have hy (y : equator p q) : σ y (π / 2) = y := by
    have := hx y
    rwa [y.2.1] at this
  have hd (x : X) {t : ℝ} (ht : t ∈ Icc 0 π) : dist p (σ x t) = t := by
    simpa only [h0] using (hσ x).dist_zero ht
  have hF : IsPolarMap 1 (fun r (y : equator p q) => σ y r) p q := by
    refine ⟨fun r x s y hr hr' hs hs' => ?_, fun r x hr hr' => ?_, fun r x hr hr' => ?_, ?_⟩
    · rw [sqrt_one, one_mul] at hr' hs'
      rw [angDist_eq_dist (show dist x y ≤ π from hle _ _)]
      refine injOn_cos ⟨dist_nonneg, hle _ _⟩ ⟨sideDist_nonneg _ _ _ _, ?_⟩ ?_
      · simpa using sqrt_mul_sideDist_le 1 r s (dist x y)
      · have h1 := cos_dist_of_meridians hpq (hσ x) (h0 x) (hσ y) (h0 y) ⟨hr, hr'⟩ ⟨hs, hs'⟩
        have h2 := cs_sideDist (κ := 1) hr (by simpa using hr') hs (by simpa using hs') (dist x y)
        simp only [curvatureCosine_of_pos one_pos, curvatureSine_of_pos one_pos, sqrt_one, one_mul,
          div_one] at h2
        rw [h1, h2, hy, hy]
        rfl
    · rw [sqrt_one, one_mul] at hr'
      exact hd x ⟨hr, hr'⟩
    · rw [sqrt_one, one_mul] at hr'
      have h1 := dist_add_dist_eq_pi hpq (σ x r)
      rw [hd x ⟨hr, hr'⟩] at h1
      rw [sqrt_one, div_one, abs_of_nonneg (by linarith), dist_comm]
      linarith
    · rw [hpq, sqrt_one, div_one]
  have hsurj (z : X) : z = p ∨ z = q ∨ ∃ (r : ℝ) (y : equator p q), 0 ≤ r ∧ √1 * r ≤ π ∧
      σ y r = z := by
    have hr : dist p z ∈ Icc 0 π := ⟨dist_nonneg, hle _ _⟩
    have hmem := meridian_mem_equator hpq (hσ z) (h0 z)
    refine .inr (.inr ⟨dist p z, ⟨_, hmem⟩, hr.1, by simpa using hr.2, ?_⟩)
    have h1 := cos_dist_of_meridians hpq (hσ (σ z (π / 2))) (h0 _) (hσ z) (h0 z) hr hr
    rw [hy ⟨_, hmem⟩, dist_self, cos_zero, mul_one, ← sq, ← sq, cos_sq_add_sin_sq, hx,
      ← cos_zero] at h1
    exact dist_eq_zero.1 (injOn_cos ⟨dist_nonneg, hle _ _⟩ ⟨le_rfl, pi_pos.le⟩ h1)
  refine ⟨equivOfPolar hF hsurj, equivOfPolar_apex hF hsurj, ofPolar_coapex hF, fun y => ?_⟩
  rw [equivOfPolar_mk _ _ hm.1 (by simpa using hm.2)]
  exact hy y

end Alexandrov

end TopComb.AlexandrovCones
