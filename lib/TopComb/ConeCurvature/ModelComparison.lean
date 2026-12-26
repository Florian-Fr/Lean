module

public import TopComb.MetricCones.ShortestPaths
import TopComb.ModelSpaces.Triangles
import TopComb.NormalBalls.ModelTriangles

/-!
# Triangles in a model space that lie over triangles of the unit sphere

The space of constant curvature `κ` and dimension three is the cone `KCone κ` over the unit sphere.
So a triangle in it with a given origin is described by three distances `r`, `s`, `t` from the
origin and a triangle of the sphere with the sides `α`, `β`, `γ₁ + γ₂`. This file contains the
resulting identities between the functions `sideDist κ` (third side of a triangle, given two sides
and the angle), `cevianDist κ` and `cevianDist 1` (distance of a vertex from a point of the opposite
side). They are statements on real numbers, valid for all `κ`, and contain the part of the theorem
on the curvature of cones that belongs to the model spaces.

Let `x`, `y`, `z` be the vertices of the spherical triangle, with `d(y, z) = α`, `d(z, x) = β`, and
let `w` divide `[x, y]` into the parts `γ₁` and `γ₂`. A point of the segment between `(r, x)` and
`(s, y)` has the form `(ρ, w)`; this is the hypothesis
`sideDist κ r ρ γ₁ + sideDist κ ρ s γ₂ = sideDist κ r s (γ₁ + γ₂)`.

* `cevianDist_sideDist`: if `α + β + γ₁ + γ₂ < 2π`, the distance of `(t, z)` and `(ρ, w)` is
  `sideDist κ t ρ (cevianDist 1 β α γ₁ γ₂)`.
* `cevianDist_sideDist_of_eq`: if the sum is `2π`, the triangle is a great circle, and the angle is
  `min (β + γ₁) (α + γ₂)`.
* `sideDist_min_le_cevianDist`: if the sum is at least `2π`, the distance in the model space is at
  least `sideDist κ t ρ (min (min (β + γ₁) (α + γ₂)) π)`. This is the comparison for a triangle that
  winds around the apex of a cone. It follows from the case of equality, because `cevianDist` is
  monotone in the sides (`cevianDist_mono_sides`).
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.NormalBalls TopComb.ModelSpaces TopComb.Discontinuity

namespace TopComb.ConeCurvature

variable {κ r s t ρ α β γ₁ γ₂ : ℝ}

/-- **The distance from a vertex to a point of the opposite side is monotone** in the two sides at
the vertex. -/
theorem cevianDist_mono_sides {a b a' b' p q : ℝ} (h : IsModelTriangle κ a (p + q) b)
    (h' : IsModelTriangle κ a' (p + q) b') (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : a ≤ a') (hb : b ≤ b') :
    cevianDist κ a b p q ≤ cevianDist κ a' b' p q := by
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    rwa [h.cevianDist_zero_left_part, h'.cevianDist_zero_left_part]
  refine (hav_le_hav_iff (cevianDist_nonneg _ _ _ _ _) (cevianDist_nonneg _ _ _ _ _)
    (sqrt_mul_cevianDist_le _ _ _ _ _) (sqrt_mul_cevianDist_le _ _ _ _ _)).1 ?_
  refine le_of_mul_le_mul_left ?_ (h.sn_pos₂ h0)
  rw [h.stewart hp hq, h'.stewart hp hq]
  have h1 := mul_le_mul_of_nonneg_left (hav_le_hav h.nonneg₁ ha h'.lt₁.le)
    (sn_nonneg hq (h.lt_right hp).le)
  have h2 := mul_le_mul_of_nonneg_left (hav_le_hav h.nonneg₃ hb h'.lt₃.le)
    (sn_nonneg hp (h.lt_left hq).le)
  linarith

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- The model triangle over a triangle of the unit sphere. -/
private theorem sideDist_eq_cevianDist {x y z w : AngSphere E}
    (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) (ht : 0 ≤ t) (ht' : √κ * t ≤ π)
    (hρ : 0 ≤ ρ) (hρ' : √κ * ρ ≤ π)
    (hm : sideDist κ r ρ (dist x w) + sideDist κ ρ s (dist w y) = sideDist κ r s (dist x y))
    (hp : √κ * (sideDist κ r s (dist x y) + sideDist κ s t (dist y z) + sideDist κ t r (dist z x))
      < 2 * π) :
    sideDist κ t ρ (dist z w) = cevianDist κ (sideDist κ t r (dist z x)) (sideDist κ t s (dist z y))
      (sideDist κ r ρ (dist x w)) (sideDist κ ρ s (dist w y)) := by
  simp only [← angDist_angSphere, ← dist_mk_mk hr hr' hρ hρ', ← dist_mk_mk hr hr' hs hs',
    ← dist_mk_mk ht ht' hr hr', ← dist_mk_mk ht ht' hs hs', ← dist_mk_mk ht ht' hρ hρ',
    ← dist_mk_mk hs hs' ht ht', ← dist_mk_mk hρ hρ' hs hs'] at hm hp ⊢
  exact dist_eq_cevianDist hm hp

end Sphere

section

variable (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) (ht : 0 ≤ t)
  (ht' : √κ * t ≤ π) (hρ : 0 ≤ ρ) (hρ' : √κ * ρ ≤ π) (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂)
  (hm : sideDist κ r ρ γ₁ + sideDist κ ρ s γ₂ = sideDist κ r s (γ₁ + γ₂))
  (hp : √κ * (sideDist κ r s (γ₁ + γ₂) + sideDist κ s t α + sideDist κ t r β) < 2 * π)
include hr hr' hs hs' ht ht' hρ hρ' h₁ h₂ hm hp

/-- **The model triangle over a spherical triangle of perimeter less than `2π`**: the angle at the
origin between a vertex and a point of the opposite side is the corresponding distance in the
spherical triangle. -/
theorem cevianDist_sideDist (h : IsModelTriangle 1 β (γ₁ + γ₂) α) :
    cevianDist κ (sideDist κ t r β) (sideDist κ t s α) (sideDist κ r ρ γ₁) (sideDist κ ρ s γ₂) =
      sideDist κ t ρ (cevianDist 1 β α γ₁ γ₂) := by
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hasModelTriangles_angSphere hrank _ _ _ h.swap
  have hlt := h.lt₂
  rw [sqrt_one, one_mul, ← hxy] at hlt
  obtain ⟨w, hw, hxw⟩ := IsCATSpace.exists_between 1 (x := x) (y := y) (t := γ₁)
    (by rwa [sqrt_one, one_mul]) h₁ (by rw [hxy]; linarith)
  have hwy : dist w y = γ₂ := by linarith
  have hper := h.perimeter_lt
  rw [sqrt_one, one_mul] at hper
  have h3 := AngSphere.dist_eq_cevianDist (z := z) hw
    (by rw [hxy, hyz, dist_comm z x, hxz]; linarith)
  rw [dist_comm z x, dist_comm z y, hxz, hyz, hxw, hwy] at h3
  rw [← h3]
  have h4 := sideDist_eq_cevianDist (κ := κ) (x := x) (y := y) (z := z) (w := w) hr hr' hs hs' ht
    ht' hρ hρ' (by rw [hxw, hwy, hxy, hm]) (by rwa [hxy, hyz, dist_comm z x, hxz])
  rw [h4, dist_comm z x, dist_comm z y, hxz, hyz, hxw, hwy]

omit hr hr' hs hs' ht ht' hρ hρ' h₁ h₂ hm hp in
private theorem circlePoint_sub_two_pi (u : ℝ) : circlePoint (u - 2 * π) = circlePoint u := by
  refine Subtype.ext ?_
  rw [coe_circlePoint, coe_circlePoint, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- **The model triangle over a great circle**: the origin lies in the triangle. -/
theorem cevianDist_sideDist_of_eq (hα : α ≤ π) (hβ : β ≤ π) (hγ : γ₁ + γ₂ ≤ π)
    (h : α + β + (γ₁ + γ₂) = 2 * π) :
    cevianDist κ (sideDist κ t r β) (sideDist κ t s α) (sideDist κ r ρ γ₁) (sideDist κ ρ s γ₂) =
      sideDist κ t ρ (min (β + γ₁) (α + γ₂)) := by
  have hxy : dist (circlePoint 0) (circlePoint (γ₁ + γ₂)) = γ₁ + γ₂ := by
    rw [dist_circlePoint, zero_sub, abs_neg, abs_of_nonneg] <;>
      first | positivity | (rw [zero_sub, abs_neg, abs_of_nonneg] <;> first | positivity | linarith)
  have hxw : dist (circlePoint 0) (circlePoint γ₁) = γ₁ := by
    rw [dist_circlePoint, zero_sub, abs_neg, abs_of_nonneg h₁]
    rw [zero_sub, abs_neg, abs_of_nonneg h₁]; linarith
  have hwy : dist (circlePoint γ₁) (circlePoint (γ₁ + γ₂)) = γ₂ := by
    have : |γ₁ - (γ₁ + γ₂)| = γ₂ := by rw [abs_of_nonpos] <;> linarith
    rw [dist_circlePoint, this]; rw [this]; linarith
  have hzx : dist (circlePoint (-β)) (circlePoint 0) = β := by
    have : |-β - 0| = β := by rw [abs_of_nonpos] <;> linarith
    rw [dist_circlePoint, this]; rwa [this]
  have hzy : dist (circlePoint (-β)) (circlePoint (γ₁ + γ₂)) = α := by
    have : |-β - (γ₁ + γ₂ - 2 * π)| = α := by rw [abs_of_nonneg] <;> linarith
    rw [← circlePoint_sub_two_pi (γ₁ + γ₂), dist_circlePoint, this]; rwa [this]
  have hzw : dist (circlePoint (-β)) (circlePoint γ₁) = min (β + γ₁) (α + γ₂) := by
    rcases le_total (β + γ₁) π with h3 | h3
    · have : |-β - γ₁| = β + γ₁ := by rw [abs_of_nonpos] <;> linarith
      rw [dist_circlePoint, this, min_eq_left (by linarith)]; rwa [this]
    · have : |-β - (γ₁ - 2 * π)| = α + γ₂ := by rw [abs_of_nonneg] <;> linarith
      rw [← circlePoint_sub_two_pi γ₁, dist_circlePoint, this, min_eq_right (by linarith)]
      rw [this]; linarith
  have h4 := sideDist_eq_cevianDist (κ := κ) (x := circlePoint 0) (y := circlePoint (γ₁ + γ₂))
    (z := circlePoint (-β)) (w := circlePoint γ₁) hr hr' hs hs' ht ht' hρ hρ'
    (by rw [hxw, hwy, hxy, hm]) (by rwa [hxy, dist_comm (circlePoint (γ₁ + γ₂)), hzy, hzx])
  rw [hzx, hzy, hxw, hwy, hzw] at h4
  exact h4.symm

/-- **A triangle that winds around the origin**: if the angles at the origin have sum at least `2π`,
the distance of a vertex from a point of the opposite side in the model triangle with the same sides
is at least the length obtained from the smaller one of the two angles on the way around. -/
theorem sideDist_min_le_cevianDist (hα : α ≤ π) (hβ : β ≤ π) (hγ : γ₁ + γ₂ ≤ π)
    (h : 2 * π ≤ α + β + (γ₁ + γ₂)) :
    sideDist κ t ρ (min (min (β + γ₁) (α + γ₂)) π) ≤
      cevianDist κ (sideDist κ t r β) (sideDist κ t s α) (sideDist κ r ρ γ₁)
        (sideDist κ ρ s γ₂) := by
  -- Decrease `α` and `β` such that the sum becomes `2π`.
  obtain ⟨α', β', hα', hβ', hsum, hmin⟩ : ∃ α' β', α' ≤ α ∧ β' ≤ β ∧ α' + β' + (γ₁ + γ₂) = 2 * π ∧
      min (min (β + γ₁) (α + γ₂)) π = min (β' + γ₁) (α' + γ₂) := by
    rcases le_total (β + γ₁) π with h3 | h3
    · refine ⟨2 * π - (γ₁ + γ₂) - β, β, by linarith, le_rfl, by ring, ?_⟩
      rw [min_eq_left (a := β + γ₁) (by linarith), min_eq_left h3, min_eq_left (by linarith)]
    rcases le_total (α + γ₂) π with h4 | h4
    · refine ⟨α, 2 * π - (γ₁ + γ₂) - α, le_rfl, by linarith, by ring, ?_⟩
      rw [min_eq_right (a := β + γ₁) (by linarith), min_eq_left h4, min_eq_right (by linarith)]
    · refine ⟨π - γ₂, π - γ₁, by linarith, by linarith, by ring, ?_⟩
      rw [min_eq_right (le_min h3 h4), sub_add_cancel, sub_add_cancel, min_self]
  have hα0 : 0 ≤ α' := by linarith
  have hβ0 : 0 ≤ β' := by linarith
  have e1 : sideDist κ s t α' ≤ sideDist κ s t α := sideDist_le_sideDist hs hs' ht ht' hα0 hα' hα
  have e2 : sideDist κ t r β' ≤ sideDist κ t r β := sideDist_le_sideDist ht ht' hr hr' hβ0 hβ' hβ
  have hp1 : √κ * (sideDist κ r s (γ₁ + γ₂) + sideDist κ s t α' + sideDist κ t r β') < 2 * π :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt hp
  rw [hmin, ← cevianDist_sideDist_of_eq hr hr' hs hs' ht ht' hρ hρ' h₁ h₂ hm hp1 (hα'.trans hα)
    (hβ'.trans hβ) hγ hsum]
  -- The triangle inequalities for the four triangles in the model space.
  have key {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) (hab : γ₁ + γ₂ ≤ a + b)
      (hab' : a ≤ b + (γ₁ + γ₂)) (hab'' : b ≤ a + (γ₁ + γ₂))
      (hq : √κ * (sideDist κ r s (γ₁ + γ₂) + sideDist κ s t a + sideDist κ t r b) < 2 * π) :
      IsModelTriangle κ (sideDist κ t r b) (sideDist κ r ρ γ₁ + sideDist κ ρ s γ₂)
        (sideDist κ t s a) := by
    have hc : γ₁ + γ₂ ∈ Icc 0 π := ⟨by positivity, hγ⟩
    rw [hm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideDist_comm κ t r, sideDist_comm κ t s]
      exact sideDist_triangle hr hr' hs hs' ht ht' hc ha hb (by linarith)
    · rw [sideDist_comm κ t r]
      exact sideDist_triangle hr hr' ht ht' hs hs' hb ha hc (by linarith)
    · exact sideDist_triangle ht ht' hr hr' hs hs' hb hc ha (by linarith)
    · rw [sideDist_comm κ t s]
      convert hq using 2
      ring
  refine cevianDist_mono_sides
    (key ⟨hα0, hα'.trans hα⟩ ⟨hβ0, hβ'.trans hβ⟩ ?_ ?_ ?_ hp1)
    (key ⟨hα0.trans hα', hα⟩ ⟨hβ0.trans hβ', hβ⟩ ?_ ?_ ?_ hp) (sideDist_nonneg _ _ _ _)
    (sideDist_nonneg _ _ _ _) e2 (by rwa [sideDist_comm κ t s, sideDist_comm κ t s]) <;>
  linarith

end

end TopComb.ConeCurvature
