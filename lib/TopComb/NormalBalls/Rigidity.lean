module

public import TopComb.LengthSpaces.FirstVariation
public import TopComb.NormalBalls.ModelCevians
public import TopComb.NormalBalls.VertexAngle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# The case of equality in the triangle comparison

Let `a`, `b`, `c` be three points of a CAT(κ) space with perimeter less than `2π / √κ`. This file
shows that the following conditions are equivalent (`IsCATSpace.rigidity_tfae`):

* the angle at `a` is equal to the comparison angle;
* for one point `x` between `a` and `c`, different from both, the distance `dist b x` is equal to
  the corresponding distance in the model triangle;
* all three angles are equal to the comparison angles;
* all points of the triangle that is spanned by the shortest paths from `b` to the side from `a` to
  `c` have the distances of the corresponding points of the model triangle. This is stated by the
  comparison angles at `b`; `ModelTriangles.lean` gives the isometry with the model triangle.

The proof does not use a model plane. The step from one point `x` to all points between `a` and `c`
is the strict monotonicity of cevians; the step from these distances to the angle at `a` is the
first variation formula; the step from the angle at `a` to the distances of points on the two sides
at `a` is the monotonicity of comparison angles.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Proposition 9.1.19.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

variable {X : Type*} {κ : ℝ}

section Perimeter

variable [PseudoMetricSpace X] {a b c u v x y : X}

/-- The perimeter of a triangle with vertices on two sides of a triangle. -/
theorem perimeter_sides (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (hu : dist a u + dist u b = dist a b) (hv : dist a v + dist v c = dist a c) :
    √κ * (dist a u + dist u v + dist v a) < 2 * π :=
  perimeter_rotate (perimeter_swap (perimeter_left_lt hv
    (perimeter_rotate (perimeter_swap (perimeter_left_lt hu hp)))))

/-- The perimeter of a triangle with one side contained in a side of a triangle. -/
theorem perimeter_base (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (hx : dist a x + dist x y = dist a y) (hy : dist a y + dist y c = dist a c) :
    √κ * (dist x b + dist b y + dist y x) < 2 * π := by
  have h1 := perimeter_left_lt hy (perimeter_rotate (perimeter_swap hp))
  have h2 := perimeter_left_lt (between_swap hx) (perimeter_swap h1)
  exact perimeter_rotate h2

/-- Every side of a triangle of perimeter less than `2π / √κ` is shorter than `π / √κ`. -/
theorem sqrt_mul_dist_lt_of_perimeter (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) :
    √κ * dist a b < π := (isModelTriangle_dist hp).lt₂

end Perimeter

variable [MetricSpace X] {a b c u v x y z x₀ : X}

theorem compAngle_abs_sub {s t : ℝ} : compAngle κ s t |s - t| = 0 := by
  have h : compHav κ s t |s - t| = 0 := by
    unfold compHav
    rcases abs_cases (s - t) with h | h
    · rw [h.1, show (s - t - s + t) / 2 = 0 by ring, curvatureSine_zero_right]; simp
    · rw [h.1, show (-(s - t) + s - t) / 2 = 0 by ring, curvatureSine_zero_right]; simp
  rw [compAngle, h]; simp

/-- Two points between `x` and `y` have the difference of their distances from `x` as distance, if
the shortest path from `x` to `y` is unique. -/
theorem IsCATSpace.dist_eq_abs_sub [IsCATSpace κ X] (hd : √κ * dist x y < π)
    (hu : dist x u + dist u y = dist x y) (hv : dist x v + dist v y = dist x y) :
    dist u v = |dist x u - dist x v| := by
  obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x)
    (mem_univ y) hd
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_isShortestOn hγ
  have key {w : X} (hw : dist x w + dist w y = dist x y) :
      dist x w ∈ Icc 0 (dist x y) ∧ σ (dist x w) = w := by
    have ht : dist x w ∈ Icc 0 (dist x y) := ⟨dist_nonneg, by
      linarith [dist_nonneg (x := w) (y := y)]⟩
    refine ⟨ht, IsCATSpace.eq_of_between hd (IsShortestOn.dist_add_dist_eq h1 h2 h3 ht) hw ?_⟩
    have := h1.dist_zero ht
    rwa [h2] at this
  have := h1 _ (key hu).1 _ (key hv).1
  rwa [(key hu).2, (key hv).2] at this

/-- If `z` is between `x` and `y` and `u` is between `x` and `z`, then `u` is between `x` and `y`
and `z` is between `u` and `y`. -/
theorem between_trans (hz : dist x z + dist z y = dist x y) (hu : dist x u + dist u z = dist x z) :
    dist x u + dist u y = dist x y ∧ dist u z + dist z y = dist u y := by
  have h1 := dist_triangle x u y
  have h2 := dist_triangle u z y
  constructor <;> linarith

/-! ### Equality for the angle -/

section Angle

variable [IsCATSpace κ X]

/-- **The angle of a triangle in a CAT(κ) space is at most the comparison angle.** -/
theorem IsCATSpace.vertexAngle_le (hab : a ≠ b) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) :
    vertexAngle a b c ≤ compAngle κ (dist a b) (dist a c) (dist b c) := by
  have hC := IsCATSpace.isCATOn (κ := κ) (univ : Set X)
  have h1 := sqrt_mul_dist_lt_of_perimeter hp
  have h2 : √κ * dist a c < π := by
    rw [dist_comm]; exact sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_rotate hp))
  obtain ⟨γ, hγ⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ b) h1
  obtain ⟨η, hη⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ c) h2
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, e1, e2, e3, -⟩ := exists_isShortestOn hη
  rw [IsCATSpace.vertexAngle_eq_upperAngle κ g1 (dist_pos.2 hab) h1 g2 g3 e1 (dist_pos.2 hac) h2
    e2 e3]
  have := IsCATSpace.upperAngle_le (κ := κ) (dist_pos.2 hab) (dist_pos.2 hac) g1 e1
    (g2.trans e2.symm) (by rw [g3, e3, dist_comm a c]; exact hp)
  rwa [g3, e3] at this

/-- The angle at `a` of the triangle `a`, `u`, `v` is the angle of the triangle `a`, `b`, `c`, if
`u` is between `a` and `b` and `v` is between `a` and `c`. -/
theorem IsCATSpace.vertexAngle_eq_of_between (hb : √κ * dist a b < π) (hc : √κ * dist a c < π)
    (hu : dist a u + dist u b = dist a b) (hv : dist a v + dist v c = dist a c) (hau : a ≠ u)
    (hav : a ≠ v) : vertexAngle a u v = vertexAngle a b c := by
  have hC := IsCATSpace.isCATOn (κ := κ) (univ : Set X)
  obtain ⟨γ, hγ⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ b) hb
  obtain ⟨η, hη⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ c) hc
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, e1, e2, e3, -⟩ := exists_isShortestOn hη
  have key {b u : X} {γ : ℝ → X} (hb : √κ * dist a b < π) (g1 : IsShortestOn γ (Icc 0 (dist a b)))
      (g2 : γ 0 = a) (g3 : γ (dist a b) = b) (hu : dist a u + dist u b = dist a b) :
      dist a u ≤ dist a b ∧ γ (dist a u) = u := by
    have ht : dist a u ∈ Icc 0 (dist a b) := ⟨dist_nonneg, by
      linarith [dist_nonneg (x := u) (y := b)]⟩
    refine ⟨ht.2, IsCATSpace.eq_of_between hb (IsShortestOn.dist_add_dist_eq g1 g2 g3 ht) hu ?_⟩
    have := g1.dist_zero ht
    rwa [g2] at this
  obtain ⟨l1, m1⟩ := key hb g1 g2 g3 hu
  obtain ⟨l2, m2⟩ := key hc e1 e2 e3 hv
  have s {r s : ℝ} (h : r ≤ s) (h' : √κ * s < π) : √κ * r < π :=
    (mul_le_mul_of_nonneg_left h (sqrt_nonneg κ)).trans_lt h'
  rw [IsCATSpace.vertexAngle_eq_upperAngle κ g1 (dist_pos.2 hau |>.trans_le l1) hb g2 g3 e1
      (dist_pos.2 hav |>.trans_le l2) hc e2 e3,
    IsCATSpace.vertexAngle_eq_upperAngle κ (g1.mono (Icc_subset_Icc_right l1)) (dist_pos.2 hau)
      (s l1 hb) g2 m1 (e1.mono (Icc_subset_Icc_right l2)) (dist_pos.2 hav) (s l2 hc) e2 m2]

/-- **Equality for the angle at `a`**: if the angle at `a` is equal to the comparison angle, then
the same holds for all triangles `a`, `u`, `v` with `u` between `a` and `b` and `v` between `a` and
`c`, and the comparison angle at `a` is the same for all of them. -/
theorem IsCATSpace.compAngle_eq_of_vertexAngle_eq
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c))
    (hu : dist a u + dist u b = dist a b) (hv : dist a v + dist v c = dist a c) (hau : a ≠ u)
    (hav : a ≠ v) : compAngle κ (dist a u) (dist a v) (dist u v) =
      compAngle κ (dist a b) (dist a c) (dist b c) := by
  have h1 := sqrt_mul_dist_lt_of_perimeter hp
  have h2 : √κ * dist a c < π := by
    rw [dist_comm]; exact sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_rotate hp))
  refine le_antisymm ((IsCATSpace.isCATOn (κ := κ) univ).compAngle_le_compAngle (mem_univ a)
    (mem_univ b) (mem_univ c) (mem_univ u) hu hv hp (dist_pos.2 hau) (dist_pos.2 hav)) ?_
  rw [← h, ← IsCATSpace.vertexAngle_eq_of_between h1 h2 hu hv hau hav]
  exact IsCATSpace.vertexAngle_le hau hav (perimeter_sides hp hu hv)

/-- If the angle at `a` is equal to the comparison angle, then the distances of `b` to the points
between `a` and `c` are those of the model triangle. -/
theorem IsCATSpace.dist_eq_cevianDist_of_vertexAngle_eq (hab : a ≠ b)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c))
    (hx : dist a x + dist x c = dist a c) :
    dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c) := by
  have hp' := perimeter_rotate (perimeter_swap hp)
  rcases eq_or_ne a x with rfl | hax
  · exact dist_eq_cevianDist_of_left hx hp' (dist_self _)
  refine le_antisymm ((IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ a) (mem_univ c)
    (mem_univ b) hx hp') ?_
  have h1 := isModelTriangle_dist_add hx hp'
  have h2 := IsCATSpace.compAngle_eq_of_vertexAngle_eq hp h (u := b) (v := x) (by simp) hx
    hab hax
  have h3 : IsModelTriangle κ (dist b a) (dist a x) (dist b x) :=
    isModelTriangle_dist (perimeter_left_lt hx hp')
  rw [cevianDist_le_iff_le_compAngle h1 (dist_pos.2 hab.symm) (dist_pos.2 hax) dist_nonneg h3, hx,
    dist_comm b a]
  exact h2.ge

end Angle

/-! ### Equality for the distance from a vertex to a point of the opposite side -/

/-- All distances from `b` to the points between `a` and `c` are those of the model triangle. -/
def CevianRigid (κ : ℝ) (a b c : X) : Prop :=
  ∀ x, dist a x + dist x c = dist a c →
    dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c)

theorem CevianRigid.symm (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) : CevianRigid κ c b a := by
  intro x hx
  have hx' := between_swap hx
  rw [h x hx', (isModelTriangle_dist_add hx' (perimeter_rotate (perimeter_swap hp))).cevianDist_swap
    dist_nonneg dist_nonneg, dist_comm a x, dist_comm x c]

/-- Equality for the points between `a` and `c` gives equality for the triangle `x`, `b`, `c`, where
`x` is between `a` and `c`. -/
theorem CevianRigid.right (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) (hx : dist a x + dist x c = dist a c) : CevianRigid κ x b c := by
  intro z hz
  have h1 : dist a x + dist x z = dist a z := by
    have := dist_triangle a z c
    have := dist_triangle a x z
    linarith
  have h2 : dist a z + dist z c = dist a c := by linarith
  have hT := isModelTriangle_dist_add hx (perimeter_rotate (perimeter_swap hp))
  rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with h0 | h0
  · have : x = z := dist_eq_zero.1 h0.symm
    subst this
    exact dist_eq_cevianDist_of_left hz (perimeter_rotate (perimeter_swap
      (perimeter_base hp (x := x) (y := c) hx (by simp)))) (dist_self _)
  rw [← hz] at hT
  rw [h z h2, h x hx, ← h1, ← hz]
  exact (hT.cevianDist_cevianDist dist_nonneg h0 dist_nonneg).symm

/-- Equality passes to the triangle `x`, `b`, `y` with `x` and `y` between `a` and `c`. -/
theorem CevianRigid.sub (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : CevianRigid κ a b c) (hx : dist a x + dist x y = dist a y)
    (hy : dist a y + dist y c = dist a c) : CevianRigid κ x b y := by
  have h1 : dist a x + dist x c = dist a c ∧ dist x y + dist y c = dist x c := between_trans hy hx
  have h2 := h.right hp h1.1
  have h3 := perimeter_base hp (x := x) (y := c) h1.1 (by simp)
  have h4 := (h2.symm h3).right (perimeter_swap (perimeter_rotate h3)) (between_swap h1.2)
  exact h4.symm (perimeter_swap (perimeter_rotate (perimeter_base hp hx hy)))

section Cevian

variable [IsCATSpace κ X]

private theorem dist_eq_cevianDist_left (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (hx₀ : dist a x₀ + dist x₀ c = dist a c) (hc : x₀ ≠ c)
    (h : dist b x₀ = cevianDist κ (dist b a) (dist b c) (dist a x₀) (dist x₀ c))
    (hx : dist a x + dist x x₀ = dist a x₀) :
    dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c) := by
  rcases eq_or_ne x x₀ with rfl | hne
  · exact h
  have hC := IsCATSpace.isCATOn (κ := κ) (univ : Set X)
  have hp' := perimeter_rotate (perimeter_swap hp)
  obtain ⟨h1, h2⟩ := between_trans hx₀ hx
  have hq : 0 < dist x x₀ := dist_pos.2 hne
  have hr : 0 < dist x₀ c := dist_pos.2 hc
  have hT := isModelTriangle_dist_add h1 hp'
  have hle := hC.dist_le (mem_univ a) (mem_univ c) (mem_univ b) h1 hp'
  have hpx : √κ * (dist x c + dist c b + dist b x) < 2 * π :=
    perimeter_rotate (perimeter_swap (perimeter_base hp (x := x) (y := c) h1 (by simp)))
  have hle' := hC.dist_le (mem_univ x) (mem_univ c) (mem_univ b) h2 hpx
  have hT' := isModelTriangle_dist_add h2 hpx
  rw [← h2] at hT hle ⊢
  have hT'' := hT.cevian_right dist_nonneg (by positivity)
  refine (hT'.eq_and_eq_of_cevianDist_le hT'' hq hr hle le_rfl ?_).1
  rw [hT.cevianDist_cevianDist dist_nonneg hq hr.le, hx, ← h]
  exact hle'

/-- **Equality for one point of a side gives equality for all points of this side.** -/
theorem IsCATSpace.cevianRigid_of_eq (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (hx₀ : dist a x₀ + dist x₀ c = dist a c) (ha : x₀ ≠ a) (hc : x₀ ≠ c)
    (h : dist b x₀ = cevianDist κ (dist b a) (dist b c) (dist a x₀) (dist x₀ c)) :
    CevianRigid κ a b c := by
  intro x hx
  have hd : √κ * dist a c < π := by
    rw [dist_comm]; exact sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_rotate hp))
  have hs := IsCATSpace.dist_eq_abs_sub hd hx hx₀
  have hp' := perimeter_rotate (perimeter_swap hp)
  rcases le_total (dist a x) (dist a x₀) with hle | hle
  · refine dist_eq_cevianDist_left hp hx₀ hc h ?_
    rw [hs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]; ring
  · have h1 : dist c x + dist x x₀ = dist c x₀ := by
      rw [hs, abs_of_nonneg (sub_nonneg.2 hle), dist_comm c x, dist_comm c x₀]; linarith
    have h2 := dist_eq_cevianDist_left (perimeter_swap (perimeter_rotate hp))
      (between_swap hx₀) ha (by
        rw [h, (isModelTriangle_dist_add hx₀ hp').cevianDist_swap dist_nonneg dist_nonneg,
          dist_comm a x₀, dist_comm x₀ c]) h1
    rw [h2, (isModelTriangle_dist_add hx hp').cevianDist_swap dist_nonneg dist_nonneg,
      dist_comm a x, dist_comm x c]

/-- **Equality for the distances from `b` to the opposite side gives equality for the angle at
`a`.** This is the first variation formula for the distance from `b`. -/
theorem IsCATSpace.vertexAngle_eq_of_cevianRigid (hab : a ≠ b) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) (h : CevianRigid κ a b c) :
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c) := by
  have hC := IsCATSpace.isCATOn (κ := κ) (univ : Set X)
  have hp' := perimeter_rotate (perimeter_swap hp)
  have h1 := sqrt_mul_dist_lt_of_perimeter hp
  have h2 : √κ * dist a c < π := sqrt_mul_dist_lt_of_perimeter hp'
  obtain ⟨γ, hγ⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ c) h2
  obtain ⟨η, hη⟩ := hC.exists_isGeodesicSegment (mem_univ a) (mem_univ b) h1
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, e1, e2, e3, -⟩ := exists_isShortestOn hη
  have hA : 0 < dist a b := dist_pos.2 hab
  have hB : 0 < dist a c := dist_pos.2 hac
  rw [vertexAngle_comm, IsCATSpace.vertexAngle_eq_upperAngle κ g1 hB h2 g2 g3 e1 hA h1 e2 e3]
  -- the derivative of `hav κ (dist (γ t) b)` at `0`
  have d1 := IsCATSpace.hasDerivWithinAt_dist (κ := κ) hB hA h1 g1 e1 (g2.trans e2.symm)
  have d2 := (hasDerivAt_hav κ (dist (γ 0) (η (dist a b)))).comp_hasDerivWithinAt (0 : ℝ) d1
  rw [g2] at d2
  have d2 : HasDerivWithinAt (fun t => hav κ (dist (γ t) (η (dist a b))))
      (curvatureSine κ (dist a b) / 2 * -cos (upperAngle γ η)) (Ici 0) 0 := by
    rw [e3] at d2 ⊢; exact d2
  -- the same derivative from the formula for the model triangle
  have hT : IsModelTriangle κ (dist a b) (dist a c) (dist b c) := by
    have := isModelTriangle_dist hp'; rwa [dist_comm b a] at this
  have key : ∀ t ∈ Icc 0 (dist a c), hav κ (dist (γ t) b) = hav κ (dist a b - t) +
      curvatureSine κ (dist a b) * curvatureSine κ t *
        compHav κ (dist a b) (dist a c) (dist b c) := by
    intro t ht
    have e4 := IsShortestOn.dist_add_dist_eq g1 g2 g3 ht
    have e5 : dist a (γ t) = t := by rw [← g2]; exact g1.dist_zero ht
    have hT' := isModelTriangle_dist_add e4 hp'
    rw [dist_comm (γ t) b, h _ e4, hT'.hav_cevianDist dist_nonneg dist_nonneg, e4, e5,
      dist_comm b a]
  have d3 : HasDerivAt (fun t => hav κ (dist a b - t) +
      curvatureSine κ (dist a b) * curvatureSine κ t *
        compHav κ (dist a b) (dist a c) (dist b c))
      (curvatureSine κ (dist a b) / 2 * (-1) + curvatureSine κ (dist a b) * 1 *
        compHav κ (dist a b) (dist a c) (dist b c)) 0 := by
    have f1 : HasDerivAt (fun t : ℝ => dist a b - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (dist a b)
    have f2 : HasDerivAt (hav κ) (curvatureSine κ (dist a b) / 2) (dist a b - 0) := by
      simpa using hasDerivAt_hav κ (dist a b)
    have f3 : HasDerivAt (curvatureSine κ) 1 0 := by
      simpa using hasDerivAt_curvatureSine κ 0
    exact (f2.comp 0 f1).add ((f3.const_mul _).mul_const _)
  have d4 := d3.hasDerivWithinAt (s := Ici (0 : ℝ))
  have hEq : (fun t => hav κ (dist (γ t) (η (dist a b)))) =ᶠ[𝓝[≥] 0] fun t =>
      hav κ (dist a b - t) + curvatureSine κ (dist a b) * curvatureSine κ t *
        compHav κ (dist a b) (dist a c) (dist b c) := by
    filter_upwards [Icc_mem_nhdsGE hB] with t ht
    rw [e3]; exact key t ht
  have d5 := (d4.congr_of_eventuallyEq hEq (by
    rw [e3]; exact key 0 (left_mem_Icc.2 hB.le)))
  have hu := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ d2 d5
  have hs : 0 < curvatureSine κ (dist a b) := hT.sn_pos₁ hA
  have hcos : cos (upperAngle γ η) = cos (compAngle κ (dist a b) (dist a c) (dist b c)) := by
    rw [hT.cos_compAngle]
    refine mul_left_cancel₀ hs.ne' ?_
    linear_combination (-2) * hu
  exact injOn_cos ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ hcos

/-- Equality for the distances from `b` to the opposite side gives equality for the angle at `b`. -/
theorem IsCATSpace.vertexAngle_eq_apex (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) (h : CevianRigid κ a b c) :
    vertexAngle b a c = compAngle κ (dist b a) (dist b c) (dist a c) := by
  have h1 := IsCATSpace.vertexAngle_eq_of_cevianRigid hab hac hp h
  -- the distances from `c` to the points between `a` and `b`
  have hp' := perimeter_rotate (perimeter_swap hp)
  have h2 : CevianRigid κ a c b := fun x hx =>
    IsCATSpace.dist_eq_cevianDist_of_vertexAngle_eq hac hp'
      (by rw [vertexAngle_comm, h1, compAngle_comm, dist_comm b c]) hx
  have h3 := IsCATSpace.vertexAngle_eq_of_cevianRigid hbc hab.symm
    (perimeter_swap (perimeter_rotate hp')) (h2.symm hp')
  rw [vertexAngle_comm, h3, compAngle_comm, dist_comm c a]

/-- **The triangle spanned by the shortest paths from `b`.** Suppose that the distances from `b` to
the points between `a` and `c` are those of the model triangle. Let `x`, `y` be between `a` and `c`,
let `u ≠ b` be between `b` and `x`, and `v ≠ b` between `b` and `y`. Then the comparison angle at
`b` of the triangle `b`, `u`, `v` is that of the triangle `b`, `x`, `y`. -/
theorem IsCATSpace.compAngle_eq_of_cevianRigid
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) (h : CevianRigid κ a b c)
    (hx : dist a x + dist x c = dist a c) (hy : dist a y + dist y c = dist a c)
    (hu : dist b u + dist u x = dist b x) (hv : dist b v + dist v y = dist b y) (hbu : b ≠ u)
    (hbv : b ≠ v) : compAngle κ (dist b u) (dist b v) (dist u v) =
      compAngle κ (dist b x) (dist b y) (dist x y) := by
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  wlog hle : dist a x ≤ dist a y generalizing x y u v
  · rw [compAngle_comm, dist_comm u v, this hy hx hv hu hbv hbu (le_of_not_ge hle),
      compAngle_comm, dist_comm y x]
  have h1 : dist a x + dist x y = dist a y := by
    rw [IsCATSpace.dist_eq_abs_sub hd hx hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]; ring
  have hp2 := perimeter_base hp h1 hy
  have hbx : b ≠ x := fun e => hbu (dist_eq_zero.1 (by
    rw [← e, dist_self] at hu
    linarith [dist_nonneg (x := b) (y := u), dist_nonneg (x := u) (y := b)]))
  have hby : b ≠ y := fun e => hbv (dist_eq_zero.1 (by
    rw [← e, dist_self] at hv
    linarith [dist_nonneg (x := b) (y := v), dist_nonneg (x := v) (y := b)]))
  rcases eq_or_ne x y with rfl | hxy
  · have hbd : √κ * dist b x < π := by
      rw [dist_comm]; exact sqrt_mul_dist_lt_of_perimeter hp2
    rw [IsCATSpace.dist_eq_abs_sub hbd hu hv, compAngle_abs_sub, dist_self]
    have := compAngle_abs_sub (κ := κ) (s := dist b x) (t := dist b x)
    rw [sub_self, abs_zero] at this
    exact this.symm
  · exact IsCATSpace.compAngle_eq_of_vertexAngle_eq (perimeter_swap hp2)
      (IsCATSpace.vertexAngle_eq_apex hbx.symm hby hxy hp2 (h.sub hp h1 hy)) hu hv hbu hbv

/-- **Rigidity in the triangle comparison** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 9.1.19), for a triangle of perimeter less than `2π / √κ` in a CAT(κ)
space. The model triangle is described by comparison angles and distances. -/
theorem IsCATSpace.rigidity_tfae (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) : List.TFAE [
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c),
    ∃ x, x ≠ a ∧ x ≠ c ∧ dist a x + dist x c = dist a c ∧
      dist b x = cevianDist κ (dist b a) (dist b c) (dist a x) (dist x c),
    vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c) ∧
      vertexAngle b a c = compAngle κ (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle κ (dist c a) (dist c b) (dist a b),
    CevianRigid κ a b c] := by
  have hd : √κ * dist a c < π :=
    sqrt_mul_dist_lt_of_perimeter (perimeter_rotate (perimeter_swap hp))
  tfae_have 3 → 1 := fun h => h.1
  tfae_have 1 → 4 := fun h x hx =>
    IsCATSpace.dist_eq_cevianDist_of_vertexAngle_eq hab hp h hx
  tfae_have 4 → 3 := fun h =>
    ⟨IsCATSpace.vertexAngle_eq_of_cevianRigid hab hac hp h,
      IsCATSpace.vertexAngle_eq_apex hab hbc hac hp h, by
      rw [vertexAngle_comm, IsCATSpace.vertexAngle_eq_of_cevianRigid hbc.symm hac.symm
        (perimeter_swap (perimeter_rotate hp)) (h.symm hp), compAngle_comm, dist_comm b a]⟩
  tfae_have 2 → 4 := fun ⟨x, h1, h2, h3, h4⟩ => IsCATSpace.cevianRigid_of_eq hp h3 h1 h2 h4
  tfae_have 4 → 2 := fun h => by
    obtain ⟨γ, hγ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ a)
      (mem_univ c) hd
    have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h0 := dist_pos.2 hac
    have h1 := hγ.dist_add_dist ht
    refine ⟨γ (1 / 2), fun e => ?_, fun e => ?_, h1, h _ h1⟩
    · have := hγ.dist_source_apply ht
      rw [e, dist_self] at this
      linarith
    · have := hγ.dist_apply_target ht
      rw [e, dist_self] at this
      linarith
  tfae_finish

end Cevian

end TopComb.NormalBalls
