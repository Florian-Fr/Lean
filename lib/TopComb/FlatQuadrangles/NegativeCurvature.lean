module

public import TopComb.FlatQuadrangles.FlatQuadrangle
public import TopComb.FlatStrips.NegativeCurvature
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Quadrangles in spaces of negative curvature

In a space of curvature at most `κ < 0` there are no flat surfaces: a convex set of the Euclidean
plane that has a distance-preserving map to such a space is contained in a line
(`collinear_of_dist_eq`). With `exists_flatQuadrangle` it follows that the sum of the angles of a
quadrangle in a CAT(0) space of curvature at most `κ < 0` is less than `2π`, unless every angle is
`0` or `π` (`angle_sum_quadrangle_lt`).
-/

@[expose] public section

open Set TauCeti Metric Module TopComb.LengthSpaces TopComb.NormalBalls TopComb.FlatStrips

namespace TopComb.FlatQuadrangles

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- In negative curvature the height of a triangle with the sides `5 r`, `5 r`, `6 r` is smaller
than the height `4 r` of the Euclidean triangle. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.dist_apex_lt {U : Set X} (hU : IsCATOn κ U) (hκ : κ < 0)
    {r : ℝ} (hr : 0 < r) {x y z m : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxm : dist x m = 3 * r) (hmy : dist m y = 3 * r) (hxy : dist x y = 6 * r)
    (hzx : dist z x = 5 * r) (hzy : dist z y = 5 * r) : dist z m < 4 * r := by
  by_contra! hzm
  have hp : √κ * (dist x y + dist y z + dist z x) < 2 * Real.pi := by
    rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    positivity
  have key := hU.dist_le hx hy hz (by rw [hxm, hmy, hxy]; ring) hp
  rw [hzx, hzy, hxm, hmy] at key
  replace key := hzm.trans key
  have ht : IsModelTriangle κ (5 * r) (3 * r + 3 * r) (5 * r) :=
    .of_nonpos hκ.le (by linarith) (by linarith) (by linarith)
  have h2 := ht.stewart_cs (by positivity) (by positivity)
  set d := cevianDist κ (5 * r) (5 * r) (3 * r) (3 * r)
  have h3 := hav_le_hav (κ := κ) (by positivity) key (by
    rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    exact Real.pi_pos.le)
  have h4 : curvatureCosine κ (4 * r) ≤ curvatureCosine κ d := by
    linarith [mul_le_mul_of_nonpos_left h3 hκ.le, mul_hav κ (4 * r), mul_hav κ d]
  have h5 : 0 < curvatureSine κ (3 * r) := sn_pos (by positivity) (by
    rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    exact Real.pi_pos)
  rw [sn_add] at h2
  have h6 : curvatureCosine κ (3 * r) * curvatureCosine κ d = curvatureCosine κ (5 * r) :=
    mul_left_cancel₀ (mul_pos two_pos h5).ne' (by linear_combination h2)
  have h7 := cosh_five_mul_lt (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hκ)) hr)
  have e (s : ℝ) : Real.cosh (s * (√(-κ) * r)) = curvatureCosine κ (s * r) := by
    rw [curvatureCosine_of_neg hκ, mul_left_comm]
  rw [e, e, e, ← h6] at h7
  have h8 : 0 < curvatureCosine κ (3 * r) := by
    rw [← e]
    exact Real.cosh_pos _
  exact absurd (lt_of_mul_lt_mul_left h7 h8.le) h4.not_gt

/-- **No flat surfaces in negative curvature.** Let `C` be a convex set in the Euclidean plane that
has a distance-preserving map to a space of curvature at most `κ < 0`. Then `C` is contained in a
line. -/
theorem collinear_of_dist_eq (hκ : κ < 0) [CurvatureLE κ X] {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) {f : EuclideanSpace ℝ (Fin 2) → X}
    (hf : ∀ p ∈ C, ∀ q ∈ C, dist (f p) (f q) = dist p q) : Collinear ℝ C := by
  -- the interior of `C` is empty
  have hint : ¬ (interior C).Nonempty := by
    rintro ⟨o, ho⟩
    obtain ⟨δ, hδ, hoC⟩ := Metric.isOpen_iff.1 isOpen_interior o ho
    replace hoC := hoC.trans interior_subset
    obtain ⟨ε, hε, hU⟩ := CurvatureLE.exists_ball (κ := κ) (f o)
    set r := min (δ / 5) (ε / 5)
    have hr : 0 < r := by positivity
    have hrδ : 5 * r ≤ δ := by linarith [min_le_left (δ / 5) (ε / 5)]
    have hrε : 5 * r ≤ ε := by linarith [min_le_right (δ / 5) (ε / 5)]
    let P (s t : ℝ) : EuclideanSpace ℝ (Fin 2) := o + !₂[s, t]
    have hP (s t s' t' : ℝ) : dist (P s t) (P s' t') ^ 2 = (s - s') ^ 2 + (t - t') ^ 2 := by
      rw [dist_add_left, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
        sq_abs, sq_abs]
      rfl
    have hd {s t s' t' l : ℝ} (hl : 0 ≤ l) (h : (s - s') ^ 2 + (t - t') ^ 2 = l ^ 2) :
        dist (P s t) (P s' t') = l :=
      (pow_left_inj₀ dist_nonneg hl two_ne_zero).1 (by rw [hP, h])
    have h0 : P 0 0 = o := by
      ext i
      fin_cases i <;> simp [P]
    have hball {s t l : ℝ} (hl : 0 ≤ l) (hl' : l < 5 * r) (h : s ^ 2 + t ^ 2 = l ^ 2) :
        P s t ∈ C ∧ f (P s t) ∈ ball (f o) ε := by
      have h1 : dist (P s t) o = l := by
        rw [← h0]
        exact hd hl (by rw [sub_zero, sub_zero, h])
      have h2 : P s t ∈ C := hoC (by rw [mem_ball, h1]; linarith)
      exact ⟨h2, by rw [mem_ball, hf _ h2 o (hoC (mem_ball_self hδ)), h1]; linarith⟩
    have hx := hball (s := -(3 * r)) (t := 0) (l := 3 * r) (by positivity) (by linarith) (by ring)
    have hy := hball (s := 3 * r) (t := 0) (l := 3 * r) (by positivity) (by linarith) (by ring)
    have hz := hball (s := 0) (t := 4 * r) (l := 4 * r) (by positivity) (by linarith) (by ring)
    have hm := hball (s := 0) (t := 0) (l := 0) le_rfl (by linarith) (by ring)
    refine (hU.dist_apex_lt hκ hr hx.2 hy.2 hz.2 (m := f (P 0 0)) ?_ ?_ ?_ ?_ ?_).ne ?_
    · rw [hf _ hx.1 _ hm.1]
      exact hd (by positivity) (by ring)
    · rw [hf _ hm.1 _ hy.1]
      exact hd (by positivity) (by ring)
    · rw [hf _ hx.1 _ hy.1]
      exact hd (by positivity) (by ring)
    · rw [hf _ hz.1 _ hx.1]
      exact hd (by positivity) (by ring)
    · rw [hf _ hz.1 _ hy.1]
      exact hd (by positivity) (by ring)
    · rw [hf _ hz.1 _ hm.1]
      exact hd (by positivity) (by ring)
  rw [hC.interior_nonempty_iff_affineSpan_eq_top] at hint
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact collinear_empty _ _
  rw [collinear_iff_finrank_le_one]
  have h1 : vectorSpan ℝ C < ⊤ := lt_top_iff_ne_top.2 fun h =>
    hint ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne).2 h)
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  rw [finrank_top, finrank_euclideanSpace_fin] at h2
  omega

/-- **Quadrangles in negative curvature.** In a CAT(0) space of curvature at most `κ < 0` the sum of
the angles of a quadrangle is less than `2π`, if the angle at `a` is different from `0` and `π`. -/
theorem angle_sum_quadrangle_lt [IsCATZeroSpace X] (hκ : κ < 0) [CurvatureLE κ X] {a b c d : X}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (h0 : vertexAngle a b d ≠ 0)
    (hπ : vertexAngle a b d ≠ Real.pi) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c <
      2 * Real.pi := by
  by_contra! h
  obtain ⟨-, a', b', c', d', f, -, hf, -, ⟨fa, fb, -, fd⟩, h1, -⟩ :=
    exists_flatQuadrangle hab hbc hcd hda h
  have h2 := collinear_of_dist_eq hκ (convex_convexHull ℝ _) hf
  have h3 : Collinear ℝ {b', a', d'} := h2.subset (by
    rintro y (rfl | rfl | rfl) <;> exact subset_convexHull ℝ _ (by simp))
  rw [h1] at h0 hπ
  rcases EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 h3 with
    h | h | h | h
  · exact hab (by rw [← fa, ← h, fb])
  · exact hda (by rw [← fa, ← h, fd])
  · exact h0 h
  · exact hπ h

end TopComb.FlatQuadrangles
