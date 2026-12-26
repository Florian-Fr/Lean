module

public import TopComb.PlanarColoredTverberg.Contact

@[expose] public section

/-!
# The exchange of points between three rainbow triangles around a disk

Three rainbow triples touch the unit disk in points `u₀`, `u₁`, `u₂` that have the origin in the
interior of their convex hull. In the coordinates `x = ⟪·, l₀ u₀⟫`, `y = ⟪·, l₁ u₁⟫`, where
`l₀ u₀ + l₁ u₁ + l₂ u₂ = 0`, the tangent directions are `(0, 1)`, `(-1, 0)`, `(1, -1)`. For each
type of the three triples, up to permutations of the colors and of the triples, the points are
redistributed (`Improves`). Determinants of the coordinates decide which triples are taken.

A point is named by its color `a`, `b`, `c` and the number of its triple, so `b2` is the point
`p 1 1`.
-/

namespace TopComb.PlanarColoredTverberg

/-- Coordinates of the inner products with three points of contact. -/
def g3 : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, -1)]

/-- Coordinates of the tangent directions at three points of contact. -/
def e3 : Fin 3 → ℝ × ℝ := ![(0, 1), (-1, 0), (1, -1)]

theorem Improves.mk3 {p : Fin 3 → Fin 3 → Plane} (s t : Fin 3 → Fin 3)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (h₀ : Meets (tri p 0 (s 0) (t 0))) (h₁ : Meets (tri p 1 (s 1) (t 1)))
    (h₂ : Meets (tri p 2 (s 2) (t 2))) (r : Fin 3) (h : Strict (tri p r (s r) (t r))) :
    Improves p :=
  .mk s t hs ht (by intro r; fin_cases r <;> assumption) ⟨r, h⟩

namespace Setup

variable {F : Frame 3 g3 e3} {p : Fin 3 → Fin 3 → Plane} {k : Fin 3 → Fin 3 × Fin 3}

theorem plus0 (H : Setup F p k) : F.Dir (p (k 0).1 0) 0 1 := by
  simpa [e3] using (H.type 0).plus

theorem minus0 (H : Setup F p k) : F.Dir (p (k 0).2 0) 0 (-1) := by
  simpa [e3] using (H.type 0).minus

theorem plus1 (H : Setup F p k) : F.Dir (p (k 1).1 1) (-1) 0 := by
  simpa [e3] using (H.type 1).plus

theorem minus1 (H : Setup F p k) : F.Dir (p (k 1).2 1) 1 0 := by
  simpa [e3] using (H.type 1).minus

theorem plus2 (H : Setup F p k) : F.Dir (p (k 2).1 2) 1 (-1) := by
  simpa [e3] using (H.type 2).plus

theorem minus2 (H : Setup F p k) : F.Dir (p (k 2).2 2) (-1) 1 := by
  simpa [e3] using (H.type 2).minus

end Setup

theorem pos0 {a b : ℝ} (h : 0 < (g3 0).1 * a + (g3 0).2 * b) : 0 < a := by simpa [g3] using h

theorem pos1 {a b : ℝ} (h : 0 < (g3 1).1 * a + (g3 1).2 * b) : 0 < b := by simpa [g3] using h

theorem pos2 {a b : ℝ} (h : 0 < (g3 2).1 * a + (g3 2).2 * b) : a + b < 0 := by
  simp only [g3, Matrix.cons_val] at h; linarith

/-- The side of a tangent on which a direction lies. -/
local macro "side" : tactic => `(tactic| (simp only [g3, Matrix.cons_val]; norm_num))

/-- Signs of determinants. -/
local macro "det" : tactic => `(tactic| first | linarith | nlinarith)

variable {F : Frame 3 g3 e3} {p : Fin 3 → Fin 3 → Plane}

/-- Three points of contact are points of the three colors. -/
theorem case_ppp (H : Setup F p ![(0, 0), (1, 1), (2, 2)]) : Improves p := by
  obtain ⟨a3x, a3y, a3, ha3⟩ := H.free 0 2 (by decide) (by decide)
  have a31 := pos1 (ha3 1 (by decide) (by decide))
  have a32 := pos2 (ha3 2 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b30 := pos0 (hb3 0 (by decide) (by decide))
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  obtain ⟨c2x, c2y, c2, hc2⟩ := H.free 2 1 (by decide) (by decide)
  have c20 := pos0 (hc2 0 (by decide) (by decide))
  have c21 := pos1 (hc2 1 (by decide) (by decide))
  have b2 := H.plus1
  refine .mk3 ![1, 0, 2] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 2).meets rfl rfl)
    (F.meets_pos a3.dir b3.dir c2.dir ?_ ?_ ?_ ?_)
    0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
  all_goals det

/-- Two points of contact are points of different colors. -/
theorem case_pp_plus (H : Setup F p ![(0, 0), (1, 1), (1, 2)]) : Improves p := by
  obtain ⟨a3x, a3y, a3, ha3⟩ := H.free 0 2 (by decide) (by decide)
  have a31 := pos1 (ha3 1 (by decide) (by decide))
  have a32 := pos2 (ha3 2 (by decide) (by decide))
  obtain ⟨c2x, c2y, c2, hc2⟩ := H.free 2 1 (by decide) (by decide)
  have c20 := pos0 (hc2 0 (by decide) (by decide))
  have c21 := pos1 (hc2 1 (by decide) (by decide))
  have b3 := H.plus2
  have c3 := H.minus2
  refine .mk3 ![0, 1, 2] ![2, 0, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 1).meets rfl rfl)
    (F.meets_pos a3.dir b3 c2.dir ?_ ?_ ?_ ?_)
    0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
  all_goals det

/-- Two points of contact are points of different colors. -/
theorem case_pp_minus (H : Setup F p ![(0, 0), (1, 1), (2, 1)]) : Improves p := by
  obtain ⟨a3x, a3y, a3, ha3⟩ := H.free 0 2 (by decide) (by decide)
  have a31 := pos1 (ha3 1 (by decide) (by decide))
  have a32 := pos2 (ha3 2 (by decide) (by decide))
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  have b10 := pos0 (hb1 0 (by decide) (by decide))
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  have c10 := pos0 (hc1 0 (by decide) (by decide))
  have c11 := pos1 (hc1 1 (by decide) (by decide))
  have b3 := H.minus2
  have c3 := H.plus2
  rcases le_or_gt 0 (b1x * a3y - b1y * a3x) with d0 | d0
  · refine .mk3 ![2, 1, 0] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_neg a3.dir b1.dir c3 ?_ ?_ ?_ ?_)
      0 ((H.type 0).strict rfl rfl 1 (b3.lt 0 (by side)))
    all_goals det
  have e : b1y < 0 := by
    by_contra! e
    nlinarith [mul_nonneg e (show 0 ≤ -a3x by linarith), mul_pos b10 a31]
  refine .mk3 ![2, 1, 0] ![1, 2, 0] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 1).meets rfl rfl)
    (F.meets_pos a3.dir b1.dir c1.dir ?_ ?_ ?_ ?_)
    0 ((H.type 0).strict rfl rfl 1 (b3.lt 0 (by side)))
  all_goals det

/-- Two points of contact are points of the same color. -/
theorem case_pp_same (H : Setup F p ![(0, 0), (0, 0), (1, 2)]) : Improves p := by
  obtain ⟨a3x, a3y, a3, ha3⟩ := H.free 0 2 (by decide) (by decide)
  have a32 := pos2 (ha3 2 (by decide) (by decide))
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b20 := pos0 (hb2 0 (by decide) (by decide))
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  have c10 := pos0 (hc1 0 (by decide) (by decide))
  have c11 := pos1 (hc1 1 (by decide) (by decide))
  have b3 := H.plus2
  have c3 := H.minus2
  rcases le_or_gt 0 (c1x * a3y - c1y * a3x) with d0 | d0
  · refine .mk3 ![0, 1, 2] ![2, 1, 0] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_pos a3.dir b3 c1.dir ?_ ?_ ?_ ?_)
      0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
    all_goals det
  rcases le_or_gt 0 (a3x * b2y - a3y * b2x) with d1 | d1
  · refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_pos a3.dir b2.dir c3 ?_ ?_ ?_ ?_)
      1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
    all_goals det
  refine .mk3 ![0, 2, 1] ![2, 1, 0] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 1).meets rfl rfl)
    (F.meets_neg a3.dir b2.dir c1.dir ?_ ?_ ?_ ?_)
    0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is free in the other triples. -/
theorem case_p_same_plus (H : Setup F p ![(0, 0), (1, 2), (1, 2)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  have a22 := pos2 (ha2 2 (by decide) (by decide))
  obtain ⟨a3x, a3y, a3, ha3⟩ := H.free 0 2 (by decide) (by decide)
  have a31 := pos1 (ha3 1 (by decide) (by decide))
  have a32 := pos2 (ha3 2 (by decide) (by decide))
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  have b10 := pos0 (hb1 0 (by decide) (by decide))
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  have c10 := pos0 (hc1 0 (by decide) (by decide))
  have b2 := H.plus1
  have b3 := H.plus2
  have c2 := H.minus1
  have c3 := H.minus2
  rcases le_or_gt c1y 0 with d0 | d0
  · rcases le_or_gt 0 (b1x + b1y) with d1 | d1
    · rcases le_or_gt 0 (c1x * a3y - c1y * a3x) with d2 | d2
      · refine .mk3 ![0, 2, 1] ![2, 1, 0] (by decide) (by decide)
          ((H.type 0).meets rfl rfl)
          (F.meets_pos a2.dir b3 c2 ?_ ?_ ?_ ?_)
          (F.meets_pos a3.dir b2 c1.dir ?_ ?_ ?_ ?_)
          0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
        all_goals det
      rcases le_or_gt 0 (a3x * b1y - a3y * b1x) with d3 | d3
      · refine .mk3 ![1, 2, 0] ![0, 1, 2] (by decide) (by decide)
          ((H.type 0).meets rfl rfl)
          (F.meets_pos a2.dir b3 c2 ?_ ?_ ?_ ?_)
          (F.meets_pos a3.dir b1.dir c3 ?_ ?_ ?_ ?_)
          0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
        all_goals det
      refine .mk3 ![1, 2, 0] ![2, 1, 0] (by decide) (by decide)
        ((H.type 0).meets rfl rfl)
        (F.meets_pos a2.dir b3 c2 ?_ ?_ ?_ ?_)
        (F.meets_neg a3.dir b1.dir c1.dir ?_ ?_ ?_ ?_)
        0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
      all_goals det
    refine .mk3 ![1, 0, 2] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2.dir b1.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
    all_goals det
  refine .mk3 ![0, 2, 1] ![2, 0, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_pos a2.dir b3 c1.dir ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is free in the other triples. -/
theorem case_p_same_minus (H : Setup F p ![(0, 0), (1, 2), (2, 1)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  have a22 := pos2 (ha2 2 (by decide) (by decide))
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  have b10 := pos0 (hb1 0 (by decide) (by decide))
  have b2 := H.plus1
  have b3 := H.minus2
  have c2 := H.minus1
  have c3 := H.plus2
  rcases le_or_gt 0 (a2x * b1y - a2y * b1x) with d0 | d0
  · refine .mk3 ![1, 0, 2] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2.dir b1.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
    all_goals det
  refine .mk3 ![2, 0, 1] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_neg a2.dir b1.dir c3 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    0 ((H.type 0).strict rfl rfl 1 (b3.lt 0 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is free in one other triple. -/
theorem case_p_diff_one (H : Setup F p ![(0, 0), (1, 2), (0, 2)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  have b10 := pos0 (hb1 0 (by decide) (by decide))
  have b12 := pos2 (hb1 2 (by decide) (by decide))
  have a3 := H.plus2
  have b2 := H.plus1
  have c2 := H.minus1
  have c3 := H.minus2
  rcases le_or_gt 0 (a2x * b1y - a2y * b1x) with d0 | d0
  · refine .mk3 ![1, 0, 2] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2.dir b1.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
    all_goals det
  refine .mk3 ![2, 0, 1] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_neg a2.dir b1.dir c3 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is free in one other triple. -/
theorem case_p_diff_two (H : Setup F p ![(0, 0), (1, 2), (2, 0)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b30 := pos0 (hb3 0 (by decide) (by decide))
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  have a3 := H.minus2
  have b2 := H.plus1
  have c2 := H.minus1
  have c3 := H.plus2
  rcases le_or_gt 0 (a2x * b3y - a2y * b3x) with d0 | d0
  · refine .mk3 ![1, 2, 0] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2.dir b3.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 1 (b2.lt 0 (by side)))
    all_goals det
  refine .mk3 ![0, 1, 2] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_pos a2.dir b2 c3 ?_ ?_ ?_ ?_)
    (F.meets_pos a3 b3.dir c2 ?_ ?_ ?_ ?_)
    2 (F.strict_pos a3 b3.dir c2 ?_ ?_ ?_ (.inr (.inl ⟨?_, b3⟩)))
  all_goals det

/-- One point of contact is a point, and its color is free in one other triple. -/
theorem case_p_diff_three (H : Setup F p ![(0, 0), (2, 1), (0, 2)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b30 := pos0 (hb3 0 (by decide) (by decide))
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  have c10 := pos0 (hc1 0 (by decide) (by decide))
  have a3 := H.plus2
  have b2 := H.minus1
  have c2 := H.plus1
  have c3 := H.minus2
  rcases le_or_gt 0 (b3x * a2y - b3y * a2x) with d0 | d0
  · refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  rcases le_or_gt 0 (c1x * a2y - c1y * a2x) with d1 | d1
  · have e : a2x < 0 := by
      by_contra! e
      nlinarith [mul_nonneg e (show 0 ≤ -b3y by linarith), mul_pos b30 a21]
    have e' : 0 < b3x * c1y - b3y * c1x := by
      by_contra! e'
      nlinarith [mul_nonneg_of_nonpos_of_nonpos e.le e', mul_nonneg b30.le d1,
        mul_pos c10 (neg_pos.2 d0)]
    refine .mk3 ![0, 2, 1] ![2, 0, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2.dir b3.dir c1.dir ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 2 (c3.lt 0 (by side)))
    all_goals det
  have e : a2x < 0 := by
    by_contra! e
    nlinarith [mul_nonneg e (show 0 ≤ -b3y by linarith), mul_pos b30 a21]
  have e' : c1y < 0 := by
    by_contra! e'
    nlinarith [mul_nonneg e' (show 0 ≤ -a2x by linarith), mul_pos c10 a21]
  refine .mk3 ![0, 1, 2] ![1, 0, 2] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_neg a2.dir b2 c1.dir ?_ ?_ ?_ ?_)
    ((H.type 2).meets rfl rfl)
    0 ((H.type 0).strict rfl rfl 2 (c2.lt 0 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is free in one other triple. -/
theorem case_p_diff_four (H : Setup F p ![(0, 0), (2, 1), (2, 0)]) : Improves p := by
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b1x, b1y, b1, hb1⟩ := H.free 1 0 (by decide) (by decide)
  have b10 := pos0 (hb1 0 (by decide) (by decide))
  have b12 := pos2 (hb1 2 (by decide) (by decide))
  obtain ⟨c1x, c1y, c1, hc1⟩ := H.free 2 0 (by decide) (by decide)
  have c10 := pos0 (hc1 0 (by decide) (by decide))
  have b2 := H.minus1
  have c2 := H.plus1
  rcases le_or_gt 0 (b1x * a2y - b1y * a2x) with d0 | d0
  · refine .mk3 ![2, 0, 1] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b1.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      2 ((H.type 2).strict rfl rfl 1 (b2.lt 2 (by side)))
    all_goals det
  rcases le_or_gt 0 (a2x * c1y - a2y * c1x) with d1 | d1
  · have e : a2x < 0 := by
      by_contra! e
      nlinarith [mul_nonneg e (show 0 ≤ -b1y by linarith), mul_pos b10 a21]
    have e' : c1y < 0 := by
      by_contra! e'
      nlinarith [mul_nonneg e' (show 0 ≤ -a2x by linarith), mul_pos c10 a21]
    refine .mk3 ![0, 1, 2] ![1, 0, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b2 c1.dir ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 ((H.type 0).strict rfl rfl 2 (c2.lt 0 (by side)))
    all_goals det
  have e : a2x < 0 := by
    by_contra! e
    nlinarith [mul_nonneg e (show 0 ≤ -b1y by linarith), mul_pos b10 a21]
  have e' : 0 < b1x * c1y - b1y * c1x := by
    by_contra! e'
    nlinarith [mul_nonneg_of_nonpos_of_nonpos e.le e', mul_nonneg b10.le (neg_nonneg.2 d1.le),
      mul_pos c10 (neg_pos.2 d0)]
  refine .mk3 ![2, 0, 1] ![1, 0, 2] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_pos a2.dir b1.dir c1.dir ?_ ?_ ?_ ?_)
    ((H.type 2).meets rfl rfl)
    0 ((H.type 0).strict rfl rfl 2 (c2.lt 0 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is not free in the other triples. -/
theorem case_p_none_one (H : Setup F p ![(0, 0), (0, 2), (0, 1)]) : Improves p := by
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b20 := pos0 (hb2 0 (by decide) (by decide))
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c30 := pos0 (hc3 0 (by decide) (by decide))
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have a2 := H.plus1
  have c2 := H.minus1
  refine .mk3 ![0, 1, 2] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_neg a2 b2.dir c3.dir ?_ ?_ ?_ ?_)
    ((H.type 2).meets rfl rfl)
    2 ((H.type 2).strict rfl rfl 2 (c2.lt 2 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is not free in the other triples. -/
theorem case_p_none_two (H : Setup F p ![(0, 0), (0, 2), (1, 0)]) : Improves p := by
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b20 := pos0 (hb2 0 (by decide) (by decide))
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c30 := pos0 (hc3 0 (by decide) (by decide))
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have a3 := H.minus2
  have b3 := H.plus2
  refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 1).meets rfl rfl)
    (F.meets_neg a3 b2.dir c3.dir ?_ ?_ ?_ ?_)
    1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
  all_goals det

/-- One point of contact is a point, and its color is not free in the other triples. -/
theorem case_p_none_three (H : Setup F p ![(0, 0), (2, 0), (0, 1)]) : Improves p := by
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b20 := pos0 (hb2 0 (by decide) (by decide))
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c30 := pos0 (hc3 0 (by decide) (by decide))
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have a2 := H.minus1
  have a3 := H.plus2
  have b3 := H.minus2
  have c2 := H.plus1
  refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    (F.meets_pos a2 b3 c3.dir ?_ ?_ ?_ ?_)
    (F.meets_pos a3 b2.dir c2 ?_ ?_ ?_ ?_)
    1 (F.strict_pos a2 b3 c3.dir ?_ ?_ ?_ (.inr (.inr ⟨?_, c3⟩)))
  all_goals det

/-- One point of contact is a point, and its color is not free in the other triples. -/
theorem case_p_none_four (H : Setup F p ![(0, 0), (2, 0), (1, 0)]) : Improves p := by
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b20 := pos0 (hb2 0 (by decide) (by decide))
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c30 := pos0 (hc3 0 (by decide) (by decide))
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have a3 := H.minus2
  have b3 := H.plus2
  refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
    ((H.type 0).meets rfl rfl)
    ((H.type 1).meets rfl rfl)
    (F.meets_neg a3 b2.dir c3.dir ?_ ?_ ?_ ?_)
    1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
  all_goals det

/-- No point of contact is a point, and one color is free in two triples. -/
theorem case_two_plus_plus (H : Setup F p ![(1, 2), (1, 2), (0, 2)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  have a11 := pos1 (ha1 1 (by decide) (by decide))
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a20 := pos0 (ha2 0 (by decide) (by decide))
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  have a3 := H.plus2
  have c1 := H.minus0
  have c3 := H.minus2
  rcases le_or_gt 0 (b3x * a2y - b3y * a2x) with d0 | d0
  · refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  rcases le_or_gt 0 (b3x * a1y - b3y * a1x) with d1 | d1
  · refine .mk3 ![2, 0, 1] ![2, 0, 1] (by decide) (by decide)
      (F.meets_neg a1.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  refine .mk3 ![2, 1, 0] ![0, 1, 2] (by decide) (by decide)
    (F.meets_pos a1.dir b3.dir c1 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    ((H.type 2).meets rfl rfl)
    0 (F.strict_pos a1.dir b3.dir c1 ?_ ?_ ?_ (.inr (.inl ⟨?_, b3⟩)))
  all_goals det

/-- No point of contact is a point, and one color is free in two triples. -/
theorem case_two_plus_minus (H : Setup F p ![(1, 2), (2, 1), (0, 2)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  have a11 := pos1 (ha1 1 (by decide) (by decide))
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a20 := pos0 (ha2 0 (by decide) (by decide))
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  have a3 := H.plus2
  have c1 := H.minus0
  have c3 := H.minus2
  rcases le_or_gt 0 (b3x * a2y - b3y * a2x) with d0 | d0
  · refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  rcases le_or_gt 0 (b3x * a1y - b3y * a1x) with d1 | d1
  · refine .mk3 ![2, 0, 1] ![2, 0, 1] (by decide) (by decide)
      (F.meets_neg a1.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  refine .mk3 ![2, 1, 0] ![0, 1, 2] (by decide) (by decide)
    (F.meets_pos a1.dir b3.dir c1 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    ((H.type 2).meets rfl rfl)
    0 (F.strict_pos a1.dir b3.dir c1 ?_ ?_ ?_ (.inr (.inl ⟨?_, b3⟩)))
  all_goals det

/-- No point of contact is a point, and one color is free in two triples. -/
theorem case_two_minus_plus (H : Setup F p ![(2, 1), (1, 2), (0, 2)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  have a11 := pos1 (ha1 1 (by decide) (by decide))
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a20 := pos0 (ha2 0 (by decide) (by decide))
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  have a3 := H.plus2
  have b1 := H.minus0
  have c1 := H.plus0
  have c3 := H.minus2
  rcases le_or_gt 0 (b3x * a2y - b3y * a2x) with d0 | d0
  · refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  rcases le_or_gt 0 (b3x * a1y - b3y * a1x) with d1 | d1
  · refine .mk3 ![2, 0, 1] ![2, 0, 1] (by decide) (by decide)
      (F.meets_neg a1.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  refine .mk3 ![0, 1, 2] ![2, 1, 0] (by decide) (by decide)
    (F.meets_neg a1.dir b1 c3 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    (F.meets_neg a3 b3.dir c1 ?_ ?_ ?_ ?_)
    0 (F.strict_neg a1.dir b1 c3 ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
  all_goals det

/-- No point of contact is a point, and one color is free in two triples. -/
theorem case_two_minus_minus (H : Setup F p ![(2, 1), (2, 1), (0, 2)]) : Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  have a11 := pos1 (ha1 1 (by decide) (by decide))
  obtain ⟨a2x, a2y, a2, ha2⟩ := H.free 0 1 (by decide) (by decide)
  have a20 := pos0 (ha2 0 (by decide) (by decide))
  have a21 := pos1 (ha2 1 (by decide) (by decide))
  obtain ⟨b3x, b3y, b3, hb3⟩ := H.free 1 2 (by decide) (by decide)
  have b32 := pos2 (hb3 2 (by decide) (by decide))
  have a3 := H.plus2
  have b1 := H.minus0
  have c1 := H.plus0
  have c3 := H.minus2
  rcases le_or_gt 0 (b3x * a2y - b3y * a2x) with d0 | d0
  · refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_neg a2.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  rcases le_or_gt 0 (b3x * a1y - b3y * a1x) with d1 | d1
  · refine .mk3 ![2, 0, 1] ![2, 0, 1] (by decide) (by decide)
      (F.meets_neg a1.dir b3.dir c3 ?_ ?_ ?_ ?_)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      2 ((H.type 1).strict rfl rfl 0 (a3.lt 1 (by side)))
    all_goals det
  refine .mk3 ![0, 1, 2] ![2, 1, 0] (by decide) (by decide)
    (F.meets_neg a1.dir b1 c3 ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    (F.meets_neg a3 b3.dir c1 ?_ ?_ ?_ ?_)
    0 (F.strict_neg a1.dir b1 c3 ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
  all_goals det

/-- If no two of three directions are separated by more than a half turn, then they are in cyclic
order. -/
theorem det_pos_of_cyclic {ax ay bx b_y cx cy : ℝ} (ha : 0 < ax) (hb : 0 < b_y)
    (hc : cx + cy < 0) (hab : ay ≤ 0 → 0 < ax * b_y - ay * bx)
    (hbc : 0 ≤ bx + b_y → 0 < bx * cy - b_y * cx) (hca : cx ≤ 0 → 0 < cx * ay - cy * ax) :
    0 < ax * b_y - ay * bx := by
  by_contra! h
  have h1 : 0 < ay := by
    by_contra! h1
    exact (hab h1).not_ge h
  have h2 : 0 < bx := by
    by_contra! h2
    nlinarith [mul_pos ha hb, mul_nonneg h1.le (neg_nonneg.2 h2)]
  have h3 := hbc (by linarith)
  have h4 : 0 < cx * ay - cy * ax := by
    by_contra! h4
    have h5 : 0 < cx := by
      by_contra! h5
      exact (hca h5).not_ge h4
    nlinarith [mul_pos h5 h1, mul_pos ha (show 0 < -cy by linarith)]
  nlinarith [mul_pos (add_pos h2 hb) h4, mul_pos (add_pos ha h1) h3,
    mul_nonneg (neg_nonneg.2 h) (show 0 ≤ -(cx + cy) by linarith)]

/-- The three determinants under the hypotheses of `det_pos_of_cyclic`. -/
theorem dets_pos_of_cyclic {ax ay bx b_y cx cy : ℝ} (ha : 0 < ax) (hb : 0 < b_y)
    (hc : cx + cy < 0) (hab : ay ≤ 0 → 0 < ax * b_y - ay * bx)
    (hbc : 0 ≤ bx + b_y → 0 < bx * cy - b_y * cx) (hca : cx ≤ 0 → 0 < cx * ay - cy * ax) :
    0 < ax * b_y - ay * bx ∧ 0 < bx * cy - b_y * cx ∧ 0 < cx * ay - cy * ax := by
  refine ⟨det_pos_of_cyclic ha hb hc hab hbc hca, ?_, ?_⟩
  · have := @det_pos_of_cyclic b_y (-bx - b_y) cy (-cx - cy) ay (-ax - ay) hb (by linarith)
      (by linarith) (fun h => by linarith [hbc (by linarith)])
      (fun h => by linarith [hca (by linarith)]) (fun h => by linarith [hab h])
    linarith
  · have := @det_pos_of_cyclic (-cx - cy) cx (-ax - ay) ax (-bx - b_y) bx (by linarith) ha
      (by linarith) (fun h => by linarith [hca h]) (fun h => by linarith [hab (by linarith)])
      (fun h => by linarith [hbc (by linarith)])
    linarith

/-- No point of contact is a point, and the three triples have different free colors. -/
theorem case_none_one (H : Setup F p ![(1, 2), (2, 0), (0, 1)]) :
    Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have b1 := H.plus0
  have c1 := H.minus0
  have c2 := H.plus1
  have a2 := H.minus1
  have a3 := H.plus2
  have b3 := H.minus2
  by_cases h1 : a1y ≤ 0 ∧ b2x ≤ 0
  · obtain ⟨h2, h3⟩ := h1
    refine .mk3 ![0, 1, 2] ![1, 0, 2] (by decide) (by decide)
      (F.meets_pos a1.dir b1 c2 ?_ ?_ ?_ ?_)
      (F.meets_pos a2 b2.dir c1 ?_ ?_ ?_ ?_)
      ((H.type 2).meets rfl rfl)
      0 (F.strict_pos a1.dir b1 c2 ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
    all_goals det
  by_cases h2 : 0 ≤ b2x + b2y ∧ c3y ≤ 0
  · obtain ⟨h3, h4⟩ := h2
    refine .mk3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      (F.meets_pos a2 b3 c3.dir ?_ ?_ ?_ ?_)
      (F.meets_pos a3 b2.dir c2 ?_ ?_ ?_ ?_)
      1 (F.strict_pos a2 b3 c3.dir ?_ ?_ ?_ (.inr (.inr ⟨?_, c3⟩)))
    all_goals det
  by_cases h3 : 0 ≤ a1x + a1y ∧ c3x ≤ 0
  · obtain ⟨h4, h5⟩ := h3
    refine .mk3 ![2, 1, 0] ![0, 1, 2] (by decide) (by decide)
      (F.meets_pos a1.dir b3 c1 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      (F.meets_pos a3 b1 c3.dir ?_ ?_ ?_ ?_)
      0 (F.strict_pos a1.dir b3 c1 ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
    all_goals det
  have key : 0 < a1x * b2y - a1y * b2x ∧ 0 < b2x * c3y - b2y * c3x ∧
      0 < c3x * a1y - c3y * a1x := by
    rcases le_or_gt a1y 0 with h4 | h4
    · have h5 : 0 < b2x := by by_contra! h; exact h1 ⟨h4, h⟩
      have h6 : 0 < c3y := by by_contra! h; exact h2 ⟨by linarith, h⟩
      have h7 : a1x + a1y < 0 := by by_contra! h; exact h3 ⟨h, by linarith⟩
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos a10 b21, mul_pos h5 h6, mul_pos a10 h6,
        mul_pos h5 (show 0 < -a1y by linarith), mul_pos b21 (show 0 < -c3x by linarith),
        mul_pos (show 0 < -(c3x + c3y) by linarith) (show 0 < -a1y by linarith)]
    · have h5 : 0 < c3x := by by_contra! h; exact h3 ⟨by linarith, h⟩
      have h6 : b2x + b2y < 0 := by by_contra! h; exact h2 ⟨h, by linarith⟩
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos a10 b21, mul_pos h4 h5, mul_pos b21 h5,
        mul_pos h4 (show 0 < -b2x by linarith), mul_pos a10 (show 0 < -c3y by linarith),
        mul_pos (show 0 < -(b2x + b2y) by linarith) (show 0 < -c3y by linarith)]
  obtain ⟨h4, h5, h6⟩ := key
  refine .mk3 ![1, 2, 0] ![2, 1, 0] (by decide) (by decide)
    (F.meets_pos a1.dir b2.dir c3.dir ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    ((H.type 0).meets rfl rfl)
    0 (F.strict_pos a1.dir b2.dir c3.dir ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
  all_goals det

/-- No point of contact is a point, and the three triples have different free colors. -/
theorem case_none_two (H : Setup F p ![(2, 1), (0, 2), (1, 0)]) :
    Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have c1 := H.plus0
  have b1 := H.minus0
  have a2 := H.plus1
  have c2 := H.minus1
  have b3 := H.plus2
  have a3 := H.minus2
  by_cases h1 : 0 ≤ b2x + b2y ∧ 0 ≤ c3x * b2y - c3y * b2x
  · obtain ⟨h3, h5⟩ := h1
    refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_neg a3 b2.dir c3.dir ?_ ?_ ?_ ?_)
      1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
    all_goals det
  by_cases h2 : a1y ≤ 0 ∧ 0 ≤ b2x * a1y - b2y * a1x
  · obtain ⟨h3, h5⟩ := h2
    have e : b2x ≤ 0 := by
      by_contra! e
      nlinarith [mul_pos a10 b21, mul_nonneg e.le (neg_nonneg.2 h3)]
    refine .mk3 ![1, 0, 2] ![0, 1, 2] (by decide) (by decide)
      (F.meets_neg a1.dir b2.dir c1 ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      ((H.type 2).meets rfl rfl)
      1 ((H.type 1).strict rfl rfl 1 (b1.lt 1 (by side)))
    all_goals det
  by_cases h4 : c3x ≤ 0 ∧ 0 ≤ a1x * c3y - a1y * c3x
  · obtain ⟨h3, h5⟩ := h4
    have e : 0 ≤ a1x + a1y := by
      by_contra! e
      nlinarith [mul_pos a10 (show 0 < -(c3x + c3y) by linarith),
        mul_nonneg (show 0 ≤ -(a1x + a1y) by linarith) (neg_nonneg.2 h3)]
    refine .mk3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)
      (F.meets_neg a1.dir b3 c3.dir ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      ((H.type 0).meets rfl rfl)
      2 ((H.type 0).strict rfl rfl 0 (a3.lt 0 (by side)))
    all_goals det
  have key := dets_pos_of_cyclic (ay := a1y) (bx := b2x) a10 b21 c32
    (fun h => by by_contra! h'; exact h2 ⟨h, by linarith⟩)
    (fun h => by by_contra! h'; exact h1 ⟨h, by linarith⟩)
    (fun h => by by_contra! h'; exact h4 ⟨h, by linarith⟩)
  obtain ⟨h5, h6, h7⟩ := key
  refine .mk3 ![1, 2, 0] ![2, 1, 0] (by decide) (by decide)
    (F.meets_pos a1.dir b2.dir c3.dir ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    ((H.type 0).meets rfl rfl)
    1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
  all_goals det

/-- No point of contact is a point, and the three triples have different free colors. -/
theorem case_none_three (H : Setup F p ![(1, 2), (0, 2), (1, 0)]) :
    Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have b1 := H.plus0
  have c1 := H.minus0
  have a2 := H.plus1
  have c2 := H.minus1
  have b3 := H.plus2
  have a3 := H.minus2
  by_cases h1 : 0 ≤ b2x + b2y ∧ 0 ≤ c3x * b2y - c3y * b2x
  · obtain ⟨h3, h5⟩ := h1
    refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_neg a3 b2.dir c3.dir ?_ ?_ ?_ ?_)
      1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
    all_goals det
  by_cases h2 : a1y ≤ 0 ∧ 0 ≤ b2x * a1y - b2y * a1x
  · obtain ⟨h3, h5⟩ := h2
    have e : b2x ≤ 0 := by
      by_contra! e
      nlinarith [mul_pos a10 b21, mul_nonneg e.le (neg_nonneg.2 h3)]
    refine .mk3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
      (F.meets_neg a1.dir b2.dir c2 ?_ ?_ ?_ ?_)
      ((H.type 0).meets rfl rfl)
      ((H.type 2).meets rfl rfl)
      1 ((H.type 0).strict rfl rfl 0 (a2.lt 0 (by side)))
    all_goals det
  by_cases h4 : c3x ≤ 0 ∧ 0 ≤ a1x * c3y - a1y * c3x
  · obtain ⟨h3, h5⟩ := h4
    have e : 0 ≤ a1x + a1y := by
      by_contra! e
      nlinarith [mul_pos a10 (show 0 < -(c3x + c3y) by linarith),
        mul_nonneg (show 0 ≤ -(a1x + a1y) by linarith) (neg_nonneg.2 h3)]
    refine .mk3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)
      (F.meets_neg a1.dir b3 c3.dir ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      ((H.type 0).meets rfl rfl)
      2 ((H.type 0).strict rfl rfl 0 (a3.lt 0 (by side)))
    all_goals det
  have key := dets_pos_of_cyclic (ay := a1y) (bx := b2x) a10 b21 c32
    (fun h => by by_contra! h'; exact h2 ⟨h, by linarith⟩)
    (fun h => by by_contra! h'; exact h1 ⟨h, by linarith⟩)
    (fun h => by by_contra! h'; exact h4 ⟨h, by linarith⟩)
  obtain ⟨h5, h6, h7⟩ := key
  refine .mk3 ![1, 2, 0] ![2, 1, 0] (by decide) (by decide)
    (F.meets_pos a1.dir b2.dir c3.dir ?_ ?_ ?_ ?_)
    ((H.type 1).meets rfl rfl)
    ((H.type 0).meets rfl rfl)
    1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
  all_goals det

/-- No point of contact is a point, and the three triples have different free colors. -/
theorem case_none_four (H : Setup F p ![(1, 2), (2, 0), (1, 0)]) :
    Improves p := by
  obtain ⟨a1x, a1y, a1, ha1⟩ := H.free 0 0 (by decide) (by decide)
  have a10 := pos0 (ha1 0 (by decide) (by decide))
  obtain ⟨b2x, b2y, b2, hb2⟩ := H.free 1 1 (by decide) (by decide)
  have b21 := pos1 (hb2 1 (by decide) (by decide))
  obtain ⟨c3x, c3y, c3, hc3⟩ := H.free 2 2 (by decide) (by decide)
  have c32 := pos2 (hc3 2 (by decide) (by decide))
  have b1 := H.plus0
  have c1 := H.minus0
  have c2 := H.plus1
  have a2 := H.minus1
  have b3 := H.plus2
  have a3 := H.minus2
  rcases le_or_gt c3y 0 with h1 | h1
  · rcases le_or_gt 0 (b2x * c3y - b2y * c3x) with h2 | h2
    · refine .mk3 ![0, 1, 2] ![0, 2, 1] (by decide) (by decide)
        ((H.type 0).meets rfl rfl)
        (F.meets_pos a2 b2.dir c3.dir ?_ ?_ ?_ ?_)
        ((H.type 2).meets rfl rfl)
        1 (F.strict_pos a2 b2.dir c3.dir ?_ ?_ ?_ (.inr (.inr ⟨?_, c3⟩)))
      all_goals det
    have e : 0 ≤ b2x + b2y := by
      by_contra! e
      nlinarith [mul_pos b21 (show 0 < -(c3x + c3y) by linarith),
        mul_nonneg (show 0 ≤ -(b2x + b2y) by linarith) (neg_nonneg.2 h1)]
    refine .mk3 ![0, 2, 1] ![0, 1, 2] (by decide) (by decide)
      ((H.type 0).meets rfl rfl)
      ((H.type 1).meets rfl rfl)
      (F.meets_neg a3 b2.dir c3.dir ?_ ?_ ?_ ?_)
      1 ((H.type 1).strict rfl rfl 1 (b3.lt 1 (by side)))
    all_goals det
  · rcases le_or_gt 0 (c3x * a1y - c3y * a1x) with h2 | h2
    · refine .mk3 ![0, 1, 2] ![2, 1, 0] (by decide) (by decide)
        (F.meets_pos a1.dir b1 c3.dir ?_ ?_ ?_ ?_)
        ((H.type 1).meets rfl rfl)
        ((H.type 2).meets rfl rfl)
        0 (F.strict_pos a1.dir b1 c3.dir ?_ ?_ ?_ (.inl ⟨?_, a1⟩))
      all_goals det
    have e : 0 ≤ a1x + a1y := by
      by_contra! e
      nlinarith [mul_pos a10 (show 0 < -(c3x + c3y) by linarith),
        mul_pos (show 0 < -(a1x + a1y) by linarith) (show 0 < -c3x by linarith)]
    refine .mk3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)
      (F.meets_neg a1.dir b3 c3.dir ?_ ?_ ?_ ?_)
      ((H.type 1).meets rfl rfl)
      ((H.type 0).meets rfl rfl)
      2 ((H.type 0).strict rfl rfl 0 (a3.lt 0 (by side)))
    all_goals det

end TopComb.PlanarColoredTverberg
