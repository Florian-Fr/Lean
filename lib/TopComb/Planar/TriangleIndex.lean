module

public import TopComb.Algebra.LineAdditiveFunctions
public import TopComb.Planar.CrossingIndex

/-!
# The crossing index of a triangle

Let `q 0`, `q 1`, `q 2` be the vertices of a triangle in `ℝ × ℝ` that is not degenerate, and let `D`
be twice its signed area. The crossing index of the closed polygon `q` at a point that is not on the
polygon is the sign of `D` if the point is in the triangle, and `0` otherwise.

The position of a point `z` with respect to the triangle is given by the three numbers
`edgeSide q i z`, the determinants of the vectors `q (i + 1) - q i` and `z - q i`. Their sum is `D`,
and `z` is in the triangle if all three have the sign of `D`.

## Main results

* `TopComb.Planar.doubleArea`, `TopComb.Planar.edgeSide`: the determinants.
* `TopComb.Planar.crossingIndex_triangle`: the crossing index of a triangle.
-/

@[expose] public section

open Set

namespace TopComb.Planar

/-- Twice the signed area of a triangle. -/
def doubleArea (q : Fin 3 → ℝ × ℝ) : ℝ := lineAdditivePlaneDet (q 1 - q 0) (q 2 - q 1)

/-- Twice the signed area of the triangle with the edge `i` of `q` as its base and with the
apex `z`. -/
def edgeSide (q : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) : ℝ := lineAdditivePlaneDet (q (i + 1) - q i) (z - q i)

variable {q : Fin 3 → ℝ × ℝ} {z : ℝ × ℝ}

theorem continuous_edgeSide (q : Fin 3 → ℝ × ℝ) (i : Fin 3) : Continuous (edgeSide q i) := by
  unfold edgeSide lineAdditivePlaneDet
  fun_prop

theorem sum_edgeSide (q : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    edgeSide q 0 z + edgeSide q 1 z + edgeSide q 2 z = doubleArea q := by
  simp only [edgeSide, doubleArea, lineAdditivePlaneDet, Fin.isValue, zero_add, Fin.reduceAdd, Prod.fst_sub,
    Prod.snd_sub]
  ring

/-- The numbers `edgeSide q i z` are barycentric coordinates of `z`, up to the factor
`doubleArea q`. -/
theorem sum_edgeSide_smul (q : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    edgeSide q 0 z • (q 2 - z) + edgeSide q 1 z • (q 0 - z) + edgeSide q 2 z • (q 1 - z) = 0 := by
  ext <;>
  · simp only [edgeSide, lineAdditivePlaneDet, Fin.isValue, zero_add, Fin.reduceAdd, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    ring

/-- An edge goes up through the height of `z` and `z` is on its left side if and only if the edge
has the crossing `1`. -/
theorem crossing_eq (q : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) :
    crossing (q i) (q (i + 1)) z =
      (if z.2 < (q (i + 1)).2 then 1 else 0) * (if z.2 < (q i).2 then 0 else 1) *
        (if 0 < edgeSide q i z then 1 else 0) -
      (if z.2 < (q (i + 1)).2 then 0 else 1) * (if z.2 < (q i).2 then 1 else 0) *
        (if edgeSide q i z < 0 then 1 else 0) := by
  have key (h : (q (i + 1)).2 - (q i).2 ≠ 0) : edgeSide q i z =
      ((q (i + 1)).2 - (q i).2) * (lineAt (q i) (q (i + 1)) z.2 - z.1) := by
    simp only [edgeSide, lineAdditivePlaneDet, lineAt, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring
  rw [crossing, crossingSign]
  by_cases hb : z.2 < (q (i + 1)).2 <;> by_cases ha : z.2 < (q i).2
  · simp [ha, hb]
  · have h : 0 < (q (i + 1)).2 - (q i).2 := by linarith
    have h1 : (0 < edgeSide q i z) ↔ z.1 < lineAt (q i) (q (i + 1)) z.2 := by
      rw [key h.ne', mul_pos_iff_of_pos_left h, sub_pos]
    simp [ha, hb, h1]
  · have h : (q (i + 1)).2 - (q i).2 < 0 := by linarith
    have h1 : (edgeSide q i z < 0) ↔ z.1 < lineAt (q i) (q (i + 1)) z.2 := by
      rw [key h.ne, mul_neg_iff]
      simp only [h, h.not_gt, true_and, false_and, false_or, sub_pos]
    simp only [ha, hb, h1]
    split_ifs <;> simp
  · simp [ha, hb]

/-- If a point is on the line of an edge that crosses its height, then it is on the edge. -/
theorem edgeSide_ne_zero (hz : z ∉ polygon q) {i : Fin 3}
    (h : ¬ (z.2 < (q (i + 1)).2 ↔ z.2 < (q i).2)) : edgeSide q i z ≠ 0 := by
  intro h0
  have hs : crossingSign (q i) (q (i + 1)) z.2 ≠ 0 := by
    rw [crossingSign]
    by_cases hb : z.2 < (q (i + 1)).2 <;> by_cases ha : z.2 < (q i).2 <;>
      simp [ha, hb] at h ⊢
  obtain ⟨hab, hy⟩ := mem_uIcc_of_crossingSign_ne_zero hs
  refine hz (mem_polygon.2 ⟨i, ?_⟩)
  have h1 := lineAt_mem_segment hab hy
  have h2 : (q (i + 1)).2 - (q i).2 ≠ 0 := sub_ne_zero.2 hab.symm
  have h3 : lineAt (q i) (q (i + 1)) z.2 = z.1 := by
    have : edgeSide q i z =
        ((q (i + 1)).2 - (q i).2) * (lineAt (q i) (q (i + 1)) z.2 - z.1) := by
      simp only [edgeSide, lineAdditivePlaneDet, lineAt, Prod.fst_sub, Prod.snd_sub]
      field_simp
      ring
    rw [this, mul_eq_zero, sub_eq_zero (b := z.1)] at h0
    exact h0.resolve_left h2
  rw [h3] at h1
  exact h1

/-- If `z` is on the line of an edge and on the same side of the two other edges, then `z` is on the
edge. -/
theorem edgeSide_ne_zero_of_mul_pos (hz : z ∉ polygon q) (i : Fin 3)
    (h : 0 < edgeSide q (i + 1) z * edgeSide q (i + 2) z) : edgeSide q i z ≠ 0 := by
  intro h0
  have h1 : edgeSide q (i + 1) z • (q i - z) + edgeSide q (i + 2) z • (q (i + 1) - z) = 0 := by
    have h2 := sum_edgeSide_smul q z
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_add,
      Fin.reduceAdd] at h0 ⊢ <;> rw [h0, zero_smul] at h2 <;> rw [← h2] <;> abel
  set a := edgeSide q (i + 1) z
  set b := edgeSide q (i + 2) z
  have hab : 0 < a * (a + b) := by nlinarith [mul_self_nonneg a]
  have hab' : 0 < b * (a + b) := by nlinarith [mul_self_nonneg b]
  have hne : a + b ≠ 0 := right_ne_zero_of_mul hab.ne'
  refine hz (mem_polygon.2 ⟨i, a / (a + b), b / (a + b), ?_, ?_, ?_, ?_⟩)
  · rw [← mul_div_mul_right _ _ hne]
    exact div_nonneg hab.le (mul_self_nonneg _)
  · rw [← mul_div_mul_right _ _ hne]
    exact div_nonneg hab'.le (mul_self_nonneg _)
  · rw [← add_div, div_self hne]
  · have h3 : a • q i + b • q (i + 1) = (a + b) • z := by
      rw [add_smul, ← sub_eq_zero, ← h1, smul_sub, smul_sub]
      abel
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, h3, smul_smul,
      inv_mul_cancel₀ hne, one_smul]

/-- The signs of three numbers with `u x + d y + t w = 0` if `x`, `y` and `w` have different
signs. -/
theorem sign_of_sum_eq_zero {u d t x y w : ℝ} (h : u * x + d * y + t * w = 0)
    (hs : 0 < x ∧ 0 < y ∧ w ≤ 0 ∨ x ≤ 0 ∧ y ≤ 0 ∧ 0 < w) (ht : 0 < u * d → t ≠ 0) :
    (0 < u → 0 < d → 0 < t) ∧ (u < 0 → d < 0 → t < 0) := by
  constructor
  · intro hu hd
    refine lt_of_le_of_ne ?_ (ht (mul_pos hu hd)).symm
    by_contra! hcon
    rcases hs with ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩
    · nlinarith [mul_pos hu hx, mul_pos hd hy, mul_nonneg_of_nonpos_of_nonpos hcon.le hw]
    · nlinarith [mul_nonneg hu.le (neg_nonneg.2 hx), mul_nonneg hd.le (neg_nonneg.2 hy),
        mul_pos (neg_pos.2 hcon) hw]
  · intro hu hd
    refine lt_of_le_of_ne ?_ (ht (mul_pos_of_neg_of_neg hu hd))
    by_contra! hcon
    rcases hs with ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩
    · nlinarith [mul_pos (neg_pos.2 hu) hx, mul_pos (neg_pos.2 hd) hy,
        mul_nonneg hcon.le (neg_nonneg.2 hw)]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hu.le hx,
        mul_nonneg_of_nonpos_of_nonpos hd.le hy, mul_pos hcon hw]

/-- **The crossing index of a triangle**, in terms of the signs of the numbers `edgeSide q i z`. -/
theorem crossingIndex_triangle (hz : z ∉ polygon q) : crossingIndex q z =
    if ∀ i, 0 < edgeSide q i z then 1 else if ∀ i, edgeSide q i z < 0 then -1 else 0 := by
  have h := congrArg Prod.snd (sum_edgeSide_smul q z)
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero] at h
  have e0 := edgeSide_ne_zero hz (i := 0)
  have e1 := edgeSide_ne_zero hz (i := 1)
  have e2 := edgeSide_ne_zero hz (i := 2)
  have f0 := edgeSide_ne_zero_of_mul_pos hz 0
  have f1 := edgeSide_ne_zero_of_mul_pos hz 1
  have f2 := edgeSide_ne_zero_of_mul_pos hz 2
  have g0 : (q 0).2 - z.2 = 0 → (q 1).2 - z.2 = 0 → edgeSide q 0 z = 0 := by
    intro h1 h2
    rw [edgeSide, lineAdditivePlaneDet]
    simp only [Fin.isValue, zero_add, Prod.fst_sub, Prod.snd_sub]
    rw [show (q 1).2 - (q 0).2 = 0 by linarith, show z.2 - (q 0).2 = 0 by linarith]
    ring
  have hall : (∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2) := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  rw [crossingIndex, Fin.sum_univ_three, crossing_eq, crossing_eq, crossing_eq]
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at e0 e1 e2 f0 f1 f2
  simp only [hall, Fin.isValue, zero_add, Fin.reduceAdd]
  generalize edgeSide q 0 z = a at *
  generalize edgeSide q 1 z = b at *
  generalize edgeSide q 2 z = c at *
  have hsame (hs : (0 < (q 0).2 - z.2 ∧ 0 < (q 1).2 - z.2 ∧ 0 < (q 2).2 - z.2) ∨
      (q 0).2 - z.2 ≤ 0 ∧ (q 1).2 - z.2 ≤ 0 ∧ (q 2).2 - z.2 ≤ 0) :
      ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) := by
    constructor
    · rintro ⟨ha, hb, hc⟩
      rcases hs with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · nlinarith [mul_pos ha h2, mul_pos hb h0, mul_pos hc h1]
      · have k2 := mul_nonpos_of_nonneg_of_nonpos ha.le h2
        have k0 := mul_nonpos_of_nonneg_of_nonpos hb.le h0
        have k1 := mul_nonpos_of_nonneg_of_nonpos hc.le h1
        exact ha.ne' (g0
          ((mul_eq_zero.1 (by linarith : b * ((q 0).2 - z.2) = 0)).resolve_left hb.ne')
          ((mul_eq_zero.1 (by linarith : c * ((q 1).2 - z.2) = 0)).resolve_left hc.ne'))
    · rintro ⟨ha, hb, hc⟩
      rcases hs with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · nlinarith [mul_neg_of_neg_of_pos ha h2, mul_neg_of_neg_of_pos hb h0,
          mul_neg_of_neg_of_pos hc h1]
      · have k2 := mul_nonneg_of_nonpos_of_nonpos ha.le h2
        have k0 := mul_nonneg_of_nonpos_of_nonpos hb.le h0
        have k1 := mul_nonneg_of_nonpos_of_nonpos hc.le h1
        exact ha.ne (g0 ((mul_eq_zero.1 (by linarith : b * ((q 0).2 - z.2) = 0)).resolve_left hb.ne)
          ((mul_eq_zero.1 (by linarith : c * ((q 1).2 - z.2) = 0)).resolve_left hc.ne))
  -- the vertex `q 0`, `q 1` or `q 2` is separated from the two others
  have s0 := sign_of_sum_eq_zero (u := a) (d := c) (t := b) (x := (q 2).2 - z.2)
    (y := (q 1).2 - z.2) (w := (q 0).2 - z.2) (by linarith) (ht := by rw [mul_comm]; exact f1)
  have s1 := sign_of_sum_eq_zero (u := a) (d := b) (t := c) (x := (q 2).2 - z.2)
    (y := (q 0).2 - z.2) (w := (q 1).2 - z.2) (by linarith) (ht := f2)
  have s2 := sign_of_sum_eq_zero (u := b) (d := c) (t := a) (x := (q 0).2 - z.2)
    (y := (q 1).2 - z.2) (w := (q 2).2 - z.2) (by linarith) (ht := f0)
  simp only [sub_pos, sub_nonpos] at hsame s0 s1 s2
  have hsigns {u d : ℝ} (hu : u ≠ 0) (hd : d ≠ 0) : (0 < u ∧ 0 < d) ∨ (u < 0 ∧ d < 0) ∨
      (0 < u ∧ d < 0) ∨ (u < 0 ∧ 0 < d) := by
    rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hd with h' | h' <;> simp [h, h']
  rcases lt_or_ge z.2 (q 0).2 with h0 | h0 <;> rcases lt_or_ge z.2 (q 1).2 with h1 | h1 <;>
    rcases lt_or_ge z.2 (q 2).2 with h2 | h2
  · simp [h0, h1, h2, (hsame (.inl ⟨h0, h1, h2⟩)).1, (hsame (.inl ⟨h0, h1, h2⟩)).2]
  · have s := s2 (.inl ⟨h0, h1, h2⟩)
    rcases hsigns (e1 (by simp [h1, h2.not_gt])) (e2 (by simp [h0, h2.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h0, h1, h2.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · have s := s1 (.inl ⟨h2, h0, h1⟩)
    rcases hsigns (e0 (by simp [h0, h1.not_gt])) (e1 (by simp [h2, h1.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h0, h2, h1.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · have s := s0 (.inr ⟨h2, h1, h0⟩)
    rcases hsigns (e0 (by simp [h0, h1.not_gt])) (e2 (by simp [h0, h2.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h0, h2.not_gt, h1.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · have s := s0 (.inl ⟨h2, h1, h0⟩)
    rcases hsigns (e0 (by simp [h1, h0.not_gt])) (e2 (by simp [h2, h0.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h1, h2, h0.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · have s := s1 (.inr ⟨h2, h0, h1⟩)
    rcases hsigns (e0 (by simp [h1, h0.not_gt])) (e1 (by simp [h1, h2.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h1, h2.not_gt, h0.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · have s := s2 (.inr ⟨h0, h1, h2⟩)
    rcases hsigns (e1 (by simp [h2, h1.not_gt])) (e2 (by simp [h2, h0.not_gt])) with
      ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ <;>
      simp [h2, h1.not_gt, h0.not_gt, k, k', k.not_gt, k'.not_gt, s.1, s.2]
  · simp [h0.not_gt, h1.not_gt, h2.not_gt, (hsame (.inr ⟨h0, h1, h2⟩)).1,
      (hsame (.inr ⟨h0, h1, h2⟩)).2]

end TopComb.Planar
