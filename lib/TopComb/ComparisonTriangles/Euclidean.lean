module

public import TopComb.LengthSpaces.ComparisonAngle
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Comparison triangles in the Euclidean plane

The comparison angle `compAngle 0 a b c` is a function of three lengths. This file relates it to
angles between points of a Euclidean space.

* `compAngle_zero_eq_arccos`: the formula `arccos ((a² + b² - c²) / (2 a b))`.
* `angle_eq_compAngle`: the angle `∠ x p y` in an inner product space is the comparison angle of the
  distances of `x`, `p`, `y`.
* `dist_lt_iff_angle_add_lt_pi`, `lt_dist_iff_pi_lt_angle_add` and
  `angle_add_eq_pi_iff_dist_eq`: **Alexandrov's lemma** for points `a`, `b`, `c`, `d` and a triangle
  `a'b'c'` with a point `d'` on the side `a'c'`, such that `|ab| = |a'b'|`, `|bc| = |b'c'|`,
  `|ad| = |a'd'|` and `|dc| = |d'c'|`. The sum of the angles at `d` is less than `π` if and only if
  `|b'd'| < |bd|`.
* `angle_lt_iff_dist_lt`: in this situation `∠ b' a' d' < ∠ b a d` if and only if `|b'd'| < |bd|`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 3.6.25 and Lemma
  4.3.3.
-/

public section

open Real TauCeti TopComb.LengthSpaces
open scoped EuclideanGeometry

namespace TopComb.ComparisonTriangles

/-- The Euclidean comparison angle by the law of cosines. -/
theorem compAngle_zero_eq_arccos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    compAngle 0 a b c = arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) := by
  rw [compAngle, compHav]
  congr 1
  simp only [curvatureSine_zero_left]
  field_simp
  ring

section Points

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P]
  [NormedAddTorsor E P] {a b c d p x y : P} {a' b' c' d' : P}

/-- An angle of a Euclidean triangle is the comparison angle of its sides. -/
theorem angle_eq_compAngle (hx : x ≠ p) (hy : y ≠ p) :
    ∠ x p y = compAngle 0 (dist p x) (dist p y) (dist x y) := by
  have hx' := dist_ne_zero.2 hx.symm
  have hy' := dist_ne_zero.2 hy.symm
  have h := EuclideanGeometry.law_cos x p y
  rw [compAngle_zero_eq_arccos hx' hy', ← arccos_cos (EuclideanGeometry.angle_nonneg x p y)
    (EuclideanGeometry.angle_le_pi x p y)]
  congr 1
  rw [eq_div_iff (by positivity)]
  rw [dist_comm x p, dist_comm y p] at h
  linear_combination h

/-- With two fixed sides the angle is monotone in the third side. -/
theorem angle_lt_angle_iff (hx : x ≠ p) (hy : y ≠ p) (h1 : dist a b = dist p x)
    (h2 : dist a c = dist p y) : ∠ b a c < ∠ x p y ↔ dist b c < dist x y := by
  have hb : b ≠ a := fun h => dist_ne_zero.2 hx.symm (by rw [← h1, h, dist_self])
  have hc : c ≠ a := fun h => dist_ne_zero.2 hy.symm (by rw [← h2, h, dist_self])
  have e1 := EuclideanGeometry.law_cos b a c
  have e2 := EuclideanGeometry.law_cos x p y
  rw [dist_comm b a, dist_comm c a, h1, h2] at e1
  rw [dist_comm x p, dist_comm y p] at e2
  have p1 := dist_pos.2 hx.symm
  have p2 := dist_pos.2 hy.symm
  rw [← strictAntiOn_cos.lt_iff_gt ⟨EuclideanGeometry.angle_nonneg _ _ _,
    EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨EuclideanGeometry.angle_nonneg _ _ _,
    EuclideanGeometry.angle_le_pi _ _ _⟩, ← sq_lt_sq₀ dist_nonneg dist_nonneg]
  constructor <;> intro h <;> nlinarith [mul_pos p1 p2]

/-- The cosines of the angles at `d` in the form of Stewart's theorem. -/
private theorem stewart_identity (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (had : dist a d = dist a' d') (hdc : dist d c = dist d' c')
    (hd' : dist a' d' + dist d' c' = dist a' c') (ha : a ≠ d) (hc : c ≠ d) :
    (dist d c + dist a d) * (dist b d ^ 2 - dist b' d' ^ 2) =
      2 * (dist b d * dist a d * dist d c) * (cos (∠ a d b) + cos (∠ b d c)) := by
  have ha' : a' ≠ d' := dist_ne_zero.1 (had ▸ dist_ne_zero.2 ha)
  have hc' : d' ≠ c' := dist_ne_zero.1 (hdc ▸ dist_ne_zero.2 hc.symm)
  have e1 := EuclideanGeometry.law_cos a d b
  have e2 := EuclideanGeometry.law_cos b d c
  have e3 := EuclideanGeometry.law_cos a' d' b'
  have e4 := EuclideanGeometry.law_cos b' d' c'
  have hs : Sbtw ℝ a' d' c' := ⟨dist_add_dist_eq_iff.1 hd', ha'.symm, hc'⟩
  have e5 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi b' hs.angle₁₂₃_eq_pi
  rw [EuclideanGeometry.angle_comm b' d' a', ← eq_sub_iff_add_eq] at e5
  rw [e5, cos_pi_sub, ← hab, ← had] at e3
  rw [dist_comm c' d', ← hbc, ← hdc] at e4
  rw [dist_comm c d] at e2
  linear_combination dist d c * (e3 - e1) + dist a d * (e4 - e2)

private theorem mul_neg_iff_right {r s : ℝ} (hr : 0 < r) : r * s < 0 ↔ s < 0 := by
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]

/-- **Alexandrov's lemma**, first case (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 4.3.3). -/
theorem dist_lt_iff_angle_add_lt_pi (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (had : dist a d = dist a' d') (hdc : dist d c = dist d' c')
    (hd' : dist a' d' + dist d' c' = dist a' c') (ha : a ≠ d) (hc : c ≠ d) (hb : b ≠ d) :
    ∠ a d b + ∠ b d c < π ↔ dist b' d' < dist b d := by
  have h := stewart_identity hab hbc had hdc hd' ha hc
  have p1 := dist_pos.2 ha
  have p2 := dist_pos.2 hc.symm
  have p3 := dist_pos.2 hb
  have p4 : 0 < 2 * (dist b d * dist a d * dist d c) := by positivity
  rw [← lt_sub_iff_add_lt, ← strictAntiOn_cos.lt_iff_gt
    ⟨sub_nonneg.2 (EuclideanGeometry.angle_le_pi _ _ _),
      sub_le_self _ (EuclideanGeometry.angle_nonneg _ _ _)⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩, cos_pi_sub,
    neg_lt_iff_pos_add', add_comm, ← mul_pos_iff_of_pos_left p4, ← h,
    mul_pos_iff_of_pos_left (by positivity), sub_pos, sq_lt_sq₀ dist_nonneg dist_nonneg]

/-- **Alexandrov's lemma**, second case (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 4.3.3). -/
theorem lt_dist_iff_pi_lt_angle_add (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (had : dist a d = dist a' d') (hdc : dist d c = dist d' c')
    (hd' : dist a' d' + dist d' c' = dist a' c') (ha : a ≠ d) (hc : c ≠ d) (hb : b ≠ d) :
    π < ∠ a d b + ∠ b d c ↔ dist b d < dist b' d' := by
  have h := stewart_identity hab hbc had hdc hd' ha hc
  have p1 := dist_pos.2 ha
  have p2 := dist_pos.2 hc.symm
  have p3 := dist_pos.2 hb
  have p4 : 0 < 2 * (dist b d * dist a d * dist d c) := by positivity
  rw [← sub_lt_iff_lt_add, ← strictAntiOn_cos.lt_iff_gt
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨sub_nonneg.2 (EuclideanGeometry.angle_le_pi _ _ _),
      sub_le_self _ (EuclideanGeometry.angle_nonneg _ _ _)⟩, cos_pi_sub,
    lt_neg_iff_add_neg, ← mul_neg_iff_right p4, ← h, mul_neg_iff_right (by positivity), sub_neg,
    sq_lt_sq₀ dist_nonneg dist_nonneg]

/-- **Alexandrov's lemma**, the case of equality. -/
theorem angle_add_eq_pi_iff_dist_eq (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (had : dist a d = dist a' d') (hdc : dist d c = dist d' c')
    (hd' : dist a' d' + dist d' c' = dist a' c') (ha : a ≠ d) (hc : c ≠ d) (hb : b ≠ d) :
    ∠ a d b + ∠ b d c = π ↔ dist b' d' = dist b d := by
  have h1 := dist_lt_iff_angle_add_lt_pi hab hbc had hdc hd' ha hc hb
  have h2 := lt_dist_iff_pi_lt_angle_add hab hbc had hdc hd' ha hc hb
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ne_iff_lt_or_gt, ne_iff_lt_or_gt, h1, h2]

/-- The angles at an end point of the straightened side in Alexandrov's lemma. -/
theorem angle_lt_iff_dist_lt (hab : dist a b = dist a' b') (had : dist a d = dist a' d')
    (hb : b ≠ a) (hd : d ≠ a) :
    ∠ b' a' d' < ∠ b a d ↔ dist b' d' < dist b d :=
  angle_lt_angle_iff hb hd hab.symm had.symm

end Points

end TopComb.ComparisonTriangles
