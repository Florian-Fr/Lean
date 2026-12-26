module

public import TopComb.NormalBalls.ModelPlanes
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE

/-!
# Angles and sides of triangles for `κ = 0`

Let `A`, `B`, `C` be three different points of a normal region of a space of curvature at most `0`,
for instance of a CAT(0) space, with the sides `a = |BC|`, `b = |AC|`, `c = |AB|` and the angles
`α`, `β`, `γ`. Then

* `α + β + γ ≤ π` (`IsNormalRegion.angle_sum_le`);
* `a² + b² - 2ab cos γ ≤ c²` (`IsNormalRegion.law_of_cosines_le`);
* `c ≤ b cos α + a cos β` (`IsNormalRegion.side_le`).

If equality holds in one of these inequalities, then it holds in all, and all angles are equal to
the comparison angles (`IsNormalRegion.angle_equality_tfae`); by
`IsNormalRegion.rigidity_tfae_model` the triangle then spans an isometric copy of a flat triangle.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 9.1.20.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces

namespace TopComb.NormalBalls

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- **The angle of a triangle in a normal region is at most the comparison angle.** -/
theorem IsNormalRegion.vertexAngle_le {U : Set X} (hU : IsNormalRegion κ U) {a b c : X} (ha : a ∈ U)
    (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π) :
    vertexAngle a b c ≤ compAngle κ (dist a b) (dist a c) (dist b c) := by
  have := hU.isCATSpace
  lift a to U using ha
  lift b to U using hb
  lift c to U using hc
  have hab' : a ≠ b := fun h => hab (congrArg _ h)
  have hac' : a ≠ c := fun h => hac (congrArg _ h)
  rw [hU.vertexAngle_coe hab' hac']
  exact IsCATSpace.vertexAngle_le hab' hac' hp

/-- The angle at a vertex is not negative and at most `π`, in a normal region. -/
theorem IsNormalRegion.vertexAngle_mem_Icc {U : Set X} (hU : IsNormalRegion κ U) {a b c : X}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) :
    vertexAngle a b c ∈ Icc 0 π := by
  obtain ⟨γ, hγ⟩ := hU.exists_isGeodesicSegment ha hb
  obtain ⟨η, hη⟩ := hU.exists_isGeodesicSegment ha hc
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, e1, e2, e3, -⟩ := exists_isShortestOn hη
  rw [hU.vertexAngle_eq_upperAngle ha hb hc g1 (dist_pos.2 hab) g2 g3 e1 (dist_pos.2 hac) e2 e3]
  exact ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩

/-- One angle equal to the comparison angle gives three. -/
theorem IsNormalRegion.vertexAngle_eq_all {U : Set X} (hU : IsNormalRegion κ U) {a b c : X}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hp : √κ * (dist a b + dist b c + dist c a) < 2 * π)
    (h : vertexAngle a b c = compAngle κ (dist a b) (dist a c) (dist b c)) :
    vertexAngle b a c = compAngle κ (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle κ (dist c a) (dist c b) (dist a b) := by
  obtain ⟨M, _, h1, h2, hM⟩ := exists_modelPlane κ
  obtain ⟨a', b', c', e1, e2, e3⟩ := hM.exists_triangle hp
  have H := (hU.rigidity_tfae_model ha hb hc hab hbc hac hp e1 e2 e3).out 1 3
  exact (H.1 h).2

/-- The comparison angle for `κ = 0` is the angle of a Euclidean triangle. -/
theorem compAngle_zero_eq_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z : V} (hy : x ≠ y) (hz : x ≠ z) :
    compAngle 0 (dist x y) (dist x z) (dist y z) = EuclideanGeometry.angle y x z := by
  have hp : √(0 : ℝ) * (dist y x + dist x z + dist z y) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  have hT := (isModelTriangle_dist hp).rotate
  have h1 := dist_pos.2 hy
  have h2 := dist_pos.2 hz
  rw [dist_comm y x, dist_comm z x, dist_comm z y] at hT
  have h3 := EuclideanGeometry.law_cos y x z
  refine injOn_cos ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ?_
  rw [hT.cos_compAngle_zero h1 h2, div_eq_iff (by positivity)]
  rw [dist_comm y x, dist_comm z x] at h3
  linear_combination -h3

/-- The sum of the angles of a Euclidean triangle. -/
theorem compAngle_zero_sum {a b c : ℝ} (h : IsModelTriangle 0 a b c) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : compAngle 0 b c a + compAngle 0 a c b + compAngle 0 a b c = π := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ := hasModelTriangles_euclideanPlane a b c h
  have hxy : x ≠ y := dist_pos.1 ha
  have hxz : x ≠ z := dist_pos.1 hb
  have hyz : y ≠ z := dist_pos.1 hc
  have h1 := compAngle_zero_eq_angle hxy hxz
  have h2 := compAngle_zero_eq_angle hxy.symm hyz
  have h3 := compAngle_zero_eq_angle hxz.symm hyz.symm
  rw [dist_comm y x] at h2
  rw [dist_comm z x, dist_comm z y] at h3
  rw [h1, h2, h3, EuclideanGeometry.angle_comm y x z]
  linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy.symm,
    EuclideanGeometry.angle_comm x y z, EuclideanGeometry.angle_comm y z x,
    EuclideanGeometry.angle_comm z x y]

section Inequalities

variable {U : Set X} (hU : IsNormalRegion 0 U) {A B C : X} (hA : A ∈ U) (hB : B ∈ U) (hC : C ∈ U)
  (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)

include hU hA hB hC hAB hBC hAC

/-- The comparison of all three angles with the angles `α₀`, `β₀`, `γ₀` of a Euclidean triangle. -/
private theorem comparison_data : ∃ α₀ β₀ γ₀ : ℝ,
    compAngle 0 (dist A B) (dist A C) (dist B C) = α₀ ∧
    compAngle 0 (dist B A) (dist B C) (dist A C) = β₀ ∧
    compAngle 0 (dist C A) (dist C B) (dist A B) = γ₀ ∧
    vertexAngle A B C ∈ Icc 0 α₀ ∧ vertexAngle B A C ∈ Icc 0 β₀ ∧ vertexAngle C A B ∈ Icc 0 γ₀ ∧
    α₀ ≤ π ∧ β₀ ≤ π ∧ γ₀ ≤ π ∧ α₀ + β₀ + γ₀ = π ∧
    dist A B ^ 2 = dist B C ^ 2 + dist A C ^ 2 - 2 * dist B C * dist A C * cos γ₀ ∧
    dist A B = dist A C * cos α₀ + dist B C * cos β₀ := by
  have hp (x y z : X) : √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  have a0 := dist_pos.2 hBC
  have b0 := dist_pos.2 hAC
  have c0 := dist_pos.2 hAB
  have hT : IsModelTriangle 0 (dist A B) (dist A C) (dist B C) := by
    have := isModelTriangle_dist (hp B A C)
    rw [dist_comm C B, dist_comm B A, dist_comm C A] at this
    exact this.rotate
  have hT2 : IsModelTriangle 0 (dist A B) (dist B C) (dist A C) := hT.rotate.rotate.swap
  have hT3 : IsModelTriangle 0 (dist A C) (dist B C) (dist A B) := hT.rotate
  have k1 := compAngle_zero_sum hT c0 b0 a0
  have k2 := hT.cos_compAngle_zero c0 b0
  have k3 := hT2.cos_compAngle_zero c0 a0
  have k4 := hT3.cos_compAngle_zero b0 a0
  refine ⟨_, _, _, rfl, rfl, rfl, ⟨(hU.vertexAngle_mem_Icc hA hB hC hAB hAC).1,
    hU.vertexAngle_le hA hB hC hAB hAC (hp _ _ _)⟩,
    ⟨(hU.vertexAngle_mem_Icc hB hA hC hAB.symm hBC).1,
    hU.vertexAngle_le hB hA hC hAB.symm hBC (hp _ _ _)⟩,
    ⟨(hU.vertexAngle_mem_Icc hC hA hB hAC.symm hBC.symm).1,
    hU.vertexAngle_le hC hA hB hAC.symm hBC.symm (hp _ _ _)⟩, compAngle_le_pi _ _ _ _,
    compAngle_le_pi _ _ _ _, compAngle_le_pi _ _ _ _, ?_, ?_, ?_⟩
  · rw [dist_comm B A, dist_comm C A, dist_comm C B]; linarith
  · rw [dist_comm C A, dist_comm C B, k4]; field_simp; ring
  · rw [dist_comm B A, k2, k3]; field_simp; ring

/-- **The sum of the angles of a triangle is at most `π`** for curvature at most `0`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 9.1.20). -/
theorem IsNormalRegion.angle_sum_le :
    vertexAngle A B C + vertexAngle B A C + vertexAngle C A B ≤ π := by
  obtain ⟨α, β, γ, -, -, -, h1, h2, h3, -, -, -, h4, -, -⟩ :=
    comparison_data hU hA hB hC hAB hBC hAC
  linarith [h1.2, h2.2, h3.2]

/-- **The inequality of cosines** for curvature at most `0` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 9.1.20). -/
theorem IsNormalRegion.law_of_cosines_le :
    dist B C ^ 2 + dist A C ^ 2 - 2 * dist B C * dist A C * cos (vertexAngle C A B) ≤
      dist A B ^ 2 := by
  obtain ⟨α, β, γ, -, -, -, -, -, h3, -, -, h6, -, h4, -⟩ :=
    comparison_data hU hA hB hC hAB hBC hAC
  have h5 := cos_le_cos_of_nonneg_of_le_pi h3.1 h6 h3.2
  rw [h4]
  have : 0 ≤ dist B C * dist A C := by positivity
  nlinarith

/-- **The projection inequality** for curvature at most `0`: `c ≤ b cos α + a cos β`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 9.1.20). -/
theorem IsNormalRegion.side_le :
    dist A B ≤ dist A C * cos (vertexAngle A B C) + dist B C * cos (vertexAngle B A C) := by
  obtain ⟨α, β, γ, -, -, -, h1, h2, -, h6, h7, -, -, -, h4⟩ :=
    comparison_data hU hA hB hC hAB hBC hAC
  have h5 := cos_le_cos_of_nonneg_of_le_pi h1.1 h6 h1.2
  have h8 := cos_le_cos_of_nonneg_of_le_pi h2.1 h7 h2.2
  calc dist A B = _ := h4
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h5 dist_nonneg)
      (mul_le_mul_of_nonneg_left h8 dist_nonneg)

/-- **The cases of equality** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 9.1.20). If one of the three inequalities is an equality, then all angles are equal to the
comparison angles, which is condition (iii) of `IsNormalRegion.rigidity_tfae_model`; the converse
holds as well. -/
theorem IsNormalRegion.angle_equality_tfae : List.TFAE [
    vertexAngle A B C + vertexAngle B A C + vertexAngle C A B = π,
    dist A B ^ 2 =
      dist B C ^ 2 + dist A C ^ 2 - 2 * dist B C * dist A C * cos (vertexAngle C A B),
    dist A B = dist A C * cos (vertexAngle A B C) + dist B C * cos (vertexAngle B A C),
    vertexAngle A B C = compAngle 0 (dist A B) (dist A C) (dist B C) ∧
      vertexAngle B A C = compAngle 0 (dist B A) (dist B C) (dist A C) ∧
      vertexAngle C A B = compAngle 0 (dist C A) (dist C B) (dist A B)] := by
  have a0 := dist_pos.2 hBC
  have b0 := dist_pos.2 hAC
  have hp (x y z : X) : √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
    rw [sqrt_zero, zero_mul]; positivity
  -- one equal angle gives three equal angles
  have R1 := hU.vertexAngle_eq_all hA hB hC hAB hBC hAC (hp _ _ _)
  have R3 := hU.vertexAngle_eq_all hC hA hB hAC.symm hAB hBC.symm (hp _ _ _)
  obtain ⟨α, β, γ, e1, e2, e3, h1, h2, h3, l1, l2, l3, hs, hc, hd⟩ :=
    comparison_data hU hA hB hC hAB hBC hAC
  tfae_have 4 → 1 := fun ⟨k1, k2, k3⟩ => by rw [k1, k2, k3, e1, e2, e3, hs]
  tfae_have 4 → 2 := fun ⟨k1, k2, k3⟩ => by rw [k3, e3]; exact hc
  tfae_have 4 → 3 := fun ⟨k1, k2, k3⟩ => by rw [k1, k2, e1, e2]; exact hd
  tfae_have 1 → 4 := fun h => by
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h1.2, h2.2, h3.2]
  tfae_have 2 → 4 := fun h => by
    have k : cos (vertexAngle C A B) = cos γ := by
      have : 2 * dist B C * dist A C ≠ 0 := by positivity
      refine mul_left_cancel₀ this ?_
      linarith
    have k' := injOn_cos ⟨h3.1, h3.2.trans l3⟩ ⟨h3.1.trans h3.2, l3⟩ k
    obtain ⟨m1, m2⟩ := R3 (k'.trans e3.symm)
    rw [vertexAngle_comm A, vertexAngle_comm B, m1, m2, compAngle_comm, dist_comm C B,
      compAngle_comm _ (dist B C), dist_comm C A]
    exact ⟨rfl, rfl, by rw [k', ← e3, dist_comm C A, dist_comm C B]⟩
  tfae_have 3 → 4 := fun h => by
    have h5 := cos_le_cos_of_nonneg_of_le_pi h1.1 l1 h1.2
    have h8 := cos_le_cos_of_nonneg_of_le_pi h2.1 l2 h2.2
    have k : cos (vertexAngle A B C) = cos α := by
      refine le_antisymm ?_ h5
      refine le_of_mul_le_mul_left ?_ b0
      linarith [mul_le_mul_of_nonneg_left h8 a0.le]
    have k' := (injOn_cos ⟨h1.1, h1.2.trans l1⟩ ⟨h1.1.trans h1.2, l1⟩ k).trans e1.symm
    exact ⟨k', R1 k'⟩
  tfae_finish

end Inequalities

end TopComb.NormalBalls
