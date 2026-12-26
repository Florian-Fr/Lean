module

public import TopComb.NormalBalls.Overview

/-!
# Chapter 9, Section 1: extreme cases of the comparison conditions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.1.4, pp. 314–315:
Proposition 9.1.19 and Exercise 9.1.20.

For three points of a normal region `vertexAngle a b c` is the angle at `a` between the shortest
paths from `a` to `b` and `c` (`definition_vertexAngle`), and `compAngle k |ab| |ac| |bc|` is the
corresponding angle of the comparison triangle in the plane of curvature `k`. A model plane is a
metric space `M` in which the comparison of triangles holds with equality (`IsCATSpace k M` and
`IsCBBSpace k M`); `proposition_9_1_19_model` proves that there is one that contains the comparison
triangles. The region bounded by a triangle is the union of the shortest paths from `b` to the
points between `a` and `c`, `fullTriangle a b c`.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.NormalBalls

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {k : ℝ} {U : Set X} {a b c : X}

/-- The number `vertexAngle a b c` is the angle at `a` between the shortest paths to `b` and `c`. -/
theorem definition_vertexAngle (hU : IsNormalRegion k U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) {γ η : ℝ → X} (hγ : IsShortestOn γ (Icc 0 (dist a b)))
    (hη : IsShortestOn η (Icc 0 (dist a c))) (hγ0 : γ 0 = a) (hγ1 : γ (dist a b) = b)
    (hη0 : η 0 = a) (hη1 : η (dist a c) = c) : vertexAngle a b c = upperAngle γ η :=
  hU.vertexAngle_eq_upperAngle ha hb hc hγ (dist_pos.2 hab) hγ0 hγ1 hη (dist_pos.2 hac) hη0 hη1

/-- **Proposition 9.1.19** (p. 314): for a triangle `abc` in a normal region and a comparison
triangle `a'b'c'` in a model plane `M` the following are equivalent: (i) the angles at `a` are
equal; (ii) for one point `x` between `a` and `c` the distance to `b` is the one in the comparison
triangle; (iii) all angles are equal; (iv) there is a distance-preserving map from the full triangle
`a'b'c'` to `X` that takes the vertices to the vertices. Its image is convex. -/
theorem proposition_9_1_19 {M : Type*} [MetricSpace M] [IsCATSpace k M] [IsCBBSpace k M]
    (hU : IsNormalRegion k U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hp : √k * (dist a b + dist b c + dist c a) < 2 * π) {a' b' c' : M}
    (h₁ : dist a b = dist a' b') (h₂ : dist b c = dist b' c') (h₃ : dist a c = dist a' c') :
    List.TFAE [
    vertexAngle a b c = compAngle k (dist a b) (dist a c) (dist b c),
    ∃ x, x ≠ a ∧ x ≠ c ∧ dist a x + dist x c = dist a c ∧
      dist b x = cevianDist k (dist b a) (dist b c) (dist a x) (dist x c),
    vertexAngle a b c = compAngle k (dist a b) (dist a c) (dist b c) ∧
      vertexAngle b a c = compAngle k (dist b a) (dist b c) (dist a c) ∧
      vertexAngle c a b = compAngle k (dist c a) (dist c b) (dist a b),
    ∃ f : fullTriangle a' b' c' → X, Isometry f ∧ IsGeodConvex (range f) ∧
      f ⟨a', left_mem_fullTriangle a' b' c'⟩ = a ∧ f ⟨b', apex_mem_fullTriangle a' b' c'⟩ = b ∧
      f ⟨c', right_mem_fullTriangle a' b' c'⟩ = c] := by
  have H := hU.rigidity_tfae_model ha hb hc hab hbc hac hp h₁ h₂ h₃
  tfae_have 1 ↔ 2 := H.out 1 2
  tfae_have 1 ↔ 3 := H.out 1 3
  tfae_have 1 → 4 := fun h => by
    obtain ⟨f, h1, -, h2⟩ := (H.out 1 5).1 h
    exact ⟨f, h1, h2⟩
  tfae_have 4 → 2 := by
    rintro ⟨f, hf, -, fa, fb, fc⟩
    -- the image of the midpoint of `a'` and `c'`
    have hd : √k * dist a' c' < π := by
      have h1 := mul_le_mul_of_nonneg_left (dist_triangle a b c) (sqrt_nonneg k)
      rw [dist_comm c a, mul_add] at hp
      rw [← h₃]
      linarith
    have hac' : 0 < dist a' c' := h₃ ▸ dist_pos.2 hac
    obtain ⟨x, hx, hx'⟩ := IsCATSpace.exists_between k hd (t := dist a' c' / 2) (by positivity)
      (by linarith)
    have hxc : dist x c' = dist a' c' / 2 := by linarith
    have hxm := mem_fullTriangle_of_between (b := b') hx
    have e1 : dist a (f ⟨x, hxm⟩) = dist a' x := by rw [← fa, hf.dist_eq]; rfl
    have e2 : dist (f ⟨x, hxm⟩) c = dist x c' := by rw [← fc, hf.dist_eq]; rfl
    have e3 : dist b (f ⟨x, hxm⟩) = dist b' x := by rw [← fb, hf.dist_eq]; rfl
    refine ⟨f ⟨x, hxm⟩, fun h => ?_, fun h => ?_, by rw [e1, e2, hx, h₃], ?_⟩
    · rw [h, dist_self] at e1
      linarith
    · rw [h, dist_self] at e2
      linarith
    · rw [e1, e2, e3, dist_comm b a, h₁, h₂, dist_comm a' b']
      exact cevianRigid_of_isCBBSpace (by rwa [← h₁, ← h₂, dist_comm c', ← h₃, dist_comm a c]) x hx
  tfae_finish

/-- **Proposition 9.1.19** (p. 314): for every `k` there is a model plane that contains a comparison
triangle for every triangle of perimeter less than `2π / √k`. -/
theorem proposition_9_1_19_model (k : ℝ) : ∃ (M : Type) (_ : MetricSpace M), IsCATSpace k M ∧
    IsCBBSpace k M ∧ ∀ {X : Type*} [MetricSpace X] (a b c : X),
      √k * (dist a b + dist b c + dist c a) < 2 * π →
      ∃ a' b' c' : M, dist a b = dist a' b' ∧ dist b c = dist b' c' ∧ dist a c = dist a' c' := by
  obtain ⟨M, i, h1, h2, h3⟩ := exists_modelPlane k
  exact ⟨M, i, h1, h2, fun a b c hp => h3.exists_triangle hp⟩

/-- **Proposition 9.1.19** (p. 314) for `k = 0`: if an angle of a triangle in a CAT(0) space is
equal to the angle of the comparison triangle, then the triangle is the boundary of a flat triangle,
that is, there is a map from the Euclidean plane to `X` that preserves the distances of the points
of the triangle `a'b'c'`. -/
theorem proposition_9_1_19_flat [IsCATZeroSpace X] (hab : a ≠ b)
    (h : vertexAngle a b c = compAngle 0 (dist a b) (dist a c) (dist b c)) :
    ∃ (a' b' c' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (∀ x ∈ convexHull ℝ {a', b', c'}, ∀ y ∈ convexHull ℝ {a', b', c'},
        dist (f x) (f y) = dist x y) ∧
      IsGeodConvex (f '' convexHull ℝ {a', b', c'}) ∧ f a' = a ∧ f b' = b ∧ f c' = c :=
  have := isCATSpace_zero_iff.2 ‹IsCATZeroSpace X›
  exists_flatTriangle hab h

/-- **Exercise 9.1.20** (p. 315), the inequalities: for a triangle `ABC` in a normal region of a
space of nonpositive curvature the sum of the angles is at most `π`,
`c² ≥ a² + b² - 2ab cos γ`, and `c ≤ b cos α + a cos β`. -/
theorem exercise_9_1_20 {A B C : X} (hU : IsNormalRegion 0 U) (hA : A ∈ U) (hB : B ∈ U)
    (hC : C ∈ U) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    vertexAngle A B C + vertexAngle B A C + vertexAngle C A B ≤ π ∧
    dist B C ^ 2 + dist A C ^ 2 - 2 * dist B C * dist A C * cos (vertexAngle C A B) ≤
      dist A B ^ 2 ∧
    dist A B ≤ dist A C * cos (vertexAngle A B C) + dist B C * cos (vertexAngle B A C) :=
  ⟨hU.angle_sum_le hA hB hC hAB hBC hAC, hU.law_of_cosines_le hA hB hC hAB hBC hAC,
    hU.side_le hA hB hC hAB hBC hAC⟩

/-- **Exercise 9.1.20** (p. 315), the equality: equality in one of the inequalities is equivalent to
the assertions of Proposition 9.1.19, here in the form (iii). -/
theorem exercise_9_1_20_equality {A B C : X} (hU : IsNormalRegion 0 U) (hA : A ∈ U) (hB : B ∈ U)
    (hC : C ∈ U) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) : List.TFAE [
    vertexAngle A B C + vertexAngle B A C + vertexAngle C A B = π,
    dist A B ^ 2 =
      dist B C ^ 2 + dist A C ^ 2 - 2 * dist B C * dist A C * cos (vertexAngle C A B),
    dist A B = dist A C * cos (vertexAngle A B C) + dist B C * cos (vertexAngle B A C),
    vertexAngle A B C = compAngle 0 (dist A B) (dist A C) (dist B C) ∧
      vertexAngle B A C = compAngle 0 (dist B A) (dist B C) (dist A C) ∧
      vertexAngle C A B = compAngle 0 (dist C A) (dist C B) (dist A B)] :=
  hU.angle_equality_tfae hA hB hC hAB hBC hAC

end MetricGeometry
