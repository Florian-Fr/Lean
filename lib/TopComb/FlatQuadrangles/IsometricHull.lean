module

public import TopComb.FlatQuadrangles.Hull
public import TopComb.NormalBalls.ModelTriangles
public import TopComb.NormalBalls.VertexAngle

/-!
# Two flat triangles that form a flat quadrangle

Let `a`, `b`, `c`, `d` be points of an inner product space `V` such that the segments `[a, c]` and
`[b, d]` meet, and let `f` be a map from `V` to a CAT(0) space that preserves the distances in the
triangle `a b c` and in the triangle `a c d`. If `f` also preserves the distance of `b` and `d`,
then it preserves all distances in the convex hull of the four points (`dist_eq_of_mem_quadrangle`).

The map does not increase distances, because a segment from one triangle to the other crosses the
common side. The equality is propagated by the CAT(0) inequality: if `y` is between `u` and `v`,
the distances of `u`, `y`, `v` and that of `p` and `y` are preserved, and `f` does not increase the
distances from `p` to `u` and `v`, then these are preserved as well
(`dist_eq_and_dist_eq_of_between`).
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls

namespace TopComb.FlatQuadrangles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type*} [MetricSpace X]
  {a b c d x p q : V}

/-- The formula of Stewart in an inner product space. -/
theorem dist_sq_add_smul (p u v : V) (s t : ℝ) (hst : s + t = 1) :
    dist p (s • u + t • v) ^ 2 = s * dist p u ^ 2 + t * dist p v ^ 2 - t * s * dist u v ^ 2 := by
  obtain rfl : s = 1 - t := by linarith
  have e1 : p - ((1 - t) • u + t • v) = (1 - t) • (p - u) + t • (p - v) := by module
  have e2 : u - v = (p - v) - (p - u) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, e2]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

variable [IsCATZeroSpace X]

/-- **Equality in the CAT(0) inequality for a point between two others.** Let `y` be a point of the
segment `[u, v]` in an inner product space that is different from `u` and `v`. Suppose that points
`U`, `W`, `Y` of a CAT(0) space have the distances of `u`, `v`, `y`, that `P` and `Y` have the
distance of `p` and `y`, and that the distances from `P` to `U` and `W` are at most those from `p`
to `u` and `v`. Then they are equal. -/
theorem dist_eq_and_dist_eq_of_between {u v y : V} {P U W Y : X} (hy : y ∈ segment ℝ u v)
    (hyu : y ≠ u) (hyv : y ≠ v) (h1 : dist U Y = dist u y) (h2 : dist Y W = dist y v)
    (h3 : dist U W = dist u v) (h4 : dist P Y = dist p y) (h5 : dist P U ≤ dist p u)
    (h6 : dist P W ≤ dist p v) : dist P U = dist p u ∧ dist P W = dist p v := by
  have hd : dist u y + dist y v = dist u v := dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 hy)
  have hyu' := dist_pos.2 hyu.symm
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  have hs0 : 0 < s := hs.lt_of_ne fun h => hyv (by
    rw [← h, zero_add] at hst
    rw [← h, hst]; simp)
  have ht0 : 0 < t := ht.lt_of_ne fun h => hyu (by
    rw [← h, add_zero] at hst
    rw [← h, hst]; simp)
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
  -- `Y` is the point with parameter `t` between `U` and `W`
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment U W
  have huy : dist u (s • u + t • v) = t * dist u v := by
    refine (pow_left_inj₀ dist_nonneg (mul_nonneg ht dist_nonneg) two_ne_zero).1 ?_
    rw [dist_sq_add_smul u u v s t hst, dist_self]
    linear_combination -t * dist u v ^ 2 * hst
  have hY : γ t = Y := IsCATSpace.eq_of_between (κ := 0) (by simp [Real.pi_pos])
    (hγ.dist_add_dist ht1) (by rw [h1, h2, h3, hd])
    (by rw [hγ.dist_source_apply ht1, h1, h3, huy])
  have h7 := hγ.dist_sq_le P ht1
  rw [hY, h4, h3, dist_sq_add_smul p u v s t hst] at h7
  have h8 := pow_le_pow_left₀ dist_nonneg h5 2
  have h9 := pow_le_pow_left₀ dist_nonneg h6 2
  obtain rfl : s = 1 - t := by linarith
  have h10 := mul_le_mul_of_nonneg_left h8 hs
  have h11 := mul_le_mul_of_nonneg_left h9 ht
  constructor
  · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    exact mul_left_cancel₀ hs0.ne' (by linarith)
  · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    exact mul_left_cancel₀ ht0.ne' (by linarith)

omit [IsCATZeroSpace X] in
/-- A map that preserves the distances in the triangles `a b c` and `a c d` does not increase the
distances between points of the two triangles, if the diagonals of the quadrangle meet. -/
theorem dist_le_of_mem_triangles {f : V → X} (h1 : x ∈ segment ℝ a c) (h2 : x ∈ segment ℝ b d)
    (hf : ∀ p ∈ convexHull ℝ {a, b, c}, ∀ q ∈ convexHull ℝ {a, b, c}, dist (f p) (f q) = dist p q)
    (hf' : ∀ p ∈ convexHull ℝ {a, c, d}, ∀ q ∈ convexHull ℝ {a, c, d}, dist (f p) (f q) = dist p q)
    (hp : p ∈ convexHull ℝ {a, b, c}) (hq : q ∈ convexHull ℝ {a, c, d}) :
    dist (f p) (f q) ≤ dist p q := by
  obtain ⟨y, hy, hy'⟩ := exists_mem_segment_diagonal h1 h2 hp hq
  have h3 : y ∈ convexHull ℝ {a, b, c} := segment_subset_convexHull (by simp) (by simp) hy
  have h4 : y ∈ convexHull ℝ {a, c, d} := segment_subset_convexHull (by simp) (by simp) hy
  have h5 : dist p y + dist y q = dist p q := dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 hy')
  have h6 := dist_triangle (f p) (f y) (f q)
  rwa [hf p hp y h3, hf' y h4 q hq, h5] at h6

/-- **Two flat triangles that form a flat quadrangle.** Let `a`, `b`, `c`, `d` be points of an inner
product space such that the diagonals `[a, c]` and `[b, d]` meet. If a map to a CAT(0) space
preserves the distances in the triangles `a b c` and `a c d` and the distance of `b` and `d`, then
it preserves all distances in the convex hull of the four points. -/
theorem dist_eq_of_mem_quadrangle {f : V → X} (h1 : x ∈ segment ℝ a c) (h2 : x ∈ segment ℝ b d)
    (hf : ∀ p ∈ convexHull ℝ {a, b, c}, ∀ q ∈ convexHull ℝ {a, b, c}, dist (f p) (f q) = dist p q)
    (hf' : ∀ p ∈ convexHull ℝ {a, c, d}, ∀ q ∈ convexHull ℝ {a, c, d}, dist (f p) (f q) = dist p q)
    (hbd : dist (f b) (f d) = dist b d) (hp : p ∈ convexHull ℝ {a, b, c, d})
    (hq : q ∈ convexHull ℝ {a, b, c, d}) : dist (f p) (f q) = dist p q := by
  have hac : segment ℝ a c ⊆ convexHull ℝ {a, b, c} := segment_subset_convexHull (by simp) (by simp)
  have hac' : segment ℝ a c ⊆ convexHull ℝ {a, c, d} :=
    segment_subset_convexHull (by simp) (by simp)
  have hb : b ∈ convexHull ℝ {a, b, c} := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ convexHull ℝ {a, c, d} := subset_convexHull ℝ _ (by simp)
  rw [convexHull_quadrangle h1 h2] at hp hq
  -- If `b` or `d` is on the diagonal `[a, c]`, then one of the triangles contains the other.
  by_cases hbac : b ∈ segment ℝ a c
  · have hsub : convexHull ℝ {a, b, c} ⊆ convexHull ℝ {a, c, d} := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro y (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hac' hbac
      · exact subset_convexHull ℝ _ (by simp)
    exact hf' p (hp.elim (@hsub _) id) q (hq.elim (@hsub _) id)
  by_cases hdac : d ∈ segment ℝ a c
  · have hsub : convexHull ℝ {a, c, d} ⊆ convexHull ℝ {a, b, c} := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro y (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hac hdac
    exact hf p (hp.elim id (@hsub _)) q (hq.elim id (@hsub _))
  -- the distances between `b` and the points of the triangle `a c d`
  have key {q : V} (hq : q ∈ convexHull ℝ {a, c, d}) : dist (f q) (f b) = dist q b := by
    refine (dist_eq_and_dist_eq_of_between h2 (fun h => hbac (h ▸ h1)) (fun h => hdac (h ▸ h1))
      (hf b hb x (hac h1)) (hf' x (hac' h1) d hd) hbd (hf' q hq x (hac' h1)) ?_
      (hf' q hq d hd).le).1
    rw [dist_comm, dist_comm q]
    exact dist_le_of_mem_triangles h1 h2 hf hf' hb hq
  -- the distances between the points of the two triangles
  have key2 {p q : V} (hp : p ∈ convexHull ℝ {a, b, c}) (hq : q ∈ convexHull ℝ {a, c, d}) :
      dist (f p) (f q) = dist p q := by
    obtain ⟨y, hy, hy'⟩ := exists_mem_segment_diagonal h1 h2 hb hq
    by_cases hyq : y = q
    · exact hf p hp q (hyq ▸ hac hy)
    · refine (dist_eq_and_dist_eq_of_between hy' (fun h => hbac (h ▸ hy)) hyq (hf b hb y (hac hy))
        (hf' y (hac' hy) q hq) ?_ (hf p hp y (hac hy)) (hf p hp b hb).le
        (dist_le_of_mem_triangles h1 h2 hf hf' hp hq)).2
      rw [dist_comm, dist_comm b]
      exact key hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hf p hp q hq
  · exact key2 hp hq
  · rw [dist_comm, dist_comm p]
    exact key2 hq hp
  · exact hf' p hp q hq

/-- The image of a convex set of an inner product space under a map to a CAT(0) space that preserves
the distances in this set is geodesically convex. -/
theorem isGeodConvex_image {f : V → X} {C : Set V} (hC : Convex ℝ C)
    (hf : ∀ p ∈ C, ∀ q ∈ C, dist (f p) (f q) = dist p q) : IsGeodConvex (f '' C) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ m hm
  obtain ⟨y, hy, h1, h2⟩ : ∃ y ∈ segment ℝ p q, dist p y = dist (f p) m ∧
      dist p y + dist y q = dist p q := by
    rw [hf p hp q hq] at hm
    have h1 : dist (f p) m ≤ dist p q := by linarith [dist_nonneg (x := m) (y := f q)]
    obtain ⟨y, h2, h3⟩ := IsCATSpace.exists_between 0 (x := p) (y := q) (by simp [Real.pi_pos])
      dist_nonneg h1
    exact ⟨y, mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 h2), h3, h2⟩
  have hyC := hC.segment_subset hp hq hy
  refine ⟨y, hyC, IsCATSpace.eq_of_between (κ := 0) (by simp [Real.pi_pos]) ?_ hm ?_⟩
  · rw [hf p hp y hyC, hf y hyC q hq, hf p hp q hq, h2]
  · rw [hf p hp y hyC, h1]

end TopComb.FlatQuadrangles
