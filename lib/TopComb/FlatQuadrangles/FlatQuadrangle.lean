module

public import TopComb.FlatQuadrangles.AngleSum
public import TopComb.FlatQuadrangles.IsometricHull
public import TopComb.FlatQuadrangles.PlaneQuadrangle
public import TopComb.NormalBalls.ModelPlanes

/-!
# Quadrangles with angle sum `2π` are flat

Let `a`, `b`, `c`, `d` be points of a CAT(0) space, consecutive ones different, and suppose that the
sum of the angles of the quadrangle with these vertices is at least `2π`. Then the sum is equal to
`2π`, and the quadrangle is the boundary of a geodesically convex set that is isometric to a convex
quadrangle in the Euclidean plane (`exists_flatQuadrangle`). The angles are those of the plane
quadrangle. `IsNormalRegion.exists_flatQuadrangle` is the same statement for normal regions of
curvature at most `0`, for instance for small balls in spaces of nonpositive curvature.

The proof: the triangles `a b c` and `a d c` are flat by the case of equality in the sum of the
angles of a triangle. The two flat triangles are placed on the two sides of `[a, c]` in the plane.
The inequality of cosines at `a` shows that the distance of `b` and `d` is the one in the plane, and
`dist_eq_of_mem_quadrangle` gives the other distances.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Lemma 9.2.30.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.NormalBalls

namespace TopComb.FlatQuadrangles

variable {X : Type*} [MetricSpace X] {a b c d : X}

private theorem perimeter_zero (x y z : X) :
    √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
  rw [sqrt_zero, zero_mul]
  positivity

/-- In an inner product space `vertexAngle a b c` is the angle at `a` of the triangle `a b c`. -/
theorem vertexAngle_eq_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) : vertexAngle a b c = EuclideanGeometry.angle b a c :=
  (IsCATSpace.vertexAngle_eq_of_cevianRigid hab hac (perimeter_zero a b c)
    (cevianRigid_of_isCBBSpace (perimeter_zero a b c))).trans (compAngle_zero_eq_angle hab hac)

/-- **Flat triangles over a given plane triangle.** If an angle of a triangle `a b c` in a CAT(0)
space is equal to the comparison angle, and `a' b' c'` is a triangle in an inner product space with
the same sides, then there is a map that preserves the distances in the triangle `a' b' c'` and
takes its vertices to `a`, `b`, `c`. -/
theorem exists_map_of_vertexAngle_eq [IsCATZeroSpace X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hab : a ≠ b) {a' b' c' : V}
    (h₁ : dist a b = dist a' b') (h₂ : dist b c = dist b' c') (h₃ : dist a c = dist a' c')
    (h : vertexAngle a b c = compAngle 0 (dist a b) (dist a c) (dist b c)) :
    ∃ f : V → X, (∀ p ∈ convexHull ℝ {a', b', c'}, ∀ q ∈ convexHull ℝ {a', b', c'},
      dist (f p) (f q) = dist p q) ∧ f a' = a ∧ f b' = b ∧ f c' = c := by
  classical
  obtain ⟨f, hf, -, fa, fb, fc⟩ :=
    IsCATSpace.exists_isometry_fullTriangle hab (perimeter_zero a b c) h₁ h₂ h₃ h
  refine ⟨fun x => if hx : x ∈ fullTriangle a' b' c' then f ⟨x, hx⟩ else a, ?_, ?_, ?_, ?_⟩
  · rw [← fullTriangle_eq_convexHull]
    intro x hx y hy
    simp only [hx, hy, dite_true]
    exact hf.dist_eq _ _
  · simp only [left_mem_fullTriangle, dite_true, fa]
  · simp only [apex_mem_fullTriangle, dite_true, fb]
  · simp only [right_mem_fullTriangle, dite_true, fc]

/-- Two maps that preserve the distances in the triangles `a b c` and `a c d` and agree at `a` and
`c` can be combined to one map if the diagonals of the quadrangle meet. -/
private theorem exists_common_map [IsCATZeroSpace X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c d x : V} (h1 : x ∈ segment ℝ a c) (h2 : x ∈ segment ℝ b d)
    {f g : V → X} (hf : ∀ p ∈ convexHull ℝ {a, b, c}, ∀ q ∈ convexHull ℝ {a, b, c},
      dist (f p) (f q) = dist p q)
    (hg : ∀ p ∈ convexHull ℝ {a, c, d}, ∀ q ∈ convexHull ℝ {a, c, d}, dist (g p) (g q) = dist p q)
    (ha : f a = g a) (hc : f c = g c) :
    ∃ F : V → X, (∀ p ∈ convexHull ℝ {a, b, c}, F p = f p) ∧
      ∀ p ∈ convexHull ℝ {a, c, d}, F p = g p := by
  classical
  refine ⟨fun p => if p ∈ convexHull ℝ {a, b, c} then f p else g p, fun p hp => ite_eq_left hp,
    fun p hp => ?_⟩
  by_cases hp' : p ∈ convexHull ℝ {a, b, c}
  · refine (ite_eq_left hp').trans ?_
    obtain ⟨y, hy, hy'⟩ := exists_mem_segment_diagonal h1 h2 hp' hp
    rw [segment_same, mem_singleton_iff] at hy'
    subst hy'
    have hd : dist a y + dist y c = dist a c := dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 hy)
    have a1 : a ∈ convexHull ℝ {a, b, c} := subset_convexHull ℝ _ (by simp)
    have a2 : a ∈ convexHull ℝ {a, c, d} := subset_convexHull ℝ _ (by simp)
    have c1 : c ∈ convexHull ℝ {a, b, c} := subset_convexHull ℝ _ (by simp)
    have c2 : c ∈ convexHull ℝ {a, c, d} := subset_convexHull ℝ _ (by simp)
    refine IsCATSpace.eq_of_between (κ := 0) (x := f a) (y := f c) (by simp [Real.pi_pos]) ?_ ?_ ?_
    · rw [hf a a1 y hp', hf y hp' c c1, hf a a1 c c1, hd]
    · rw [ha, hc, hg a a2 y hp, hg y hp c c2, hg a a2 c c2, hd]
    · rw [hf a a1 y hp', ha, hg a a2 y hp]
  · exact ite_eq_right hp'

/-- The inequality of cosines at the vertex `a`, also for `b = d`. -/
private theorem law_of_cosines_vertex_le [IsCATZeroSpace X] (hab : a ≠ b) (had : a ≠ d) :
    dist a b ^ 2 + dist a d ^ 2 - 2 * dist a b * dist a d * cos (vertexAngle a b d) ≤
      dist b d ^ 2 := by
  have hU : IsNormalRegion 0 (univ : Set X) := isNormalRegion_univ le_rfl
  by_cases hbd : b = d
  · subst hbd
    rw [hU.vertexAngle_self (mem_univ _) (mem_univ _) hab, dist_self, cos_zero]
    exact le_of_eq (by ring)
  · have := hU.law_of_cosines_le (mem_univ b) (mem_univ d) (mem_univ a) hbd had.symm hab.symm
    rw [dist_comm d a, dist_comm b a] at this
    linarith

/-- The main part of `exists_flatQuadrangle`, without the statement on the angles. -/
private theorem exists_flatQuadrangle_aux [IsCATZeroSpace X] (hab : a ≠ b) (hbc : b ≠ c)
    (hcd : c ≠ d) (hda : d ≠ a)
    (h : 2 * π ≤ vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c) :
    ∃ (a' b' c' d' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (segment ℝ a' c' ∩ segment ℝ b' d').Nonempty ∧
      (∀ p ∈ convexHull ℝ {a', b', c', d'}, ∀ q ∈ convexHull ℝ {a', b', c', d'},
        dist (f p) (f q) = dist p q) ∧ f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d := by
  have hU : IsNormalRegion 0 (univ : Set X) := isNormalRegion_univ le_rfl
  have mem (x : X) : x ∈ (univ : Set X) := mem_univ x
  have h0 := law_of_cosines_vertex_le hab hda.symm
  by_cases hac : a = c
  · -- the vertices `a` and `c` coincide: `a` is between `b` and `d`
    subst hac
    rw [hU.vertexAngle_self (mem b) (mem a) hbc, hU.vertexAngle_self (mem d) (mem a) hda] at h
    have h1 : vertexAngle a b d = π :=
      le_antisymm (hU.vertexAngle_mem_Icc (mem a) (mem b) (mem d) hab hda.symm).2 (by linarith)
    have h2 : vertexAngle a b d = compAngle 0 (dist a b) (dist a d) (dist b d) :=
      le_antisymm (hU.vertexAngle_le (mem a) (mem b) (mem d) hab hda.symm (perimeter_zero a b d))
        ((compAngle_le_pi _ _ _ _).trans_eq h1.symm)
    obtain ⟨a', b', d', f, hf, -, fa, fb, fd⟩ := exists_flatTriangle hab h2
    have a1 : a' ∈ convexHull ℝ {a', b', d'} := subset_convexHull ℝ _ (by simp)
    have b1 : b' ∈ convexHull ℝ {a', b', d'} := subset_convexHull ℝ _ (by simp)
    have d1 : d' ∈ convexHull ℝ {a', b', d'} := subset_convexHull ℝ _ (by simp)
    have e : ({a', b', a', d'} : Set (EuclideanSpace ℝ (Fin 2))) = {a', b', d'} := by
      ext y
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    refine ⟨a', b', a', d', f, ⟨a', left_mem_segment ℝ _ _, ?_⟩, by rwa [e], fa, fb, fa, fd⟩
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, ← hf b' b1 a' a1, ← hf a' a1 d' d1,
      ← hf b' b1 d' d1, fa, fb, fd]
    refine le_antisymm ?_ (dist_triangle _ _ _)
    refine (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
    rw [h1, cos_pi] at h0
    rw [dist_comm b a]
    linarith
  · obtain ⟨h1, h2, ⟨h3, -, h4⟩, h5, -, h6⟩ := hU.angle_eq_of_angle_sum_quadrangle (mem a) (mem b)
      (mem c) (mem d) hab hbc hcd hda hac h
    have p0 := dist_pos.2 hab
    have r0 := dist_pos.2 hbc
    have q0 := dist_pos.2 hda.symm
    have s0 := dist_pos.2 hcd.symm
    have L0 := dist_pos.2 hac
    have hT (x y z : X) : IsModelTriangle 0 (dist x y) (dist x z) (dist y z) := by
      have := (isModelTriangle_dist (perimeter_zero y x z)).rotate
      rwa [dist_comm z y, dist_comm z x, dist_comm y x] at this
    have h4' : vertexAngle c a b = compAngle 0 (dist b c) (dist a c) (dist a b) := by
      rw [h4, compAngle_comm, dist_comm c b, dist_comm c a]
    have h6' : vertexAngle c a d = compAngle 0 (dist d c) (dist a c) (dist a d) := by
      rw [h6, compAngle_comm, dist_comm c d, dist_comm c a]
    obtain ⟨a', b', c', d', x, hx, hx', ab, bc, ac, ad, cd, bd⟩ := exists_planeQuadrangle p0 r0 q0
      s0 L0 (hT a b c) (hT a d c)
      (by rw [← h3, ← h5, ← h1]
          exact (hU.vertexAngle_mem_Icc (mem a) (mem b) (mem d) hab hda.symm).2)
      (by rw [← h4', ← h6', ← h2]
          exact (hU.vertexAngle_mem_Icc (mem c) (mem b) (mem d) hbc.symm hcd).2)
    obtain ⟨f, hf, fa, fb, fc⟩ := exists_map_of_vertexAngle_eq hab ab.symm bc.symm ac.symm h3
    obtain ⟨g, hg, ga, gd, gc⟩ := exists_map_of_vertexAngle_eq hda.symm ad.symm
      (cd.symm.trans (dist_comm _ _)) ac.symm h5
    rw [pair_comm d' c'] at hg
    obtain ⟨F, hF, hG⟩ := exists_common_map hx hx' hf hg (fa.trans ga.symm) (fc.trans gc.symm)
    have Fa : F a' = a := (hF a' (subset_convexHull ℝ _ (by simp))).trans fa
    have Fb : F b' = b := (hF b' (subset_convexHull ℝ _ (by simp))).trans fb
    have Fc : F c' = c := (hF c' (subset_convexHull ℝ _ (by simp))).trans fc
    have Fd : F d' = d := (hG d' (subset_convexHull ℝ _ (by simp))).trans gd
    have hf' : ∀ p ∈ convexHull ℝ {a', b', c'}, ∀ q ∈ convexHull ℝ {a', b', c'},
        dist (F p) (F q) = dist p q := fun p hp q hq => by rw [hF p hp, hF q hq, hf p hp q hq]
    have hg' : ∀ p ∈ convexHull ℝ {a', c', d'}, ∀ q ∈ convexHull ℝ {a', c', d'},
        dist (F p) (F q) = dist p q := fun p hp q hq => by rw [hG p hp, hG q hq, hg p hp q hq]
    refine ⟨a', b', c', d', F, ⟨x, hx, hx'⟩, fun p hp q hq =>
      dist_eq_of_mem_quadrangle hx hx' hf' hg' ?_ hp hq, Fa, Fb, Fc, Fd⟩
    refine le_antisymm (dist_le_of_mem_triangles hx hx' hf' hg' (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))) ?_
    refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [bd, Fb, Fd, ← h3, ← h5, ← h1]
    exact h0

/-- **Quadrangles with angle sum `2π` are flat** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 9.2.30). Let `a`, `b`, `c`, `d` be points of a CAT(0) space,
consecutive ones different, such that the sum of the angles of the quadrangle `a b c d` is at least
`2π`. Then this sum is equal to `2π`, and there are points `a'`, `b'`, `c'`, `d'` of the Euclidean
plane and a map `f` from the plane such that

* the diagonals `[a', c']` and `[b', d']` meet;
* `f` preserves the distances in the convex hull of the four points, and the image of this set is
  geodesically convex;
* `f` takes the four points to `a`, `b`, `c`, `d`, and the angles of the quadrangle `a b c d` are
  those of the plane quadrangle. -/
theorem exists_flatQuadrangle [IsCATZeroSpace X] (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hda : d ≠ a)
    (h : 2 * π ≤ vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c = 2 * π ∧
    ∃ (a' b' c' d' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (segment ℝ a' c' ∩ segment ℝ b' d').Nonempty ∧
      (∀ p ∈ convexHull ℝ {a', b', c', d'}, ∀ q ∈ convexHull ℝ {a', b', c', d'},
        dist (f p) (f q) = dist p q) ∧
      IsGeodConvex (f '' convexHull ℝ {a', b', c', d'}) ∧
      (f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d) ∧
      vertexAngle a b d = EuclideanGeometry.angle b' a' d' ∧
      vertexAngle b a c = EuclideanGeometry.angle a' b' c' ∧
      vertexAngle c b d = EuclideanGeometry.angle b' c' d' ∧
      vertexAngle d a c = EuclideanGeometry.angle a' d' c' := by
  have hU : IsNormalRegion 0 (univ : Set X) := isNormalRegion_univ le_rfl
  refine ⟨le_antisymm (hU.angle_sum_quadrangle_le (mem_univ a) (mem_univ b) (mem_univ c)
    (mem_univ d) hab hbc hcd hda) h, ?_⟩
  obtain ⟨a', b', c', d', f, hx, hf, fa, fb, fc, fd⟩ :=
    exists_flatQuadrangle_aux hab hbc hcd hda h
  refine ⟨a', b', c', d', f, hx, hf, isGeodConvex_image (convex_convexHull ℝ _) hf,
    ⟨fa, fb, fc, fd⟩, ?_⟩
  -- each angle is at most the angle of the plane quadrangle
  have key {x y z : X} {x' y' z' : EuclideanSpace ℝ (Fin 2)} (hx' : x' ∈ ({a', b', c', d'} : Set _))
      (hy' : y' ∈ ({a', b', c', d'} : Set _)) (hz' : z' ∈ ({a', b', c', d'} : Set _))
      (hx : f x' = x) (hy : f y' = y) (hz : f z' = z) (hxy : x ≠ y) (hxz : x ≠ z) :
      vertexAngle x y z ≤ EuclideanGeometry.angle y' x' z' := by
    refine (hU.vertexAngle_le (mem_univ x) (mem_univ y) (mem_univ z) hxy hxz
      (perimeter_zero x y z)).trans_eq ?_
    have e {u v : X} {u' v' : EuclideanSpace ℝ (Fin 2)} (hu' : u' ∈ ({a', b', c', d'} : Set _))
        (hv' : v' ∈ ({a', b', c', d'} : Set _)) (hu : f u' = u) (hv : f v' = v) :
        dist u v = dist u' v' := by
      rw [← hu, ← hv, hf u' (subset_convexHull ℝ _ hu') v' (subset_convexHull ℝ _ hv')]
    rw [e hx' hy' hx hy, e hx' hz' hx hz, e hy' hz' hy hz]
    exact compAngle_zero_eq_angle (fun h => hxy (by rw [← hx, h, hy]))
      fun h => hxz (by rw [← hx, h, hz])
  have ab : a' ≠ b' := fun h => hab (by rw [← fa, h, fb])
  have bc : b' ≠ c' := fun h => hbc (by rw [← fb, h, fc])
  have cd : c' ≠ d' := fun h => hcd (by rw [← fc, h, fd])
  have da : d' ≠ a' := fun h => hda (by rw [← fd, h, fa])
  have h1 := key (by simp) (by simp) (by simp) fa fb fd hab hda.symm
  have h2 := key (by simp) (by simp) (by simp) fb fa fc hab.symm hbc
  have h3 := key (by simp) (by simp) (by simp) fc fb fd hbc.symm hcd
  have h4 := key (by simp) (by simp) (by simp) fd fa fc hda hcd.symm
  -- the sum of the angles of the plane quadrangle is at most `2π`
  have h5 := (isNormalRegion_univ (κ := 0) (X := EuclideanSpace ℝ (Fin 2))
    le_rfl).angle_sum_quadrangle_le (mem_univ a') (mem_univ b') (mem_univ c') (mem_univ d') ab bc cd
    da
  rw [vertexAngle_eq_angle ab da.symm, vertexAngle_eq_angle ab.symm bc,
    vertexAngle_eq_angle bc.symm cd, vertexAngle_eq_angle da cd.symm] at h5
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Quadrangles with angle sum `2π` in normal regions of curvature at most `0`** are flat. This is
`exists_flatQuadrangle` for a quadrangle in a geodesically convex set `U` in which the triangle
comparison with the Euclidean plane holds, for example a small ball in a space of nonpositive
curvature. -/
theorem _root_.TopComb.NormalBalls.IsNormalRegion.exists_flatQuadrangle {U : Set X}
    (hU : IsNormalRegion 0 U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hab : a ≠ b)
    (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (h : 2 * π ≤ vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c) :
    vertexAngle a b d + vertexAngle b a c + vertexAngle c b d + vertexAngle d a c = 2 * π ∧
    ∃ (a' b' c' d' : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → X),
      (segment ℝ a' c' ∩ segment ℝ b' d').Nonempty ∧
      (∀ p ∈ convexHull ℝ {a', b', c', d'}, ∀ q ∈ convexHull ℝ {a', b', c', d'},
        dist (f p) (f q) = dist p q) ∧
      f '' convexHull ℝ {a', b', c', d'} ⊆ U ∧
      IsGeodConvex (f '' convexHull ℝ {a', b', c', d'}) ∧
      (f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d) ∧
      vertexAngle a b d = EuclideanGeometry.angle b' a' d' ∧
      vertexAngle b a c = EuclideanGeometry.angle a' b' c' ∧
      vertexAngle c b d = EuclideanGeometry.angle b' c' d' ∧
      vertexAngle d a c = EuclideanGeometry.angle a' d' c' := by
  have := hU.isCATSpace
  have : IsCATZeroSpace U := isCATSpace_zero_iff.1 this
  lift a to U using ha
  lift b to U using hb
  lift c to U using hc
  lift d to U using hd
  have ab : a ≠ b := fun h => hab (congrArg _ h)
  have bc : b ≠ c := fun h => hbc (congrArg _ h)
  have cd : c ≠ d := fun h => hcd (congrArg _ h)
  have da : d ≠ a := fun h => hda (congrArg _ h)
  rw [hU.vertexAngle_coe ab da.symm, hU.vertexAngle_coe ab.symm bc, hU.vertexAngle_coe bc.symm cd,
    hU.vertexAngle_coe da cd.symm] at h ⊢
  obtain ⟨h1, a', b', c', d', f, hx, hf, hconv, ⟨fa, fb, fc, fd⟩, h2⟩ :=
    TopComb.FlatQuadrangles.exists_flatQuadrangle ab bc cd da h
  refine ⟨h1, a', b', c', d', fun p => f p, hx, hf, ?_, ?_, ⟨congrArg _ fa, congrArg _ fb,
    congrArg _ fc, congrArg _ fd⟩, h2⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (f p).2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ m hm
    obtain ⟨r, hr, hr'⟩ := hconv (mem_image_of_mem f hp) (mem_image_of_mem f hq)
      (m := ⟨m, hU.isGeodConvex (f p).2 (f q).2 hm⟩) hm
    exact ⟨r, hr, congrArg _ hr'⟩

end TopComb.FlatQuadrangles
