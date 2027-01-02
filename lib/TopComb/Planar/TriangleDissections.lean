module

public import TopComb.Planar.CrossingSums
public import TopComb.Planar.SimplePolygonIndex
public import TopComb.Planar.TrianglePositions

/-!
# Parallel sides in dissections into triangles

Let a set in the plane, for example the region of a simple polygon, be dissected into simple
polygons and also into triangles. The triangles need not meet along whole sides. The sides of the
polygons and of the triangles are vectors, where all boundaries are oriented in the same way. Then
for every direction the sum of the sides of the triangles that are parallel to this direction is the
sum of the sides of the polygons that are parallel to this direction. So the former is zero if the
latter is zero.

For the proof let the direction be horizontal. The sum of the crossing indices of the polygons is
the sum of the crossing indices of the triangles at all points that are not on the sides, and then
the statement is `TopComb.Planar.sum_fst_sub_eq_zero`.

## Main results

* `TopComb.Planar.IsTriangleDissection`: dissections of a set into triangles.
* `TopComb.Planar.IsPolygonDissection`: dissections of a set into simple polygons.
* `TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides`: sums of parallel sides.
-/

@[expose] public section

open Set TauCeti

namespace TopComb.Planar

/-- **A dissection of the set `P` into triangles**: the triangles with the vertices `T i 0`,
`T i 1`, `T i 2` are not degenerate, their union is `P`, and their interiors are disjoint. The
triangles need not meet along whole sides. -/
structure IsTriangleDissection {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E)
    (T : ι → Fin 3 → E) : Prop where
  affineIndependent (i : ι) : AffineIndependent ℝ (T i)
  iUnion_convexHull : ⋃ i, convexHull ℝ (range (T i)) = P
  disjoint_interior : Pairwise fun i j =>
    Disjoint (interior (convexHull ℝ (range (T i)))) (interior (convexHull ℝ (range (T j))))

/-- The signed area of a triangle that is not degenerate is not zero. -/
theorem doubleArea_ne_zero {q : Fin 3 → ℝ × ℝ} (h : AffineIndependent ℝ q) : doubleArea q ≠ 0 := by
  intro hD
  let z : ℝ × ℝ := (q 0).1 - ((q 1).2 - (q 0).2) |> fun x => (x, (q 0).2 + ((q 1).1 - (q 0).1))
  have h1 := sum_edgeSide q z
  have h2 := sum_edgeSide_smul q z
  have h3 := (affineIndependent_iff.1 h) Finset.univ
    ![edgeSide q 1 z, edgeSide q 2 z, edgeSide q 0 z]
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      linarith)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      rw [hD] at h1
      rw [← h2]
      simp only [smul_sub]
      rw [sub_add_sub_comm, sub_add_sub_comm, ← add_smul, ← add_smul, h1, zero_smul, sub_zero]
      abel) 2 (Finset.mem_univ _)
  have h4 : ((q 1).1 - (q 0).1) * ((q 1).1 - (q 0).1) + ((q 1).2 - (q 0).2) * ((q 1).2 - (q 0).2) =
      0 := by
    rw [← h3]
    simp only [edgeSide, lineAdditivePlaneDet, z, Matrix.cons_val, Fin.isValue, zero_add, Prod.fst_sub,
      Prod.snd_sub]
    ring
  have h5 : q 1 = q 0 := by
    ext
    · nlinarith [mul_self_nonneg ((q 1).1 - (q 0).1), mul_self_nonneg ((q 1).2 - (q 0).2)]
    · nlinarith [mul_self_nonneg ((q 1).1 - (q 0).1), mul_self_nonneg ((q 1).2 - (q 0).2)]
  exact absurd (h.injective h5) (by decide)

/-- **A dissection of the set `P` into simple polygons**: the union of the regions of the polygons
is `P`, and their interiors are disjoint. The region of a polygon is the polygon with the bounded
component of its complement. -/
structure IsPolygonDissection {κ : Type*} {n : κ → ℕ} [∀ k, NeZero (n k)]
    (P : Set (EuclideanSpace ℝ (Fin 2))) (p : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  isSimplePolygon (k : κ) : IsSimplePolygon (p k)
  iUnion_filledHull : ⋃ k, filledHull (polygon (p k)) = P
  disjoint_interior : Pairwise fun k l =>
    Disjoint (interior (filledHull (polygon (p k)))) (interior (filledHull (polygon (p l))))

/-- The region of a simple polygon is dissected into this polygon. -/
theorem IsSimplePolygon.isPolygonDissection {n : ℕ} [NeZero n]
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : IsSimplePolygon p) :
    IsPolygonDissection (κ := Unit) (n := fun _ => n) (filledHull (polygon p)) fun _ => p where
  isSimplePolygon _ := hp
  iUnion_filledHull := iUnion_const _
  disjoint_interior _ _ h := absurd (Subsingleton.elim _ _) h

section Coordinates

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} [∀ k, NeZero (n k)] {ι : Type*} [Fintype ι]
  {P : Set (EuclideanSpace ℝ (Fin 2))} {p : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin 2)}
  {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)}

/-- In linear coordinates, the sum of the crossing indices of the polygons of a dissection, with the
correct signs, is `1` at the points of the set and `0` at the other points. -/
theorem IsPolygonDissection.exists_sum_crossingIndex (hP : IsPolygonDissection P p)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) : ∃ c : κ → ℤ, (∀ k, |c k| = 1) ∧
      ∀ z, (∀ k, z ∉ polygon (p k)) →
        (z ∈ P → ∑ k, c k * crossingIndex (fun i => L (p k i)) (L z) = 1) ∧
        (z ∉ P → ∑ k, c k * crossingIndex (fun i => L (p k i)) (L z) = 0) := by
  choose c hc h using fun k => (hP.isSimplePolygon k).exists_crossingIndex_eq L
  refine ⟨c, hc, fun z hz => ⟨fun hin => ?_, fun hout => Finset.sum_eq_zero fun k _ => ?_⟩⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hP.iUnion_filledHull ▸ hin)
    have hint {l : κ} (hl : z ∈ filledHull (polygon (p l))) :
        z ∈ interior (filledHull (polygon (p l))) :=
      interior_maximal sdiff_subset (isClosed_polygon (p l)).isOpen_filledHull_sdiff ⟨hl, hz l⟩
    rw [Finset.sum_eq_single k]
    · rw [(h k z (hz k)).1 hk, ← abs_mul_abs_self, hc, mul_one]
    · intro l _ hl
      rw [(h l z (hz l)).2 fun hlz =>
        disjoint_left.1 (hP.disjoint_interior hl) (hint hlz) (hint hk), mul_zero]
    · exact fun h => absurd (Finset.mem_univ k) h
  · rw [(h k z (hz k)).2 fun hk => hout (hP.iUnion_filledHull ▸ mem_iUnion.2 ⟨k, hk⟩), mul_zero]

/-- In linear coordinates, the sum of the crossing indices of the triangles of a dissection, each
multiplied by the sign of the triangle, is `1` at the points of the set and `0` at the other
points. -/
theorem IsTriangleDissection.sum_crossingIndex (hT : IsTriangleDissection P T)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ i, z ∉ polygon (T i)) :
    (z ∈ P → ∑ i, SignType.sign (doubleArea fun j => L (T i j)) *
      crossingIndex (fun j => L (T i j)) (L z) = 1) ∧
    (z ∉ P → ∑ i, SignType.sign (doubleArea fun j => L (T i j)) *
      crossingIndex (fun j => L (T i j)) (L z) = 0) := by
  have hD (i : ι) : doubleArea (fun j => L (T i j)) ≠ 0 :=
    doubleArea_ne_zero ((hT.affineIndependent i).map'
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ).toAffineMap L.injective)
  have hull (i : ι) :
      convexHull ℝ (range fun j => L (T i j)) = L '' convexHull ℝ (range (T i)) := by
    have h1 := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ).image_convexHull (range (T i))
    rw [← range_comp] at h1
    exact h1.symm
  have hpoly (i : ι) : L z ∉ polygon fun j => L (T i j) := by
    rw [polygon_map, L.injective.mem_set_image]
    exact hz i
  constructor
  · intro hin
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hT.iUnion_convexHull ▸ hin)
    have hint {k : ι} (hk : z ∈ convexHull ℝ (range (T k))) :
        z ∈ interior (convexHull ℝ (range (T k))) := by
      have h1 := mem_interior_convexHull_of_notMem_polygon (hD k) (hpoly k)
        (hull k ▸ mem_image_of_mem L hk)
      rwa [hull, ← L.coe_toHomeomorph, ← L.toHomeomorph.image_interior,
        L.toHomeomorph.injective.mem_set_image] at h1
    rw [Finset.sum_eq_single i]
    · rw [crossingIndex_triangle_of_mem (hD i) (hpoly i) (hull i ▸ mem_image_of_mem L hi)]
      have h2 : ∀ s : SignType, s ≠ 0 → (s * s : ℤ) = 1 := by decide
      exact h2 _ (sign_ne_zero.2 (hD i))
    · intro k _ hk
      rw [crossingIndex_triangle_of_notMem (hpoly k), mul_zero]
      rw [hull, L.injective.mem_set_image]
      exact fun hkz => disjoint_left.1 (hT.disjoint_interior hk) (hint hkz) (hint hi)
    · exact fun h => absurd (Finset.mem_univ i) h
  · refine fun hout => Finset.sum_eq_zero fun i _ => ?_
    rw [crossingIndex_triangle_of_notMem (hpoly i), mul_zero]
    rw [hull, L.injective.mem_set_image]
    exact fun hi => hout (hT.iUnion_convexHull ▸ mem_iUnion.2 ⟨i, hi⟩)

/-- The sums of the horizontal sides in a dissection, in linear coordinates. -/
theorem IsTriangleDissection.exists_sum_horizontal_sides (hP : IsPolygonDissection P p)
    (hT : IsTriangleDissection P T) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) :
    ∃ c : κ → ℤ, (∀ k, |c k| = 1) ∧
      ∑ x : ι × Fin 3 with (L (T x.1 (x.2 + 1) - T x.1 x.2)).2 = 0,
        (SignType.sign (doubleArea fun j => L (T x.1 j)) : ℤ) • L (T x.1 (x.2 + 1) - T x.1 x.2) =
      ∑ k, c k • ∑ i with (L (p k (i + 1) - p k i)).2 = 0, L (p k (i + 1) - p k i) := by
  classical
  obtain ⟨c, hc, h⟩ := hP.exists_sum_crossingIndex L
  refine ⟨c, hc, ?_⟩
  let s (i : ι) : ℤ := SignType.sign (doubleArea fun j => L (T i j))
  let a : (Σ k, Fin (n k)) ⊕ ι × Fin 3 → ℝ × ℝ :=
    Sum.elim (fun x => L (p x.1 x.2)) fun x => L (T x.1 x.2)
  let b : (Σ k, Fin (n k)) ⊕ ι × Fin 3 → ℝ × ℝ :=
    Sum.elim (fun x => L (p x.1 (x.2 + 1))) fun x => L (T x.1 (x.2 + 1))
  let e : (Σ k, Fin (n k)) ⊕ ι × Fin 3 → ℤ := Sum.elim (fun x => -c x.1) fun x => s x.1
  have h1 := sum_fst_sub_eq_zero (a := a) (b := b) (c := e) fun z hz => by
    obtain ⟨z, rfl⟩ := L.surjective z
    have hseg (u v : EuclideanSpace ℝ (Fin 2)) :
        segment ℝ (L u) (L v) = L '' segment ℝ u v :=
      (image_segment ℝ (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ).toAffineMap u v).symm
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
    have hzp (k : κ) : z ∉ polygon (p k) := fun hzp => by
      obtain ⟨i, hi⟩ := mem_polygon.1 hzp
      exact hz (.inl ⟨k, i⟩) (hseg _ _ ▸ mem_image_of_mem L hi)
    have hzT (i : ι) : z ∉ polygon (T i) := fun hzi => by
      obtain ⟨j, hj⟩ := mem_polygon.1 hzi
      exact hz (.inr (i, j)) (hseg _ _ ▸ mem_image_of_mem L hj)
    have h2 : ∑ k, c k * crossingIndex (fun i => L (p k i)) (L z) =
        ∑ i, SignType.sign (doubleArea fun j => L (T i j)) *
          crossingIndex (fun j => L (T i j)) (L z) := by
      by_cases hzP : z ∈ P
      · rw [(h z hzp).1 hzP, (hT.sum_crossingIndex L hzT).1 hzP]
      · rw [(h z hzp).2 hzP, (hT.sum_crossingIndex L hzT).2 hzP]
    simp only [crossingIndex, Finset.mul_sum] at h2
    simp only [a, b, e, s, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, h2]
    exact neg_add_cancel _
  -- the sum of all sides is zero
  have h2 : ∑ x, (e x : ℝ) * ((b x).1 - (a x).1) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
    simp only [a, b, e, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    rw [Finset.sum_eq_zero fun k _ => by rw [sum_sub_eq_zero fun i => (L (p k i)).1, mul_zero],
      zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      rw [sum_sub_eq_zero fun j => (L (T i j)).1, mul_zero]
  have h3 : ∑ x with (b x - a x).2 = 0, e x • (b x - a x) = 0 := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_zero]
      refine Eq.trans ?_ h2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun x => (b x - a x).2 = 0]
      rw [show Finset.univ.filter (fun x => ¬ (b x - a x).2 = 0) =
        Finset.univ.filter fun x => (a x).2 ≠ (b x).2 from Finset.filter_congr fun x _ => by
          rw [Prod.snd_sub, sub_eq_zero, eq_comm], h1, add_zero]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Prod.smul_fst, Prod.fst_sub, zsmul_eq_mul]
    · rw [Prod.snd_sum, Prod.snd_zero]
      exact Finset.sum_eq_zero fun x hx => by
        rw [Prod.smul_snd, (Finset.mem_filter.1 hx).2, smul_zero]
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, ← Finset.sum_filter] at h3
  simp only [a, b, e, s, Sum.elim_inl, Sum.elim_inr, neg_smul, ← map_sub, ← Finset.sum_filter,
    Finset.sum_neg_distrib, ← Finset.smul_sum] at h3
  exact (neg_add_eq_zero.1 h3).symm

/-- The linear map `z ↦ (⟨u, z⟩, det (u, z))` for a vector `u ≠ 0`. It maps the vectors that are
parallel to `u` to horizontal vectors. -/
noncomputable def directionCoordinates (u : ℝ × ℝ) (hu : u ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  have h : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h => hu (Prod.ext
    (by rw [Prod.fst_zero]; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
    (by rw [Prod.snd_zero]; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := (u.1 * z.1 + u.2 * z.2, lineAdditivePlaneDet u z)
      map_add' x y := by
        ext <;> simp only [lineAdditivePlaneDet, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' r x := by
        ext <;> simp only [lineAdditivePlaneDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply] <;> ring
      invFun z := ((u.1 * z.1 - u.2 * z.2) / (u.1 ^ 2 + u.2 ^ 2),
        (u.2 * z.1 + u.1 * z.2) / (u.1 ^ 2 + u.2 ^ 2))
      left_inv z := by
        ext <;> simp only [lineAdditivePlaneDet] <;> field_simp <;> ring
      right_inv z := by
        ext <;> simp only [lineAdditivePlaneDet] <;> field_simp <;> ring }

theorem directionCoordinates_apply (u : ℝ × ℝ) (hu : u ≠ 0) (z : ℝ × ℝ) :
    directionCoordinates u hu z = (u.1 * z.1 + u.2 * z.2, lineAdditivePlaneDet u z) := rfl

/-- The coordinates of a direction do not change the signs of triangles. -/
theorem sign_doubleArea_directionCoordinates (u : ℝ × ℝ) (hu : u ≠ 0) (q : Fin 3 → ℝ × ℝ) :
    SignType.sign (doubleArea fun j => directionCoordinates u hu (q j)) =
      SignType.sign (doubleArea q) := by
  have h : doubleArea (fun j => directionCoordinates u hu (q j)) =
      (u.1 * u.1 + u.2 * u.2) * doubleArea q := by
    simp only [doubleArea, directionCoordinates_apply, lineAdditivePlaneDet, Prod.fst_sub, Prod.snd_sub]
    ring
  have h1 : 0 < u.1 * u.1 + u.2 * u.2 := by
    refine lt_of_le_of_ne (by nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]) fun h => hu ?_
    exact Prod.ext
      (by rw [Prod.fst_zero]; nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2])
      (by rw [Prod.snd_zero]; nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2])
  rw [h, sign_mul, sign_pos h1, one_mul]

/-- **Sums of parallel sides in dissections.** Let a set be dissected into the triangles `T i`, and
also into the simple polygons `p k`. In linear coordinates, multiply the sides of each triangle by
the sign of the triangle. Then for every vector `u ≠ 0` the sum of all sides of the triangles that
are parallel to `u` is, up to the signs for the polygons, the sum of all sides of the polygons that
are parallel to `u`. -/
theorem IsTriangleDissection.exists_sum_parallel_sides (hP : IsPolygonDissection P p)
    (hT : IsTriangleDissection P T) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) {u : ℝ × ℝ}
    (hu : u ≠ 0) : ∃ c : κ → ℤ, (∀ k, |c k| = 1) ∧
      ∑ x : ι × Fin 3 with lineAdditivePlaneDet u (L (T x.1 (x.2 + 1) - T x.1 x.2)) = 0,
        (SignType.sign (doubleArea fun j => L (T x.1 j)) : ℤ) • L (T x.1 (x.2 + 1) - T x.1 x.2) =
      ∑ k, c k • ∑ i with lineAdditivePlaneDet u (L (p k (i + 1) - p k i)) = 0, L (p k (i + 1) - p k i) := by
  obtain ⟨c, hc, h⟩ := hT.exists_sum_horizontal_sides hP (L.trans (directionCoordinates u hu))
  refine ⟨c, hc, (directionCoordinates u hu).injective ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, sign_doubleArea_directionCoordinates] at h
  simp only [map_sum, map_zsmul]
  exact h

end Coordinates

end TopComb.Planar
