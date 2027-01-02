module

public import TopComb.Algebra.LineAdditiveFunctions
public import TopComb.Algebra.ResidueCharacteristic
public import TopComb.ConvexVolume.SimplexDeterminant
public import TopComb.Planar.BalancedPolygons
public import TopComb.Planar.TriangleDissections

/-!
# Dissections into triangles of equal area

A dissection of a set in the plane into triangles of equal area is an equidissection. If the set can
be dissected into balanced polygons, in particular if it is the region of a balanced simple polygon,
then the number of triangles in every equidissection is even. This is a conjecture of S. Stein,
proved by D. Krachun.

For the proof, let `A` be twice the area of the triangles. There is a discrete valuation ring `O`
with a uniformizer `π` and a residue field of characteristic `2` that contains, after scaling, the
coordinates of all vertices. Multiply the sides of each triangle by the sign of its signed area.
Then twice the signed area of every triangle is `± A = ± π ^ m * ε` with a unit `ε`. For every
direction the sum of the sides that are parallel to it is zero, by
`TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides`. So `TopComb.sum_residue_eq_zero`
shows that the sum of the residues of `± ε` over all triangles is zero, and the number of triangles
is zero in the residue field.

## Main results

* `TopComb.Planar.IsEquidissection`: dissections into triangles of equal area.
* `TopComb.Planar.volume_convexHull_triangle`: the area of a triangle is the absolute value of its
  signed area.
* `TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection`,
  `TopComb.Planar.IsEquidissection.even_card_of_isBalanced`: the number of triangles is even.

## References

* S. Stein, *A generalized conjecture about cutting a polygon into triangles of equal areas*,
  Discrete Comput. Geom. 24 (2000), 141–145.
* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
-/

@[expose] public section

open Set TauCeti MeasureTheory IsLocalRing

namespace TopComb.Planar

/-- **An equidissection of the set `P`**: a dissection into triangles of the same area. The area is
the Lebesgue measure. -/
structure IsEquidissection {ι : Type*} (P : Set (EuclideanSpace ℝ (Fin 2)))
    (T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop extends IsTriangleDissection P T where
  volume_eq (i j : ι) : volume (convexHull ℝ (range (T i))) = volume (convexHull ℝ (range (T j)))

/-- The coordinates of the Euclidean plane. -/
noncomputable def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem planeCoordinates_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoordinates x = (x 0, x 1) := rfl

/-- **The area of a triangle** is half of the absolute value of the determinant of two sides. -/
theorem volume_convexHull_triangle {q : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hq : AffineIndependent ℝ q) : volume (convexHull ℝ (range q)) =
      ENNReal.ofReal (|doubleArea fun j => planeCoordinates (q j)| / 2) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨q, hq⟩
  have h1 := factorial_mul_volume_simplex (EuclideanSpace.basisFun (Fin 2) ℝ) s
  have h2 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => s.points i.succ - s.points 0) = doubleArea fun j => planeCoordinates (q j) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, doubleArea, lineAdditivePlaneDet, s]
    ring
  rw [h2, s.volume_eq_volume_real_closedInterior (finrank_euclideanSpace_fin),
    ← Affine.Simplex.convexHull_eq_closedInterior] at h1
  have hfin : volume (convexHull ℝ (range q)) ≠ ⊤ :=
    ((finite_range q).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ← h1]
  congr 1
  rw [Nat.factorial_two, Nat.cast_ofNat]
  simp [s, measureReal_def]

variable {ι : Type*} [Fintype ι] {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)}
  {P : Set (EuclideanSpace ℝ (Fin 2))}

/-- A vector is parallel to `u` if and only if the determinant of the two vectors is zero. -/
theorem planeDet_eq_zero_iff_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E ≃ₗ[ℝ] ℝ × ℝ)
    {u v : E} (hu : u ≠ 0) : lineAdditivePlaneDet (L u) (L v) = 0 ↔ v ∈ Submodule.span ℝ {u} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    have h1 : (L u).1 * (L u).1 + (L u).2 * (L u).2 ≠ 0 := fun h0 =>
      (L.map_ne_zero_iff.2 hu) (Prod.ext
        (by rw [Prod.fst_zero]; nlinarith [mul_self_nonneg (L u).1, mul_self_nonneg (L u).2])
        (by rw [Prod.snd_zero]; nlinarith [mul_self_nonneg (L u).1, mul_self_nonneg (L u).2]))
    rw [lineAdditivePlaneDet] at h
    refine ⟨((L u).1 * (L v).1 + (L u).2 * (L v).2) / ((L u).1 * (L u).1 + (L u).2 * (L u).2),
      L.injective (Prod.ext ?_ ?_)⟩
    · rw [map_smul, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff h1]
      linear_combination (L u).2 * h
    · rw [map_smul, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff h1]
      linear_combination -(L u).1 * h
  · rintro ⟨r, rfl⟩
    rw [map_smul, lineAdditivePlaneDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    ring

/-- **Equidissections are even.** If a set in the plane has a dissection into balanced simple
polygons, then the number of triangles in every dissection into triangles of equal area is even. -/
theorem IsEquidissection.even_card_of_isPolygonDissection (hT : IsEquidissection P T) {κ : Type*}
    [Finite κ] {n : κ → ℕ} [∀ k, NeZero (n k)] {p : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin 2)}
    (hP : IsPolygonDissection P p) (hp : ∀ k, IsBalanced (p k)) : Even (Fintype.card ι) := by
  classical
  have := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Fintype.card_eq_zero]
    exact Even.zero
  let L := planeCoordinates
  let D (i : ι) : ℝ := doubleArea fun j => L (T i j)
  let side (x : ι × Fin 3) : ℝ × ℝ := L (T x.1 (x.2 + 1)) - L (T x.1 x.2)
  have hD (i : ι) : D i ≠ 0 :=
    doubleArea_ne_zero ((hT.affineIndependent i).map'
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ).toAffineMap L.injective)
  have habs (i : ι) : |D i| = |D i₀| := by
    have h := hT.volume_eq i i₀
    rw [volume_convexHull_triangle (hT.affineIndependent i),
      volume_convexHull_triangle (hT.affineIndependent i₀),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    exact (div_left_inj₀ two_ne_zero).1 h
  -- the sums of parallel sides
  have hline {u : ℝ × ℝ} (hu : u ≠ 0) : ∑ x with lineAdditivePlaneDet u (side x) = 0,
      (SignType.sign (D x.1) : ℤ) • side x = 0 := by
    obtain ⟨c, -, h⟩ := hT.exists_sum_parallel_sides hP L hu
    simp only [map_sub] at h
    refine h.trans (Finset.sum_eq_zero fun k _ => ?_)
    have hu' : L.symm u ≠ 0 := L.symm.map_ne_zero_iff.2 hu
    have h1 := congrArg L (hp k _ hu')
    rw [map_zero, map_sum] at h1
    refine (congrArg (c k • ·) ?_).trans (smul_zero (c k))
    refine Eq.trans ?_ h1
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => (map_sub L _ _).symm
    rw [← planeDet_eq_zero_iff_mem_span L.toLinearEquiv hu']
    simp
  -- the coordinates in a discrete valuation ring
  let S : Set ℝ := insert |D i₀| ((range fun x : ι × Fin 3 => (L (T x.1 x.2)).1) ∪
    range fun x : ι × Fin 3 => (L (T x.1 x.2)).2)
  obtain ⟨O, _, _, _, f, hf, h2, d, hd, hfd⟩ := exists_discreteValuationRing Nat.prime_two
    (S := S) (((finite_range _).union (finite_range _)).insert _)
  rw [Nat.cast_ofNat] at h2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  choose c₁ hc₁ using fun x : ι × Fin 3 => hfd _ (.inr (.inl ⟨x, rfl⟩))
  choose c₂ hc₂ using fun x : ι × Fin 3 => hfd _ (.inr (.inr ⟨x, rfl⟩))
  obtain ⟨A, hA⟩ := hfd _ (.inl rfl)
  let F : O × O →+ ℝ × ℝ := f.toAddMonoidHom.prodMap f.toAddMonoidHom
  have hF : Function.Injective F := hf.prodMap hf
  have hdet (a b : O × O) : f (lineAdditivePlaneDet a b) = lineAdditivePlaneDet (F a) (F b) := by
    simp [lineAdditivePlaneDet, F]
  let c (x : ι × Fin 3) : O × O := (c₁ x, c₂ x)
  have hc (x : ι × Fin 3) : F (c x) = f d • L (T x.1 x.2) := Prod.ext (hc₁ x) (hc₂ x)
  let v (i : ι) (j : Fin 3) : O × O := (SignType.sign (D i) : ℤ) • (c (i, j + 1) - c (i, j))
  have hv (x : ι × Fin 3) : F (v x.1 x.2) = f d • (SignType.sign (D x.1) : ℤ) • side x := by
    rw [map_zsmul, map_sub, hc, hc, ← smul_sub, smul_comm]
  have hfd0 : f d ≠ 0 := (map_ne_zero_iff f hf).2 hd
  -- the determinants
  have hA0 : d * A ≠ 0 := fun h => by
    have h1 := congrArg f h
    rw [map_mul, hA, map_zero] at h1
    exact mul_ne_zero hfd0 (mul_ne_zero hfd0 (abs_ne_zero.2 (hD i₀))) h1
  obtain ⟨m, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hA0 hπ
  have hsum := sum_residue_eq_zero hπ h2 (v := v) (m := m)
    (t := fun i => (SignType.sign (D i) : ℤ) * (ε : O)) (fun i => ?_) (fun i => ?_) fun u hu => ?_
  · -- the residues of `1` and `-1` are equal
    have h3 (i : ι) : residue O ((SignType.sign (D i) : ℤ) * (ε : O)) = residue O ε := by
      rcases lt_or_gt_of_ne (hD i) with h | h
      · rw [sign_neg h, SignType.coe_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul, map_neg]
        rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
      · rw [sign_pos h, SignType.coe_one, Int.cast_one, one_mul]
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h4 : (Fintype.card ι : ResidueField O) = 0 :=
      (mul_eq_zero.1 hsum).resolve_right ((residue_ne_zero_iff_isUnit _).2 ε.isUnit)
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hodd
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one] at h4
    exact one_ne_zero h4
  · have h3 : ∑ j, c (i, j + 1) = ∑ j, c (i, j) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun j => c (i, j)
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, h3, sub_self, smul_zero]
  · refine hf ?_
    have h5 : ((SignType.sign (D i) : ℤ) : ℝ) * ((SignType.sign (D i) : ℤ) : ℝ) = 1 := by
      have h6 : ∀ s : SignType, s ≠ 0 → (s * s : ℤ) = 1 := by decide
      exact_mod_cast h6 _ (sign_ne_zero.2 (hD i))
    have h7 : lineAdditivePlaneDet (side (i, 0)) (side (i, 1)) = D i := rfl
    have h8 : D i = ((SignType.sign (D i) : ℤ) : ℝ) * |D i₀| := by
      rw [← habs]
      rcases lt_or_gt_of_ne (hD i) with h | h
      · rw [sign_neg h, abs_of_neg h]
        simp
      · rw [sign_pos h, abs_of_pos h]
        simp
    have h9 : f (π ^ m * ((SignType.sign (D i) : ℤ) * (ε : O))) =
        ((SignType.sign (D i) : ℤ) : ℝ) * (f d * (f d * |D i₀|)) := by
      rw [mul_left_comm, map_mul, map_intCast, mul_comm (π ^ m), ← hε, map_mul, hA]
    rw [h9, hdet, hv (i, 0), hv (i, 1)]
    have h10 : lineAdditivePlaneDet (f d • (SignType.sign (D i) : ℤ) • side (i, 0))
        (f d • (SignType.sign (D i) : ℤ) • side (i, 1)) = f d * f d *
          (((SignType.sign (D i) : ℤ) : ℝ) * ((SignType.sign (D i) : ℤ) : ℝ)) *
            lineAdditivePlaneDet (side (i, 0)) (side (i, 1)) := by
      simp only [lineAdditivePlaneDet, ← Int.cast_smul_eq_zsmul ℝ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h10, h5, h7]
    linear_combination f d * f d * h8
  · refine hF ?_
    have hFu : F u ≠ 0 := (map_ne_zero_iff F hF).2 hu
    rw [map_sum, map_zero]
    refine Eq.trans ?_ ((congrArg (f d • ·) (hline hFu)).trans (smul_zero _))
    rw [Finset.smul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun x _ => hv x
    rw [← map_eq_zero_iff f hf, hdet, hv]
    have hs : ((SignType.sign (D x.1) : ℤ) : ℝ) ≠ 0 := by
      have h6 : ∀ s : SignType, s ≠ 0 → (s : ℤ) ≠ 0 := by decide
      exact_mod_cast h6 _ (sign_ne_zero.2 (hD x.1))
    have h10 : lineAdditivePlaneDet (F u) (f d • (SignType.sign (D x.1) : ℤ) • side x) =
        (f d * ((SignType.sign (D x.1) : ℤ) : ℝ)) * lineAdditivePlaneDet (F u) (side x) := by
      simp only [lineAdditivePlaneDet, ← Int.cast_smul_eq_zsmul ℝ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h10, mul_eq_zero, or_iff_right (mul_ne_zero hfd0 hs)]

/-- **Equidissections of balanced polygons are even** (conjectured by S. Stein, proved by
D. Krachun): if the region of a balanced simple polygon is dissected into triangles of equal area,
then the number of triangles is even. -/
theorem IsEquidissection.even_card_of_isBalanced {n : ℕ} [NeZero n]
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : IsSimplePolygon p) (hb : IsBalanced p)
    (hT : IsEquidissection (filledHull (polygon p)) T) : Even (Fintype.card ι) :=
  hT.even_card_of_isPolygonDissection hp.isPolygonDissection fun _ => hb

end TopComb.Planar
