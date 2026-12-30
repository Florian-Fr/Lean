module

public import TopComb.PolytopeSections.HyperplaneSimplexIntegrals
public import TopComb.PolytopeSections.Projections
public import TopComb.Polytopes.BottomVertexTriangulations
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Integrals of polynomials over the projections of a polytope

Let `P` be a polytope with interior points in `ℝ^d`, `u` a unit vector and `π_u` the orthogonal
projection to the hyperplane `uᗮ`. The integral over `π_u(P)` is taken with respect to the Hausdorff
measure `μHE[d - 1]`, which is normalized to be the Lebesgue measure on hyperplanes.

The facets of `P` with an outer normal vector `n` with `⟪n, u⟫ > 0` are the *upper facets*. The
projection `π_u` is injective on their union and maps it onto `π_u(P)`. A triangulation of the upper
facets with vertices of `P` therefore gives a triangulation of `π_u(P)`. The volume of the image of
a simplex in the facet with the normal vector `n` is a multiple of `⟪n, u⟫`.

* `TopComb.PolytopeSections.exists_mem_upperFacet`,
  `TopComb.PolytopeSections.eq_of_mem_upperFacet`: the projection of the upper facets.
* `TopComb.PolytopeSections.exists_simplices_integral_projection`: the integral over `π_u(P)` as a
  sum over simplices that depend only on the set of upper facets.
* `TopComb.PolytopeSections.exists_polynomial_integral_projection`: **for all directions `u` with
  the same upper facets the integral of a polynomial `f` over `π_u(P)` is given by one polynomial in
  the coordinates of `u`, of degree at most `2 deg f + 1`**.
* `TopComb.PolytopeSections.exists_polynomial_integral_projection_of_isPreconnected`: the statement
  for the chambers of the central arrangement of the polar polytope.
* `TopComb.PolytopeSections.exists_vector_volume_projection`: **the volume of `π_u(P)` is linear in
  `u`** for all directions with the same upper facets.

The directions may be orthogonal to normal vectors of facets.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 2.18 and Remark 2.19.
-/

@[expose] public section

open Set Convex TopComb.Polytopes InnerProductSpace MeasureTheory Measure
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### The upper facets -/

section UpperFacets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P F F' : Set E}
  {n n' u x y : E}

theorem sub_eq_inner_smul (h : hyperplaneProj u x = hyperplaneProj u y) :
    x - y = ⟪u, x - y⟫ • u := by
  rw [hyperplaneProj_apply, hyperplaneProj_apply] at h
  rw [inner_sub_right, sub_smul, sub_eq_sub_iff_sub_eq_sub]
  exact h

/-- **The projection is injective on the union of the upper facets.** -/
theorem eq_of_mem_upperFacet (hn : IsFacetNormal P F n) (hn' : IsFacetNormal P F' n')
    (h : 0 < ⟪n, u⟫) (h' : 0 < ⟪n', u⟫) (hx : x ∈ F) (hy : y ∈ F')
    (hxy : hyperplaneProj u x = hyperplaneProj u y) : x = y := by
  have key {F : Set E} {n x y : E} (hn : IsFacetNormal P F n) (h : 0 < ⟪n, u⟫) (hx : x ∈ F)
      (hy : y ∈ P) (hxy : hyperplaneProj u y = hyperplaneProj u x) : ⟪u, y - x⟫ ≤ 0 := by
    have h1 : ⟪n, y - x⟫ ≤ 0 := by
      rw [hn.2] at hx
      rw [inner_sub_right, sub_nonpos]
      exact hx.2 y hy
    rw [sub_eq_inner_smul hxy, real_inner_smul_right] at h1
    exact nonpos_of_mul_nonpos_left h1 h
  have h1 := key hn h hx (hn'.1.1.subset hy) hxy.symm
  have h2 := key hn' h' hy (hn.1.1.subset hx) hxy
  have h3 : ⟪u, x - y⟫ = 0 := by
    refine le_antisymm h2 ?_
    rw [← neg_sub, inner_neg_right]
    exact neg_nonneg.2 h1
  rw [← sub_eq_zero, sub_eq_inner_smul hxy, h3, zero_smul]

variable [FiniteDimensional ℝ E]

/-- **The projections of the upper facets cover the projection of `P`.** -/
theorem exists_mem_upperFacet (hP : IsPolytope P) (hint : (interior P).Nonempty) (hu : ‖u‖ = 1)
    (hx : x ∈ P) : ∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u⟫ ∧
      ∃ y ∈ F, hyperplaneProj u y = hyperplaneProj u x := by
  obtain ⟨a, c, ha, hF, hPa⟩ := exists_facetNormals hP hint
  have hfin : Finite {F // IsFacet P F} := finite_facets hP
  have hcont : Continuous (hyperplaneProj u) := (hyperplaneProj u).continuous_of_finiteDimensional
  -- the highest point of `P` with the same image
  obtain ⟨y, ⟨hyP, hyx⟩, hmax⟩ := (hP.isCompact.inter_right
    ((isClosed_singleton (x := hyperplaneProj u x)).preimage hcont)).exists_isMaxOn ⟨x, hx, rfl⟩
      (f := fun z => ⟪u, z⟫) (by fun_prop)
  have hyx : hyperplaneProj u y = hyperplaneProj u x := hyx
  by_contra! hcon
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ F, ⟪a F, y + t • u⟫ ≤ c F := by
    refine Filter.eventually_all.2 fun F => ?_
    have h1 : ⟪a F, y⟫ ≤ c F := by
      rw [hPa] at hyP
      exact hyP F
    by_cases h0 : ⟪a F, u⟫ ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      rw [inner_add_right, real_inner_smul_right]
      nlinarith
    · have h2 : ⟪a F, y⟫ < c F := by
        refine h1.lt_of_ne fun h3 => hcon F.1 (a F) (ha F) (not_le.1 h0) y ?_ hyx
        rw [hF F]
        exact ⟨hyP, h3⟩
      have h3 : Continuous fun t : ℝ => ⟪a F, y + t • u⟫ := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_smul, add_zero] at h4
      exact (h4.eventually_lt_const h2).mono fun t ht => ht.le
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have h5 : y + t • u ∈ P ∩ hyperplaneProj u ⁻¹' {hyperplaneProj u x} := by
    refine ⟨by rw [hPa]; exact ht, ?_⟩
    rw [mem_preimage, map_add, map_smul, hyperplaneProj_self hu, smul_zero, add_zero]
    exact hyx
  have h6 : ⟪u, y + t • u⟫ ≤ ⟪u, y⟫ := hmax h5
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h6
  linarith

end UpperFacets

/-! ### The determinant of the image of a simplex -/

section Det

variable {d : ℕ} [NeZero d] {w : Fin d → EuclideanSpace ℝ (Fin d)}
  {n u u' : EuclideanSpace ℝ (Fin d)} {c : ℝ}

/-- The projection adds multiples of the row `u` to the other rows of the matrix. -/
theorem det_simplexMatrix_hyperplaneProj (w : Fin d → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    (simplexMatrix (fun i => hyperplaneProj u (w i)) u).det = (simplexMatrix w u).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i = 0 then 0 else -⟪u, w i - w 0⟫) 0 (by simp) fun i j => ?_
  by_cases hi : i = 0
  · simp [simplexMatrix_apply, hi]
  · simp only [simplexMatrix_apply, hi, ite_false, ite_true, hyperplaneProj_apply, inner_sub_right,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- If all points `w i` lie in a hyperplane with the normal vector `n ≠ 0`, then the determinant is
the linear form `⟪n, u⟫` in `u`, up to a constant factor. -/
theorem det_simplexMatrix_eq_mul (hn : n ≠ 0) (hw : ∀ i, ⟪n, w i⟫ = c)
    (u : EuclideanSpace ℝ (Fin d)) :
    (simplexMatrix w u).det = ⟪n, u⟫ * ((simplexMatrix w n).det / ⟪n, n⟫) := by
  have hnn : ⟪n, n⟫ ≠ 0 := (real_inner_self_pos.2 hn).ne'
  have hup (v : EuclideanSpace ℝ (Fin d)) :
      simplexMatrix w v = (simplexMatrix w n).updateRow 0 v.ofLp := by
    ext i j
    by_cases hi : i = 0
    · simp [simplexMatrix_apply, hi]
    · simp [simplexMatrix_apply, hi]
  set s := ⟪n, u⟫ / ⟪n, n⟫ with hs
  -- the component of `u` orthogonal to `n` contributes zero
  have h0 : (simplexMatrix w (u - s • n)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨n.ofLp, fun h => hn (by ext i; simp [h]), ?_⟩
    ext i
    have hin (x : EuclideanSpace ℝ (Fin d)) : ∑ j, x j * n j = ⟪n, x⟫ := by
      simp [PiLp.inner_apply]
    by_cases hi : i = 0
    · have h1 : ⟪n, u - s • n⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, hs, div_mul_cancel₀ _ hnn, sub_self]
      rw [← hin] at h1
      simpa [Matrix.mulVec, dotProduct, simplexMatrix_apply, hi] using h1
    · have h1 : ⟪n, w i - w 0⟫ = 0 := by rw [inner_sub_right, hw, hw, sub_self]
      rw [← hin] at h1
      simpa [Matrix.mulVec, dotProduct, simplexMatrix_apply, hi] using h1
  have h1 : u.ofLp = (u - s • n).ofLp + s • n.ofLp := by simp
  rw [hup u, h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← hup, ← hup, h0, zero_add,
    hs]
  ring

theorem abs_det_simplexMatrix_hyperplaneProj (hn : n ≠ 0) (hw : ∀ i, ⟪n, w i⟫ = c)
    (hu : 0 < ⟪n, u⟫) : |(simplexMatrix (fun i => hyperplaneProj u (w i)) u).det| =
      ⟪(|(simplexMatrix w n).det| / ⟪n, n⟫) • n, u⟫ := by
  rw [det_simplexMatrix_hyperplaneProj, det_simplexMatrix_eq_mul hn hw, abs_mul, abs_div,
    abs_of_pos hu, abs_of_pos (real_inner_self_pos.2 hn), real_inner_smul_left, mul_comm]

end Det

/-! ### The images of the simplices -/

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P F F' : Set E}
  {n n' u : E} {m : ℕ}

theorem image_convexHull_range {ι : Type*} (u : E) (w : ι → E) :
    hyperplaneProj u '' convexHull ℝ (range w) =
      convexHull ℝ (range fun i => hyperplaneProj u (w i)) := by
  rw [LinearMap.image_convexHull, ← range_comp]
  rfl

variable [FiniteDimensional ℝ E] {r : E → ℕ} {w w' : Fin (m + 1) → E}

omit [FiniteDimensional ℝ E] in
private theorem convexHull_range_subset (hP : IsPolytope P) (hF : IsFace P F)
    (hw : IsBottomVertexSimplex r m F w) : convexHull ℝ (range w) ⊆ F :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact hw.mem_self i) (hP.of_isFace hF).convex

/-- Two different simplices in the triangulations of the upper facets have images that intersect in
a null set. -/
private theorem measure_image_inter_image_eq_zero [MeasurableSpace E] [BorelSpace E]
    (hP : IsPolytope P) (hub : HasUniqueBottoms r P) (hn : IsFacetNormal P F n)
    (hn' : IsFacetNormal P F' n') (h : 0 < ⟪n, u⟫) (h' : 0 < ⟪n', u⟫)
    (hw : IsBottomVertexSimplex r m F w) (hw' : IsBottomVertexSimplex r m F' w') (hne : w ≠ w') :
    μHE[m] (convexHull ℝ (range fun i => hyperplaneProj u (w i)) ∩
      convexHull ℝ (range fun i => hyperplaneProj u (w' i))) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ∉ range w' := by
    by_contra! hcon
    refine hne (hw.eq_of_range_eq hub hP hn.1.1 hn'.1.1 hw' (eq_of_subset_of_ncard_le
      (range_subset_iff.2 hcon) ?_ (finite_range _)))
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective hw.affineIndependent.injective,
      Nat.card_range_of_injective hw'.affineIndependent.injective]
  refine measure_mono_null ?_ (euclideanHausdorffMeasure_convexHull_range_eq_zero (k := m)
    (κ := {j // j ≠ i}) (by simp) fun j => hyperplaneProj u (w j))
  rw [← image_convexHull_range, ← image_convexHull_range]
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
  have hxy : y = x := eq_of_mem_upperFacet hn' hn h' h (convexHull_range_subset hP hn'.1.1 hw' hy)
    (convexHull_range_subset hP hn.1.1 hw hx) hyx
  have h1 : x ∈ convexHull ℝ (range w ∩ range w') := by
    rw [← hw.convexHull_inter hub hP hn.1.1 hn'.1.1 hw']
    exact ⟨hx, hxy ▸ hy⟩
  have h2 : hyperplaneProj u x ∈ hyperplaneProj u '' convexHull ℝ (range w ∩ range w') :=
    mem_image_of_mem _ h1
  rw [LinearMap.image_convexHull] at h2
  refine convexHull_mono ?_ h2
  rintro _ ⟨_, ⟨⟨j, rfl⟩, hj⟩, rfl⟩
  exact ⟨⟨j, fun h => hi (h ▸ hj)⟩, rfl⟩

end Simplices

/-! ### The integral over a projection -/

/-- The integral over a projection is the sum of the integrals over the images of the simplices in
the triangulations of the upper facets. -/
private theorem integral_projection_eq_sum {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1))} {r : EuclideanSpace ℝ (Fin (m + 1)) → ℕ}
    {T : Finset (Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (hu : ‖u‖ = 1) (hub : HasUniqueBottoms r P)
    (hT : ∀ w, w ∈ T ↔ ∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u⟫ ∧ IsBottomVertexSimplex r m F w)
    (f : MvPolynomial (Fin (m + 1)) ℝ) :
    ∫ x in hyperplaneProj u '' P, MvPolynomial.eval x.ofLp f ∂μHE[m] =
      ∑ w ∈ T, ∫ x in convexHull ℝ (range fun i => hyperplaneProj u (w i)),
        MvPolynomial.eval x.ofLp f ∂μHE[m] := by
  -- the images of the simplices cover the projection
  have hcover : hyperplaneProj u '' P =
      ⋃ w : T, convexHull ℝ (range fun i => hyperplaneProj u (w.1 i)) := by
    refine Subset.antisymm ?_ (iUnion_subset fun w => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨F, n, hn, h0, y, hy, hyx⟩ := exists_mem_upperFacet hP hint hu hx
      have hdim : affineDim F = m := by
        have h1 := hn.1.2.2.2
        rw [affineDim_eq_finrank hint, finrank_euclideanSpace_fin] at h1
        omega
      obtain ⟨w, hw, hyw⟩ := exists_isBottomVertexSimplex r (hP.of_isFace hn.1.1) hdim hy
      refine mem_iUnion.2 ⟨⟨w, (hT w).2 ⟨F, n, hn, h0, hw⟩⟩, ?_⟩
      rw [← image_convexHull_range, ← hyx]
      exact mem_image_of_mem _ hyw
    · rw [← image_convexHull_range]
      obtain ⟨F, n, hn, -, hw⟩ := (hT w.1).1 w.2
      exact image_mono ((convexHull_range_subset hP hn.1.1 hw).trans hn.1.1.subset)
  have hm (w : T) : NullMeasurableSet
      (convexHull ℝ (range fun i => hyperplaneProj u (w.1 i))) μHE[m] :=
    ((finite_range _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint μHE[m]) fun w : T =>
      convexHull ℝ (range fun i => hyperplaneProj u (w.1 i))) := by
    rintro ⟨w, hw⟩ ⟨w', hw'⟩ hne
    obtain ⟨F, n, hn, h0, hw⟩ := (hT w).1 hw
    obtain ⟨F', n', hn', h0', hw'⟩ := (hT w').1 hw'
    exact measure_image_inter_image_eq_zero hP hub hn hn' h0 h0' hw hw' fun h =>
      hne (Subtype.ext h)
  have hinteg : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      MvPolynomial.eval x.ofLp f) (hyperplaneProj u '' P) μHE[m] := by
    have h1 := integrableOn_inter_hyperplane hu (β := 0) (P := hyperplaneProj u '' P)
      (hP.image_linearMap _).isCompact f
    rwa [inter_eq_left.2] at h1
    rintro _ ⟨x, -, rfl⟩
    exact inner_hyperplaneProj hu x
  rw [hcover] at hinteg ⊢
  rw [integral_iUnion_ae hm hdisj hinteg, tsum_fintype, Finset.sum_coe_sort T fun w =>
    ∫ x in convexHull ℝ (range fun i => hyperplaneProj u (w i)),
      MvPolynomial.eval x.ofLp f ∂μHE[m]]

/-- For a simplex in an upper facet the determinant of the image is a linear form in `u`. -/
private theorem exists_vector_abs_det {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : EuclideanSpace ℝ (Fin (m + 1)) → ℕ}
    (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ a : EuclideanSpace ℝ (Fin (m + 1)),
      (∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u₀⟫ ∧ IsBottomVertexSimplex r m F w) →
        ∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u₀⟫ ∧ ∀ u, 0 < ⟪n, u⟫ →
          |(simplexMatrix (fun i => hyperplaneProj u (w i)) u).det| = ⟪a, u⟫ := by
  by_cases hw : ∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u₀⟫ ∧ IsBottomVertexSimplex r m F w
  · obtain ⟨F, n, hn, h0, hw⟩ := hw
    obtain ⟨c, hc, -⟩ := hn.exists_eq
    refine ⟨(|(simplexMatrix w n).det| / ⟪n, n⟫) • n, fun _ => ⟨F, n, hn, h0, fun u hu => ?_⟩⟩
    refine abs_det_simplexMatrix_hyperplaneProj hn.ne_zero (c := c) (fun i => ?_) hu
    have h1 := hw.mem_self i
    rw [hc] at h1
    exact h1.2
  · exact ⟨0, fun h => (hw h).elim⟩

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- **The integral over a projection as a sum over simplices.** Let `P` be a polytope with interior
points in dimension `d ≥ 1`. For each vector `u₀` there are finitely many families `w` of `d`
vertices of `P` and vectors `a w` such that the integral of a polynomial `f` over `π_u(P)` is the
sum of the numbers `⟪a w, u⟫ R(π_u(w 0), …, π_u(w (d - 1)))`, for all unit vectors `u` with the same
upper facets as `u₀`. The polynomial `R = simplexPoly (Fin d) f` depends only on `f` and `d`. -/
theorem exists_simplices_integral_projection [NeZero d] (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (T : Finset (Fin d → EuclideanSpace ℝ (Fin d)))
      (a : (Fin d → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
      (∀ w ∈ T, ∀ i, w i ∈ P.extremePoints ℝ) ∧
      ∀ u, ‖u‖ = 1 → (∀ F n, IsFacetNormal P F n → (0 < ⟪n, u⟫ ↔ 0 < ⟪n, u₀⟫)) →
        ∀ f : MvPolynomial (Fin d) ℝ,
          ∫ x in hyperplaneProj u '' P, MvPolynomial.eval x.ofLp f ∂μHE[d - 1] =
            ∑ w ∈ T, ⟪a w, u⟫ * MvPolynomial.eval (fun q => hyperplaneProj u (w q.1) q.2)
              (simplexPoly (Fin d) f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin (m + 1)) → ℕ, InjOn r (P.extremePoints ℝ) :=
    countable_iff_exists_injOn.1 hP.extremePoints_finite.countable
  have hub : HasUniqueBottoms r P := hasUniqueBottoms_of_injOn hr
  -- the simplices of the triangulations of the upper facets
  let S : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :=
    {w | ∃ F n, IsFacetNormal P F n ∧ 0 < ⟪n, u₀⟫ ∧ IsBottomVertexSimplex r m F w}
  have hSv {w} (hw : w ∈ S) (i) : w i ∈ P.extremePoints ℝ := by
    obtain ⟨F, n, hn, -, hw⟩ := hw
    have h1 := hw.mem i
    rw [hn.1.1.extremePoints_eq] at h1
    exact h1.1
  have hSfin : S.Finite :=
    (Set.Finite.pi' fun _ : Fin (m + 1) => hP.extremePoints_finite).subset fun w hw i => hSv hw i
  choose a ha using exists_vector_abs_det (P := P) (u₀ := u₀) (r := r)
  refine ⟨hSfin.toFinset, a, fun w hw => hSv (hSfin.mem_toFinset.1 hw), fun u hu hup f => ?_⟩
  refine (integral_projection_eq_sum (T := hSfin.toFinset) hP hint hu hub (fun w => ?_) f).trans ?_
  · rw [hSfin.mem_toFinset]
    refine exists_congr fun F => exists_congr fun n => and_congr_right fun hn => ?_
    rw [hup F n hn]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨F, n, hn, h0, h1⟩ := ha w (hSfin.mem_toFinset.1 hw)
  rw [← h1 u ((hup F n hn).2 h0)]
  exact setIntegral_convexHull_eq_abs_det hu (β := 0) (fun i => inner_hyperplaneProj hu (w i)) f

/-- **Integrals of polynomials over projections** (compare Theorem 2.18 and Remark 2.19 of
arXiv:2304.14239): let `P` be a polytope with interior points in `ℝ^d`, `f` a polynomial, and `u₀` a
vector. There is one polynomial `p` in `d` variables, of degree at most `2 deg f + 1`, such that the
integral of `f` over the projection `π_u(P)` is `p(u)` for all unit vectors `u` that have the same
upper facets as `u₀`: `⟪n, u⟫ > 0` if and only if `⟪n, u₀⟫ > 0`, for the outer normal vectors `n` of
the facets. For `d ≥ 1` the degree is at most `2 d (deg f + 1) - 1`, see
`two_mul_add_one_le_degree_bound`. -/
theorem exists_polynomial_integral_projection (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (f : MvPolynomial (Fin d) ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * f.totalDegree + 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        (∀ F n, IsFacetNormal P F n → (0 < ⟪n, u⟫ ↔ 0 < ⟪n, u₀⟫)) →
          ∫ x in hyperplaneProj u '' P, MvPolynomial.eval x.ofLp f ∂μHE[d - 1] =
            MvPolynomial.eval u.ofLp p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, by simp, fun u hu => ?_⟩
    rw [Subsingleton.elim u 0, norm_zero] at hu
    exact absurd hu zero_ne_one
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨T, a, -, h⟩ := exists_simplices_integral_projection hP hint u₀
  -- the coordinates of `π_u(w i)` as polynomials in `u`
  let L (b : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
    ∑ k, MvPolynomial.C (b k) * MvPolynomial.X k
  let g (w : Fin d → EuclideanSpace ℝ (Fin d)) (q : Fin d × Fin d) : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (w q.1 q.2) - L (w q.1) * MvPolynomial.X q.2
  have hL (b u : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval u.ofLp (L b) = ⟪b, u⟫ := by
    simp [L, PiLp.inner_apply, mul_comm]
  have hLd (b : EuclideanSpace ℝ (Fin d)) : (L b).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have hg (w : Fin d → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
      (q : Fin d × Fin d) :
      MvPolynomial.eval u.ofLp (g w q) = hyperplaneProj u (w q.1) q.2 := by
    simp [g, hL, hyperplaneProj_apply, real_inner_comm]
  have hgd (w : Fin d → EuclideanSpace ℝ (Fin d)) (q : Fin d × Fin d) :
      (g w q).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have := hLd (w q.1)
    omega
  refine ⟨∑ w ∈ T, L (a w) * MvPolynomial.bind₁ (g w) (simplexPoly (Fin d) f), ?_,
    fun u hu hup => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_bind₁_le (hgd w) (simplexPoly (Fin d) f)
    have h2 := totalDegree_simplexPoly_le (κ := Fin d) f
    have h3 := hLd (a w)
    omega
  · rw [h u hu hup f, _root_.map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, hL]
    congr 1
    rw [← MvPolynomial.coe_aeval_eq_eval u.ofLp, RingHom.coe_coe, MvPolynomial.aeval_bind₁,
      ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
    congr 1
    congr 1
    ext q
    rw [← hg, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]

/-- Comparison of two bounds for the degree: `2 D + 1 ≤ 2 d (D + 1) - 1` for `d ≥ 1`, with equality
for `d = 1`. The second one is the bound in Remark 2.19 of arXiv:2304.14239. -/
theorem two_mul_add_one_le_degree_bound (hd : 1 ≤ d) (D : ℕ) :
    2 * D + 1 ≤ 2 * d * (D + 1) - 1 := by
  have : 2 * 1 * (D + 1) ≤ 2 * d * (D + 1) := by gcongr
  omega

/-- **Integrals over projections along the directions in a cell**: the polynomial of
`exists_polynomial_integral_projection` for all unit vectors `u` such that `⟪n, u⟫` and `⟪n, u₀⟫`
have the same sign for the outer normal vectors `n` of the facets. -/
theorem exists_polynomial_integral_projection_of_sameFacetSigns (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (f : MvPolynomial (Fin d) ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * f.totalDegree + 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → SameFacetSigns P u₀ u →
        ∫ x in hyperplaneProj u '' P, MvPolynomial.eval x.ofLp f ∂μHE[d - 1] =
          MvPolynomial.eval u.ofLp p := by
  obtain ⟨p, hp, h⟩ := exists_polynomial_integral_projection hP hint f u₀
  exact ⟨p, hp, fun u hu hs => h u hu fun F n hn => hs.pos_iff hn⟩

/-- **Integrals over projections along the directions in a chamber** (Theorem 2.18 and Remark 2.19
of arXiv:2304.14239): let `P` be a polytope in `ℝ^d` with the origin in its interior, `f` a
polynomial, and `C` a connected set that contains no vector orthogonal to a vertex of the polar
polytope `P°`, for example an open chamber of the central arrangement of `P°`. There is one
polynomial `p` in `d` variables, of degree at most `2 deg f + 1`, such that the integral of `f` over
the projection `π_u(P)` is `p(u)` for all unit vectors `u` in `C`. -/
theorem exists_polynomial_integral_projection_of_isPreconnected (hP : IsPolytope P)
    (h0 : 0 ∈ interior P) (f : MvPolynomial (Fin d) ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsPreconnected C)
    (hw : ∀ u ∈ C, ∀ w ∈ (oneSidedPolar P).extremePoints ℝ, ⟪w, u⟫ ≠ 0) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * f.totalDegree + 1 ∧
      ∀ u ∈ C, ‖u‖ = 1 →
        ∫ x in hyperplaneProj u '' P, MvPolynomial.eval x.ofLp f ∂μHE[d - 1] =
          MvPolynomial.eval u.ofLp p := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, by simp, fun u hu => hu.elim⟩
  obtain ⟨p, hp, h⟩ := exists_polynomial_integral_projection_of_sameFacetSigns hP ⟨0, h0⟩ f u₀
  exact ⟨p, hp, fun u hu h1 => h u h1 (sameFacetSigns_of_isPreconnected hP h0 hC hw hu₀ hu)⟩

/-- **The volume of a projection is linear in the direction** (compare Remark 2.19 of
arXiv:2304.14239): for each vector `u₀` there is a vector `a` such that the volume of `π_u(P)` is
`⟪a, u⟫` for all unit vectors `u` with the same upper facets as `u₀`. The integral of a constant `c`
is `c ⟪a, u⟫`. -/
theorem exists_vector_volume_projection (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ a : EuclideanSpace ℝ (Fin d), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∀ F n, IsFacetNormal P F n → (0 < ⟪n, u⟫ ↔ 0 < ⟪n, u₀⟫)) →
        μHE[d - 1].real (hyperplaneProj u '' P) = ⟪a, u⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun u hu => ?_⟩
    rw [Subsingleton.elim u 0, norm_zero] at hu
    exact absurd hu zero_ne_one
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨T, a, -, h⟩ := exists_simplices_integral_projection hP hint u₀
  refine ⟨∑ w ∈ T, (1 / (Fintype.card (Fin d) - 1).factorial : ℝ) • a w, fun u hu hup => ?_⟩
  have h1 := h u hu hup (MvPolynomial.C 1)
  simp only [simplexPoly_C, MvPolynomial.eval_C, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1, sum_inner]
  exact Finset.sum_congr rfl fun w _ => by rw [real_inner_smul_left, mul_comm]

end TopComb.PolytopeSections
