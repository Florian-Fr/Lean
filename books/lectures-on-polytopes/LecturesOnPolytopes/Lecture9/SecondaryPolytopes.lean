module

public import TopComb.FiberPolytopes.Basic

/-!
# Lecture 9: secondary polytopes

G. M. Ziegler, *Lectures on Polytopes*, Definition 9.9 and Corollary 9.10, p. 305.

The points `a i` for `i` in a finite set `ι` span the space `E`, and `Q` is their convex hull. If
the points are the vertices of `Q`, then the subdivisions of the configuration `a` are the
subdivisions of `Q` without additional vertices. The simplex is the convex hull of the unit vectors
of `ℝ^ι`, and the linear map `Fintype.linearCombination ℝ a` sends the unit vector `e_i` to `a i`.
The library defines `secondaryPolytope μ a` as the convex hull of the vectors of the triangulations.
-/

public section

open MeasureTheory Module TopComb.Subdivisions TopComb.FiberPolytopes
open Set (range)
open scoped Pointwise

namespace LecturesOnPolytopes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {a : ι → E}

/-- **Definition 9.9** (p. 305). The secondary polytope of `Q` is the fiber polytope of the
projection from a simplex, multiplied by `(d + 1) vol Q`, where `d = dim Q`. -/
theorem definition_9_9 [DecidableEq ι] (ha : affineSpan ℝ (range a) = ⊤) :
    secondaryPolytope μ a = ((finrank ℝ E + 1) * μ.real (convexHull ℝ (range a))) •
      fiberPolytope μ (convexHull ℝ (range fun i => (Pi.single i 1 : ι → ℝ)))
        (Fintype.linearCombination ℝ a) := by
  have h := fiberFactor_pos μ ha
  have h2 : fiberPolytope μ (convexHull ℝ (range fun i => (Pi.single i 1 : ι → ℝ)))
      (Fintype.linearCombination ℝ a) =
        fiberFactor μ (convexHull ℝ (range a)) • secondaryPolytope μ a := by
    convert fiberPolytope_simplex μ a ha
  rw [h2, smul_smul]
  have h1 : (finrank ℝ E + 1) * μ.real (convexHull ℝ (range a)) *
      fiberFactor μ (convexHull ℝ (range a)) = 1 := by
    rw [fiberFactor] at h ⊢
    exact mul_inv_cancel₀ (inv_pos.1 h).ne'
  rw [h1, one_smul]

/-- **The dimension of the secondary polytope** (p. 305): for `n + 1` points that span a space of
dimension `d` it is `n - d`. -/
theorem page_305_dimension (ha : affineSpan ℝ (range a) = ⊤) {n : ℕ}
    (hn : Fintype.card ι = n + 1) :
    Convex.affineDim (secondaryPolytope μ a) = n - finrank ℝ E := by
  have := affineDim_secondaryPolytope μ ha
  omega

open scoped Classical in
/-- The vector of a triangulation as the sum over the simplices of full dimension. -/
theorem gkzVector_eq_sum [DecidableEq ι] {T : Subdivision a} (hT : T.IsTriangulation) :
    gkzVector μ T = ∑ C with C ∈ T.cells ∧ C.card = finrank ℝ E + 1,
      μ.real (convexHull ℝ (a '' (C : Set ι))) • ∑ i ∈ C, Pi.single i (1 : ℝ) := by
  have h0 : ∀ C ∈ T.cells, C.card ≠ finrank ℝ E + 1 →
      μ.real (convexHull ℝ (a '' (C : Set ι))) = 0 := by
    intro C hC hcard
    rw [measureReal_def, measure_convexHull_eq_zero μ, ENNReal.toReal_zero]
    intro hspan
    have h1 : a '' (C : Set ι) = range fun i : C => a i := Set.image_eq_range a _
    rw [h1, (hT C hC).affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe] at hspan
    exact hcard hspan
  ext j
  rw [Finset.sum_apply, gkzVector, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h1 : (∑ i ∈ C, Pi.single i (1 : ℝ) : ι → ℝ) j = if j ∈ C then 1 else 0 := by
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  by_cases hC : C ∈ T.cells
  · by_cases hj : j ∈ C
    · by_cases hcard : C.card = finrank ℝ E + 1
      · simp only [hC, hj, hcard, and_self, ite_true, Pi.smul_apply, h1, smul_eq_mul, mul_one]
      · simp only [hC, hj, hcard, and_self, and_false, ite_true, ite_false, h0 C hC hcard]
    · simp only [hj, and_false, ite_false]
      split_ifs with h
      · simp only [Pi.smul_apply, h1, hj, ite_false, smul_zero]
      · rfl
  · simp only [hC, false_and, ite_false]

open scoped Classical in
/-- **Corollary 9.10** (p. 305), due to Gelfand, Kapranov and Zelevinsky. The vertices of the
secondary polytope are in bijection with the regular triangulations: the triangulation `T`
corresponds to the sum of the vectors `vol C • ∑_{i ∈ C} e_i` over the simplices `C` of full
dimension in `T`. -/
theorem corollary_9_10 [DecidableEq ι] (ha : affineSpan ℝ (range a) = ⊤) :
    Set.BijOn (fun T : Subdivision a => ∑ C with C ∈ T.cells ∧ C.card = finrank ℝ E + 1,
        μ.real (convexHull ℝ (a '' (C : Set ι))) • ∑ i ∈ C, (Pi.single i 1 : ι → ℝ))
      {T | T.IsRegular ∧ T.IsTriangulation} ((secondaryPolytope μ a).extremePoints ℝ) := by
  have h : Set.BijOn (gkzVector μ) {T : Subdivision a | T.IsRegular ∧ T.IsTriangulation}
      ((secondaryPolytope μ a).extremePoints ℝ) := by
    rw [extremePoints_secondaryPolytope μ ha]
    exact (gkzVector_injOn μ ha).bijOn_image
  exact h.congr fun T hT => gkzVector_eq_sum μ hT.2

/-- **Corollary 9.10, faces** (p. 305). The nonempty faces of the secondary polytope correspond to
the regular subdivisions, ordered by refinement: the face of `S` is the convex hull of the vectors
of the triangulations that refine `S`. -/
theorem corollary_9_10_faces (ha : affineSpan ℝ (range a) = ⊤) :
    ∃ e : {S : Subdivision a // S.IsRegular} ≃o
        {F : Set (ι → ℝ) // F ∈ PaperLib.polytopeFaces (secondaryPolytope μ a)},
      ∀ S, (e S : Set (ι → ℝ)) =
        convexHull ℝ (gkzVector μ '' {T : Subdivision a | T.IsTriangulation ∧ T ≤ S.1}) :=
  ⟨secondaryFaceOrderIso μ ha, coe_secondaryFaceOrderIso μ ha⟩

end LecturesOnPolytopes
