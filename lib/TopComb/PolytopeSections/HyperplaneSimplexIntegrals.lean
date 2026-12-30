module

public import TopComb.PolytopeSections.SimplexIntegrals
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Integrals of polynomials over simplices in a hyperplane

Let `E = EuclideanSpace ℝ (Fin d)`, `d ≥ 1`, and let `H = {x | ⟪u, x⟫ = β}` with `‖u‖ = 1`. The
integrals over subsets of `H` are taken with respect to the Hausdorff measure `μHE[d - 1]`, which
Mathlib normalizes to be the Lebesgue measure on spaces of dimension `d - 1`. For `d = 1` the
hyperplane is a point and the measure is the counting measure.

For points `w 0, …, w (d - 1)` of `H` let `simplexMatrix w u` be the matrix with the rows `u` and
`w i - w 0`, `i ≠ 0`. The integral of a polynomial `f` over the convex hull of these points is
`|det (simplexMatrix w u)|` times a polynomial in the coordinates of the points, which depends only
on `f` and `d` and has at most the total degree of `f`.

## Main results

* `sectionIntegral`: the integral of a polynomial over `P ∩ H`.
* `setIntegral_convexHull_eq_abs_det`: the integral over a simplex in `H`.
* `volume_convexHull_eq_abs_det`: the volume of a simplex in `H`.
* `det_simplexMatrix_ne_zero_iff`: the determinant is not zero if and only if the points are
  affinely independent.
* `euclideanHausdorffMeasure_eq_zero_of_subset`,
  `euclideanHausdorffMeasure_convexHull_range_eq_zero`: sets of measure zero.
* `euclideanHausdorffMeasure_lt_top_of_isBounded`, `integrableOn_inter_hyperplane`: bounded subsets
  of `H` have finite measure, and continuous functions are integrable on compact subsets of `H`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 2.5.
-/

public section

open Finset MeasureTheory Measure Set Module Bornology
open scoped Nat RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### The determinant -/

section Det

variable {d : ℕ}

/-- The matrix with the row `u` for `i = 0` and the rows `w i - w 0` for `i ≠ 0`. In
arXiv:2304.14239 the row `u` is the last one; the absolute value of the determinant is the same. -/
@[expose]
def simplexMatrix [NeZero d] (w : Fin d → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then u j else w i j - w 0 j

theorem simplexMatrix_apply [NeZero d] (w : Fin d → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    simplexMatrix w u i j = if i = 0 then u j else w i j - w 0 j := rfl

/-- For `d = 1` the determinant is the only coordinate of `u`. -/
theorem det_simplexMatrix_one (w : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) : (simplexMatrix w u).det = u 0 := by
  simp [simplexMatrix]

/-- If `u` is orthogonal to the edges, the determinant is `± ‖u‖` times the factor of the
parametrization. -/
theorem abs_det_simplexMatrix_eq {m : ℕ} (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    {u : EuclideanSpace ℝ (Fin (m + 1))} {β : ℝ} (hw : ∀ i, ⟪u, w i⟫ = β) :
    |(simplexMatrix w u).det| = ‖u‖ * (edgeMap w).normDet := by
  set M := simplexMatrix w u with hM
  have hmul (i k : Fin (m + 1)) : (M * M.transpose) i k = ∑ j, M i j * M k j := by
    simp [Matrix.mul_apply]
  have hin (x y : EuclideanSpace ℝ (Fin (m + 1))) : ∑ j, x j * y j = ⟪x, y⟫ := by
    simp [PiLp.inner_apply, mul_comm]
  have h00 : (M * M.transpose) 0 0 = ‖u‖ ^ 2 := by
    rw [hmul, ← real_inner_self_eq_norm_sq, ← hin]
    simp [hM, simplexMatrix_apply]
  have h0 (i : Fin m) : (M * M.transpose) i.succ 0 = 0 := by
    have h1 : ⟪w i.succ - w 0, u⟫ = 0 := by
      rw [real_inner_comm, inner_sub_right, hw, hw, sub_self]
    rw [hmul, ← h1, ← hin]
    simp [hM, simplexMatrix_apply]
  have hsub : (M * M.transpose).submatrix Fin.succ Fin.succ =
      Matrix.gram ℝ fun i ↦ edgeMap w (EuclideanSpace.basisFun (Fin m) ℝ i) := by
    ext i k
    rw [Matrix.submatrix_apply, hmul, Matrix.gram_apply, edgeMap_basisFun, edgeMap_basisFun, ← hin]
    simp [hM, simplexMatrix_apply]
  have hdet : (M * M.transpose).det = ‖u‖ ^ 2 * (edgeMap w).normDet ^ 2 := by
    have h2 := (edgeMap w).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin m) ℝ)
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by
      rw [h0, mul_zero, zero_mul], add_zero, h00]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [hsub, ← h2]
    rfl
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← mul_pow] at hdet
  rw [← abs_of_nonneg (mul_nonneg (norm_nonneg u) (LinearMap.normDet_nonneg (edgeMap w)))]
  exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 hdet

variable [NeZero d] {w : Fin d → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {β : ℝ}

/-- For points of a hyperplane with the normal vector `u ≠ 0` the determinant is not zero if and
only if the points are affinely independent. -/
theorem det_simplexMatrix_ne_zero_iff (hu : u ≠ 0) (hw : ∀ i, ⟪u, w i⟫ = β) :
    (simplexMatrix w u).det ≠ 0 ↔ AffineIndependent ℝ w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [← abs_ne_zero, abs_det_simplexMatrix_eq w hw, ← normDet_edgeMap_ne_zero_iff]
  simp [hu]

theorem det_simplexMatrix_ne_zero (hu : u ≠ 0) (hw : ∀ i, ⟪u, w i⟫ = β)
    (h : AffineIndependent ℝ w) : (simplexMatrix w u).det ≠ 0 :=
  (det_simplexMatrix_ne_zero_iff hu hw).2 h

/-- **The volume of a simplex in a hyperplane** with the unit normal vector `u` is
`|det (simplexMatrix w u)| / (d - 1)!`, as in the proof of Theorem 2.5 of arXiv:2304.14239. -/
theorem volume_convexHull_eq_abs_det (hu : ‖u‖ = 1) (hw : ∀ i, ⟪u, w i⟫ = β) :
    μHE[d - 1].real (convexHull ℝ (range w)) = |(simplexMatrix w u).det| / (d - 1)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have h0 : (m ! : ℝ) ≠ 0 := by positivity
  have h := abs_det_simplexMatrix_eq w hw
  rw [hu, one_mul, normDet_edgeMap_eq] at h
  exact eq_div_of_mul_eq h0 ((mul_comm _ _).trans h.symm)

/-- **The integral of a polynomial over a simplex in a hyperplane.** Let `u` be a unit vector and
let `w 0, …, w (d - 1)` be points with `⟪u, w i⟫ = β`. The integral of the polynomial `f` over their
convex hull is `|det (simplexMatrix w u)|` times the value of the polynomial
`simplexPoly (Fin d) f` at the coordinates of the points. This is the formula for one simplex in the
proof of Theorem 2.5 of arXiv:2304.14239. For affinely dependent points both sides are zero. -/
theorem setIntegral_convexHull_eq_abs_det (hu : ‖u‖ = 1) (hw : ∀ i, ⟪u, w i⟫ = β)
    (f : MvPolynomial (Fin d) ℝ) :
    ∫ x in convexHull ℝ (range w), MvPolynomial.eval x.ofLp f ∂μHE[d - 1] =
      |(simplexMatrix w u).det| *
        MvPolynomial.eval (fun q ↦ w q.1 q.2) (simplexPoly (Fin d) f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have h := abs_det_simplexMatrix_eq w hw
  rw [hu, one_mul] at h
  rw [h]
  exact setIntegral_convexHull_eval_eq_simplexPoly w f

end Det

/-! ### Null sets and finiteness -/

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- A subset of an affine subspace of dimension less than `k` has `k`-dimensional measure zero. -/
theorem euclideanHausdorffMeasure_eq_zero_of_subset {k : ℕ} {A : AffineSubspace ℝ E}
    (hA : finrank ℝ A.direction < k) {s : Set E} (hs : s ⊆ A) : μHE[k] s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have hiso : Isometry fun v : A.direction ↦ p + (v : E) :=
    (isometry_add_left p).comp isometry_subtype_coe
  have hsub : s ⊆ (fun v : A.direction ↦ p + (v : E)) '' univ := fun x hx ↦
    ⟨⟨x - p, AffineSubspace.vsub_mem_direction (hs hx) (hs hp)⟩, mem_univ _, by simp⟩
  refine measure_mono_null hsub ?_
  rw [hiso.euclideanHausdorffMeasure_image, euclideanHausdorffMeasure_def, smul_apply]
  have h := hausdorffMeasure_of_dimH_lt (X := A.direction) (s := univ) (d := k) (by
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast hA)
  have h2 : μH[(k : ℝ)] (univ : Set A.direction) = 0 := by simpa using h
  rw [h2, smul_zero]

/-- The convex hull of at most `k` points has `k`-dimensional measure zero. -/
theorem euclideanHausdorffMeasure_convexHull_range_eq_zero {κ : Type*} [Fintype κ] {k : ℕ}
    (hk : Fintype.card κ ≤ k) (w : κ → E) : μHE[k] (convexHull ℝ (range w)) = 0 := by
  cases isEmpty_or_nonempty κ
  · rw [range_eq_empty, convexHull_empty, measure_empty]
  refine euclideanHausdorffMeasure_eq_zero_of_subset (A := affineSpan ℝ (range w)) ?_
    (convexHull_subset_affineSpan _)
  rw [direction_affineSpan]
  have := finrank_vectorSpan_range_add_one_le ℝ w
  omega

variable {u : E} {β : ℝ}

/-- The hyperplane `{x | ⟪u, x⟫ = β}` with the measure `μHE[finrank ℝ E - 1]` is the isometric image
of the orthogonal complement of `u` with the Lebesgue measure. -/
theorem euclideanHausdorffMeasure_restrict_hyperplane (hu : ‖u‖ = 1) (β : ℝ) :
    μHE[finrank ℝ E - 1].restrict {x : E | ⟪u, x⟫ = β} =
      (volume : Measure (ℝ ∙ u)ᗮ).map fun y : (ℝ ∙ u)ᗮ ↦ β • u + (y : E) := by
  simp_rw [real_inner_comm _ u]
  exact TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu β

/-- Bounded subsets of a hyperplane have finite measure. -/
theorem euclideanHausdorffMeasure_lt_top_of_isBounded (hu : ‖u‖ = 1) {s : Set E}
    (hb : IsBounded s) (hs : s ⊆ {x | ⟪u, x⟫ = β}) : μHE[finrank ℝ E - 1] s < ⊤ := by
  have hiso := TauCeti.isometry_smul_add_coe (ν := u) β
  have hc : IsClosed {x : E | ⟪u, x⟫ = β} := isClosed_eq (by fun_prop) continuous_const
  have h1 : μHE[finrank ℝ E - 1] (closure s) < ⊤ := by
    rw [← inter_eq_left.2 (closure_minimal hs hc),
      ← Measure.restrict_apply isClosed_closure.measurableSet,
      euclideanHausdorffMeasure_restrict_hyperplane hu,
      Measure.map_apply hiso.continuous.measurable isClosed_closure.measurableSet]
    exact (hiso.antilipschitzWith.isBounded_preimage hb.closure).measure_lt_top
  exact (measure_mono subset_closure).trans_lt h1

/-- The measure `μHE[finrank ℝ E - 1]` on a hyperplane is `σ`-finite. -/
theorem sigmaFinite_restrict_hyperplane (hu : ‖u‖ = 1) (β : ℝ) :
    SigmaFinite (μHE[finrank ℝ E - 1].restrict {x : E | ⟪u, x⟫ = β}) := by
  rw [euclideanHausdorffMeasure_restrict_hyperplane hu]
  exact (TauCeti.isometry_smul_add_coe β).isClosedEmbedding.measurableEmbedding.sigmaFinite_map

/-- A function that is continuous on a compact subset of a hyperplane is integrable on it. -/
theorem integrableOn_of_isCompact_of_subset_hyperplane (hu : ‖u‖ = 1) {K : Set E}
    (hK : IsCompact K) (hs : K ⊆ {x | ⟪u, x⟫ = β}) {g : E → ℝ} (hg : ContinuousOn g K) :
    IntegrableOn g K μHE[finrank ℝ E - 1] := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact IntegrableOn.of_bound (euclideanHausdorffMeasure_lt_top_of_isBounded hu hK.isBounded hs)
    (hg.aestronglyMeasurable hK.measurableSet) C (ae_restrict_of_forall_mem hK.measurableSet hC)

end Measure

/-! ### Integrals over sections -/

section Section

variable {d : ℕ}

/-- The integral of the polynomial `f` over the section of `P` by the hyperplane
`{x | ⟪u, x⟫ = β}`, with respect to the `(d - 1)`-dimensional Hausdorff measure, normalized to be
the Lebesgue measure on the hyperplane. -/
@[expose]
noncomputable def sectionIntegral (P : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (β : ℝ) (f : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ x in P ∩ {x | ⟪u, x⟫ = β}, MvPolynomial.eval x.ofLp f ∂μHE[d - 1]

variable {u : EuclideanSpace ℝ (Fin d)} {β : ℝ}

/-- A polynomial is integrable over the section of a compact set. -/
theorem integrableOn_inter_hyperplane (hu : ‖u‖ = 1) {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCompact P) (f : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp f)
      (P ∩ {x | ⟪u, x⟫ = β}) μHE[d - 1] := by
  have hc : IsClosed {x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫ = β} :=
    isClosed_eq (by fun_prop) continuous_const
  have h := integrableOn_of_isCompact_of_subset_hyperplane hu (hP.inter_right hc) inter_subset_right
    (g := fun x ↦ MvPolynomial.eval x.ofLp f)
    (((MvPolynomial.continuous_eval f).comp (PiLp.continuous_ofLp 2 _)).continuousOn)
  rwa [finrank_euclideanSpace_fin] at h

/-- If the section of `P` is the convex hull of `d` points `w i`, the integral over the section is
given by the determinant and the polynomial `simplexPoly (Fin d) f`. -/
theorem sectionIntegral_eq_of_inter_eq_convexHull [NeZero d] (hu : ‖u‖ = 1)
    {P : Set (EuclideanSpace ℝ (Fin d))} {w : Fin d → EuclideanSpace ℝ (Fin d)}
    (h : P ∩ {x | ⟪u, x⟫ = β} = convexHull ℝ (range w)) (f : MvPolynomial (Fin d) ℝ) :
    sectionIntegral P u β f = |(simplexMatrix w u).det| *
      MvPolynomial.eval (fun q ↦ w q.1 q.2) (simplexPoly (Fin d) f) := by
  rw [sectionIntegral, h]
  exact setIntegral_convexHull_eq_abs_det hu
    (fun i ↦ (h.symm.subset (subset_convexHull ℝ _ (mem_range_self i))).2) f

end Section

end TopComb.PolytopeSections
