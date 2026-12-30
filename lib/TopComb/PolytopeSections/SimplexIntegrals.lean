module

public import TopComb.PolytopeSections.MonomialPowers
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TopComb.PolytopeSections.StandardSimplexIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import TopComb.Subdivisions.Representation

/-!
# Integrals of polynomials over a simplex

Let `w 0, …, w m` be points of a Euclidean space `E`. The integrals over the simplex
`convexHull ℝ (range w)` are taken with respect to the `m`-dimensional Hausdorff measure `μHE[m]`,
which Mathlib normalizes to be the Lebesgue measure on subspaces of dimension `m`. The simplex is
the image of the standard simplex under the affine map `t ↦ w 0 + ∑ i, t i • (w (i + 1) - w 0)`, and
the integral of a function `g` is `normDet` of the linear part, which is `m! vol`, times the
integral of the composition. If the points are affinely dependent, both sides of the formulas are
zero.

## Main results

* `setIntegral_convexHull_range`: the change of variables.
* `setIntegral_convexHull_linear_pow`: the integral of a power of a linear form over a simplex.
* `setIntegral_convexHull_eval`: the integral of a polynomial over a simplex.
* `simplexPoly`: the polynomial in the coordinates of the vertices which gives the integral of a
  polynomial `f` divided by `m! vol`; its total degree is at most that of `f`
  (`totalDegree_simplexPoly_le`).

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Lemma 2.3 and the proof of Theorem 2.5.
* J. B. Lasserre, K. E. Avrachenkov, *The multi-dimensional version of `∫_a^b x^p dx`*, Amer. Math.
  Monthly 108 (2001).
-/

public section

open Finset MeasureTheory Measure Set Module
open scoped Nat RealInnerProductSpace

namespace TopComb.PolytopeSections

/-! ### The parametrization of a simplex -/

section Parametrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- The linear map with `e i ↦ w (i + 1) - w 0`, for points `w 0, …, w m`. -/
@[expose]
noncomputable def edgeMap (w : Fin (m + 1) → E) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ fun i ↦ w i.succ - w 0

theorem edgeMap_apply (w : Fin (m + 1) → E) (t : EuclideanSpace ℝ (Fin m)) :
    edgeMap w t = ∑ i, t i • (w i.succ - w 0) := by
  simp [edgeMap, Basis.constr_apply_fintype]

theorem edgeMap_basisFun (w : Fin (m + 1) → E) (i : Fin m) :
    edgeMap w (EuclideanSpace.basisFun (Fin m) ℝ i) = w i.succ - w 0 := by
  rw [edgeMap, ← OrthonormalBasis.coe_toBasis, Basis.constr_basis]

/-- The point with the barycentric coordinates `(1 - ∑ i, t i, t 0, …, t (m - 1))`. -/
theorem add_edgeMap_eq_sum (w : Fin (m + 1) → E) (t : EuclideanSpace ℝ (Fin m)) :
    w 0 + edgeMap w t =
      ∑ i, (Fin.cons (1 - ∑ i, t i) t.ofLp : Fin (m + 1) → ℝ) i • w i := by
  simp only [edgeMap_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub,
    sum_sub_distrib, ← sum_smul, sub_smul, one_smul]
  abel

/-- The points are affinely independent if and only if the linear map `edgeMap w` is injective. -/
theorem affineIndependent_iff_ker_edgeMap (w : Fin (m + 1) → E) :
    AffineIndependent ℝ w ↔ (edgeMap w).ker = ⊥ := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ w 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (m + 1))), Fintype.linearIndependent_iff,
    LinearMap.ker_eq_bot']
  simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.zero_succAbove, vsub_eq_sub,
    edgeMap_apply]
  refine ⟨fun h t ht ↦ ?_, fun h t ht i ↦ ?_⟩
  · ext i
    exact h t ht i
  · exact congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) (h (WithLp.toLp 2 t) ht)

theorem normDet_edgeMap_ne_zero_iff (w : Fin (m + 1) → E) :
    (edgeMap w).normDet ≠ 0 ↔ AffineIndependent ℝ w := by
  rw [affineIndependent_iff_ker_edgeMap, ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not]

/-- A simplex is the image of the standard simplex. -/
theorem convexHull_range_eq_image (w : Fin (m + 1) → E) :
    convexHull ℝ (range w) = (fun t ↦ w 0 + edgeMap w t) '' (WithLp.ofLp ⁻¹' cornerSet m 1) := by
  ext x
  rw [Subdivisions.mem_convexHull_range_iff]
  constructor
  · rintro ⟨v, hv, hv1, rfl⟩
    have h2 := hv1
    rw [Fin.sum_univ_succ] at h2
    refine ⟨WithLp.toLp 2 fun i ↦ v i.succ, ⟨fun i ↦ hv _, ?_⟩, ?_⟩
    · change ∑ i : Fin m, v i.succ ≤ 1
      linarith [hv 0]
    · simp only [add_edgeMap_eq_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [← h2]
      · simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Fin.cons (1 - ∑ i, t i) t.ofLp, fun i ↦ ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using ht.2
      · simpa using ht.1 j
    · simp [Fin.sum_univ_succ]
    · simp only [add_edgeMap_eq_sum]

variable [MeasurableSpace E] [BorelSpace E]

theorem euclideanHausdorffMeasure_convexHull_range (w : Fin (m + 1) → E) :
    μHE[m] (convexHull ℝ (range w)) =
      ENNReal.ofReal (edgeMap w).normDet * volume (cornerSet m 1) := by
  have h := (edgeMap w).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (WithLp.ofLp ⁻¹' cornerSet m 1)
  rw [finrank_euclideanSpace_fin, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (isClosed_cornerSet m 1).measurableSet.nullMeasurableSet] at h
  rw [convexHull_range_eq_image, ← h, ← image_image (fun x ↦ w 0 + x),
    (isometry_add_left (w 0)).euclideanHausdorffMeasure_image]

/-- The convex hull of `m + 1` affinely dependent points has `m`-dimensional measure zero. -/
theorem euclideanHausdorffMeasure_convexHull_eq_zero {w : Fin (m + 1) → E}
    (h : ¬ AffineIndependent ℝ w) : μHE[m] (convexHull ℝ (range w)) = 0 := by
  rw [← normDet_edgeMap_ne_zero_iff, not_not] at h
  rw [euclideanHausdorffMeasure_convexHull_range, h, ENNReal.ofReal_zero, zero_mul]

/-- The factor `normDet` of the parametrization is `m! vol`. -/
theorem normDet_edgeMap_eq (w : Fin (m + 1) → E) :
    (edgeMap w).normDet = m ! * μHE[m].real (convexHull ℝ (range w)) := by
  rw [measureReal_def, euclideanHausdorffMeasure_convexHull_range, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _), ← measureReal_def,
    volume_real_cornerSet_one]
  have : (m ! : ℝ) ≠ 0 := by positivity
  field_simp

variable [FiniteDimensional ℝ E]

/-- **Change of variables for a simplex.** The integral of a function over the simplex with the
vertices `w 0, …, w m` is an integral over the standard simplex. -/
theorem setIntegral_convexHull_range (w : Fin (m + 1) → E) (g : E → ℝ) :
    ∫ x in convexHull ℝ (range w), g x ∂μHE[m] =
      (edgeMap w).normDet * ∫ t in cornerSet m 1,
        g (∑ i, (Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i • w i) := by
  by_cases h : (edgeMap w).normDet = 0
  · rw [h, zero_mul, setIntegral_measure_zero]
    exact euclideanHausdorffMeasure_convexHull_eq_zero fun h' ↦
      (normDet_edgeMap_ne_zero_iff w).2 h' h
  have hinj : Function.Injective (edgeMap w) := by
    rw [← LinearMap.ker_eq_bot, ← affineIndependent_iff_ker_edgeMap]
    exact (normDet_edgeMap_ne_zero_iff w).1 h
  have hd (t : EuclideanSpace ℝ (Fin m)) : HasFDerivAt (fun t ↦ w 0 + edgeMap w t)
      (edgeMap w).toContinuousLinearMap t :=
    ((edgeMap w).toContinuousLinearMap.hasFDerivAt).const_add _
  have hS : MeasurableSet (cornerSet m 1) := (isClosed_cornerSet m 1).measurableSet
  have hmp := PiLp.volume_preserving_ofLp (Fin m)
  have h1 := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (hS.preimage hmp.measurable) (fun t _ ↦ (hd t).differentiableAt)
    (fun t _ ↦ by rw [(hd t).fderiv]; exact hinj)
    (fun s _ t _ hst ↦ hinj (add_left_cancel hst)) g
  rw [finrank_euclideanSpace_fin, ← convexHull_range_eq_image] at h1
  rw [h1, ← integral_const_mul,
    ← hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding]
  refine setIntegral_congr_fun (hS.preimage hmp.measurable) fun t _ ↦ ?_
  simp only [(hd t).fderiv, smul_eq_mul]
  rw [add_edgeMap_eq_sum]
  rfl

/-! ### Powers of linear forms -/

/-- The integral of a power of a linear form over the standard simplex. -/
theorem setIntegral_cornerSet_sum_mul_pow (D : ℕ) (y : Fin (m + 1) → ℝ) :
    ∫ t in cornerSet m 1,
        (∑ i, (Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i * y i) ^ D =
      D ! / (D + m)! * ∑ k ∈ univ.piAntidiag D, ∏ i, y i ^ k i := by
  simp_rw [sum_pow_eq_sum_piAntidiag]
  have hc (i : Fin (m + 1)) : Continuous fun t : Fin m → ℝ ↦
      (Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop
  rw [integral_finsetSum _ fun k _ ↦ (Continuous.continuousOn (by fun_prop)).integrableOn_compact
    (isCompact_cornerSet m 1), mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : ∑ i, k i = D := (mem_piAntidiag.1 hk).1
  have h1 : (∏ i, (k i)! : ℕ) * (Nat.multinomial univ k : ℝ) = D ! := by
    rw [← hk', ← Nat.multinomial_spec univ k]
    push_cast
    rfl
  have h2 (t : Fin m → ℝ) : (Nat.multinomial univ k : ℝ) *
      ∏ i, ((Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i * y i) ^ k i =
        (Nat.multinomial univ k * ∏ i, y i ^ k i) *
          ∏ i, (Fin.cons (1 - ∑ i, t i) t : Fin (m + 1) → ℝ) i ^ k i := by
    simp_rw [mul_pow, prod_mul_distrib]
    ring
  simp_rw [h2]
  rw [integral_const_mul, setIntegral_cornerSet_one_monomial, hk', ← h1]
  ring

/-- **Integrals of powers of linear forms over a simplex.** Let `Δ` be the simplex with the vertices
`w 0, …, w m` in a Euclidean space, with the `m`-dimensional volume. For a linear form `l`,
`∫_Δ l(x)^D dx = m! vol(Δ) D! / (D + m)! ∑_{|k| = D} ∏ i, l(w i)^(k i)`.
Lemma 2.3 of arXiv:2304.14239, with `n = m + 1` vertices. The points may be affinely dependent; both
sides are then zero. -/
theorem setIntegral_convexHull_linear_pow (w : Fin (m + 1) → E) (l : E →ₗ[ℝ] ℝ) (D : ℕ) :
    ∫ x in convexHull ℝ (range w), l x ^ D ∂μHE[m] =
      m ! * μHE[m].real (convexHull ℝ (range w)) * (D ! / (D + m)!) *
        ∑ k ∈ univ.piAntidiag D, ∏ i, l (w i) ^ k i := by
  rw [setIntegral_convexHull_range, normDet_edgeMap_eq, mul_assoc _ (_ / _),
    ← setIntegral_cornerSet_sum_mul_pow]
  simp [_root_.map_sum]

/-- The integral of `⟪p, x⟫^D` over a simplex, as printed in Lemma 2.3 of arXiv:2304.14239. -/
theorem setIntegral_convexHull_inner_pow (w : Fin (m + 1) → E) (p : E) (D : ℕ) :
    ∫ x in convexHull ℝ (range w), ⟪p, x⟫ ^ D ∂μHE[m] =
      m ! * μHE[m].real (convexHull ℝ (range w)) * (D ! / (D + m)!) *
        ∑ k ∈ univ.piAntidiag D, ∏ i, ⟪p, w i⟫ ^ k i :=
  setIntegral_convexHull_linear_pow w (innerₛₗ ℝ p) D

/-- For a simplex of full dimension the measure in Lemma 2.3 of arXiv:2304.14239 is the Lebesgue
measure. -/
theorem setIntegral_convexHull_linear_pow_volume (hE : finrank ℝ E = m) (w : Fin (m + 1) → E)
    (l : E →ₗ[ℝ] ℝ) (D : ℕ) :
    ∫ x in convexHull ℝ (range w), l x ^ D =
      m ! * volume.real (convexHull ℝ (range w)) * (D ! / (D + m)!) *
        ∑ k ∈ univ.piAntidiag D, ∏ i, l (w i) ^ k i := by
  have h := setIntegral_convexHull_linear_pow w l D
  subst hE
  rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h

end Parametrization

/-! ### Polynomials -/

section Polynomial

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] {m : ℕ}

open Classical in
/-- The polynomial in the coordinates `X (i, j)`, `j : ι`, of points `w i`, `i : κ`, whose value is
the integral of the polynomial `f` over the simplex with these vertices, divided by `(n - 1)! vol`,
where `n` is the number of points:

`∑_α c_α / (|α| + n - 1)! ∑_{p ≤ α} (-1)^(|α| - |p|) (∏ j, (α j).choose (p j))
  ∑_{|k| = |α|} ∏ i, (∑ j, p j * X (i, j))^(k i)`. -/
@[expose]
noncomputable def simplexPoly (κ : Type*) [Fintype κ] (f : MvPolynomial ι ℝ) :
    MvPolynomial (κ × ι) ℝ :=
  ∑ α ∈ f.support, MvPolynomial.C (f.coeff α / (∑ j, α j + Fintype.card κ - 1)!) *
    ∑ p ∈ Finset.Iic ⇑α, MvPolynomial.C (powerCoeff α p : ℝ) *
      ∑ k ∈ (univ : Finset κ).piAntidiag (∑ j, α j),
        ∏ i, (∑ j, MvPolynomial.C (p j : ℝ) * MvPolynomial.X (i, j)) ^ k i

theorem eval_simplexPoly [DecidableEq ι] [DecidableEq κ] (f : MvPolynomial ι ℝ) (v : κ × ι → ℝ) :
    MvPolynomial.eval v (simplexPoly κ f) =
      ∑ α ∈ f.support, f.coeff α / (∑ j, α j + Fintype.card κ - 1)! *
        ∑ p ∈ Finset.Iic ⇑α, (powerCoeff α p : ℝ) *
          ∑ k ∈ (univ : Finset κ).piAntidiag (∑ j, α j),
            ∏ i, (∑ j, (p j : ℝ) * v (i, j)) ^ k i := by
  simp only [simplexPoly, _root_.map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  congr!

/-- For a constant polynomial `c` the polynomial `simplexPoly κ c` is the constant
`c / (n - 1)!`, where `n` is the number of points. -/
theorem simplexPoly_C (c : ℝ) :
    simplexPoly κ (MvPolynomial.C c : MvPolynomial ι ℝ) =
      MvPolynomial.C (c / (Fintype.card κ - 1)!) := by
  classical
  refine MvPolynomial.funext fun v ↦ ?_
  rw [eval_simplexPoly, MvPolynomial.eval_C]
  by_cases hc : c = 0
  · simp [hc]
  · have h1 : (MvPolynomial.C c : MvPolynomial ι ℝ).support = {0} := by
      rw [MvPolynomial.C_apply, MvPolynomial.support_monomial, ite_eq_right hc]
    have h2 : Finset.Iic (0 : ι → ℕ) = {0} := by
      ext p
      simp [funext_iff]
    rw [h1, Finset.sum_singleton, Finsupp.coe_zero, h2, Finset.sum_singleton]
    simp [powerCoeff]

/-- The total degree of `simplexPoly κ f` is at most the total degree of `f`. -/
theorem totalDegree_simplexPoly_le (f : MvPolynomial ι ℝ) :
    (simplexPoly κ f).totalDegree ≤ f.totalDegree := by
  classical
  have hC (a : ℝ) (q : MvPolynomial (κ × ι) ℝ) :
      (MvPolynomial.C a * q).totalDegree ≤ q.totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  refine MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ (hC _ _).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun p _ ↦ (hC _ _).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, ((∑ j, MvPolynomial.C (p j : ℝ) * MvPolynomial.X (i, j) :
        MvPolynomial (κ × ι) ℝ) ^ k i).totalDegree
      ≤ ∑ i, k i := sum_le_sum fun i _ ↦ by
        refine (MvPolynomial.totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) ?_)
        exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (hC _ _).trans (by simp)
    _ = ∑ j, α j := (mem_piAntidiag.1 hk).1
    _ = α.degree := (Finsupp.degree_eq_sum α).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hα

/-- In each monomial of `simplexPoly κ f` the degree in the coordinates of one point is at most the
total degree of `f`. -/
theorem sum_support_simplexPoly_le (f : MvPolynomial ι ℝ) (i : κ) {k : κ × ι →₀ ℕ}
    (hk : k ∈ (simplexPoly κ f).support) : ∑ j, k (i, j) ≤ f.totalDegree := by
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hk).trans (totalDegree_simplexPoly_le f))
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  exact single_le_sum (f := fun i ↦ ∑ j, k (i, j)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- The integral of a polynomial over a simplex, by a polynomial in the coordinates of the
vertices. -/
theorem setIntegral_convexHull_eval_eq_simplexPoly (w : Fin (m + 1) → EuclideanSpace ℝ ι)
    (f : MvPolynomial ι ℝ) :
    ∫ x in convexHull ℝ (range w), MvPolynomial.eval x.ofLp f ∂μHE[m] =
      (edgeMap w).normDet *
        MvPolynomial.eval (fun q ↦ w q.1 q.2) (simplexPoly (Fin (m + 1)) f) := by
  classical
  have hint {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) :
      IntegrableOn g (convexHull ℝ (range w)) μHE[m] := by
    have hK : IsCompact (convexHull ℝ (range w)) := (finite_range w).isCompact_convexHull (𝕜 := ℝ)
    refine IntegrableOn.of_bound ?_ hg.aestronglyMeasurable.restrict
      (hK.exists_bound_of_continuousOn hg.continuousOn).choose
      (ae_restrict_of_forall_mem hK.measurableSet
        (hK.exists_bound_of_continuousOn hg.continuousOn).choose_spec)
    rw [euclideanHausdorffMeasure_convexHull_range]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_cornerSet m 1).measure_lt_top
  have hl (p : ι → ℕ) : ∃ l : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ, ∀ x, l x = ∑ j, (p j : ℝ) * x j :=
    ⟨innerₛₗ ℝ (WithLp.toLp 2 fun j ↦ (p j : ℝ)), fun x ↦ by simp [PiLp.inner_apply, mul_comm]⟩
  rw [eval_simplexPoly]
  simp_rw [eval_eq_sum_pow_linear]
  rw [integral_finsetSum _ fun α _ ↦ hint (by fun_prop), mul_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint (by fun_prop), mul_sum, mul_sum,
    mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  obtain ⟨l, hl⟩ := hl p
  simp_rw [integral_const_mul, ← hl]
  rw [setIntegral_convexHull_linear_pow, normDet_edgeMap_eq, Fintype.card_fin,
    ← Nat.add_assoc, Nat.add_sub_cancel]
  have h0 : ((∑ j, α j)! : ℝ) ≠ 0 := by positivity
  have h1 : ((∑ j, α j + m)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The integral of a polynomial over a simplex** `Δ` with the vertices `w 0, …, w m`, by the
values of linear forms at the vertices:

`∫_Δ f = ∑_α c_α / |α|! ∑_{p ≤ α} (-1)^(|α| - |p|) (∏ j, (α j).choose (p j))
  m! vol(Δ) |α|! / (|α| + m)! ∑_{|k| = |α|} ∏ i, ⟨p, w i⟩^(k i)`,

the formula of the proof of Theorem 2.5 of arXiv:2304.14239 for one simplex. -/
theorem setIntegral_convexHull_eval [DecidableEq ι] (w : Fin (m + 1) → EuclideanSpace ℝ ι)
    (f : MvPolynomial ι ℝ) :
    ∫ x in convexHull ℝ (range w), MvPolynomial.eval x.ofLp f ∂μHE[m] =
      ∑ α ∈ f.support, f.coeff α / (∑ j, α j)! * ∑ p ∈ Finset.Iic ⇑α, (powerCoeff α p : ℝ) *
        (m ! * μHE[m].real (convexHull ℝ (range w)) * ((∑ j, α j)! / (∑ j, α j + m)!) *
          ∑ k ∈ univ.piAntidiag (∑ j, α j), ∏ i, (∑ j, (p j : ℝ) * w i j) ^ k i) := by
  rw [setIntegral_convexHull_eval_eq_simplexPoly, eval_simplexPoly, normDet_edgeMap_eq, mul_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_fin, ← Nat.add_assoc, Nat.add_sub_cancel]
  have h0 : ((∑ j, α j)! : ℝ) ≠ 0 := by positivity
  have h1 : ((∑ j, α j + m)! : ℝ) ≠ 0 := by positivity
  field_simp

end Polynomial

end TopComb.PolytopeSections
