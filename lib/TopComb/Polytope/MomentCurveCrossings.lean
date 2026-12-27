module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import TopComb.Polytope.Cyclic

/-!
# The moment curve and hyperplanes

A hyperplane `{x | ℓ x = c}` of `ℝ^D` meets the moment curve `t ↦ (t, t², …, t^D)` in the roots of a
nonzero polynomial of degree at most `D`.

* `TopComb.Polytope.finite_momentPt_mem_hyperplane`,
  `TopComb.Polytope.ncard_momentPt_mem_hyperplane_le`: **there are at most `D` common points**.
* `TopComb.Polytope.deriv_momentPt_ne_zero_of_ncard_eq`: if there are `D` common points, then the
  curve is not tangent to the hyperplane at any of them.
* `TopComb.Polytope.exists_forall_mul_neg_of_ncard_eq`: **in this case the curve passes from one
  side of the hyperplane to the other at each common point**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 5.4.2.
-/

@[expose] public section

open Set Polynomial Topology

namespace TopComb.Polytope

/-- A polynomial with a root `r` and nonzero derivative at `r` changes its sign at `r`. -/
theorem exists_forall_eval_mul_eval_neg {q : ℝ[X]} {r : ℝ} (h0 : q.eval r = 0)
    (h1 : q.derivative.eval r ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (r - ε) r, ∀ u ∈ Ioo r (r + ε), q.eval s * q.eval u < 0 := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 (q.hasDerivAt r)).mul_const (q.derivative.eval r)
  have h3 : ∀ᶠ t in 𝓝[≠] r, 0 < slope (fun x => q.eval x) r t * q.derivative.eval r :=
    h2.eventually (lt_mem_nhds (mul_self_pos.2 h1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
  obtain ⟨ε, hε, h4⟩ := h3
  refine ⟨ε, hε, fun s hs u hu => ?_⟩
  have hs' := h4 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    hs.2.ne
  have hu' := h4 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    hu.1.ne'
  rw [slope_def_field, h0, sub_zero, div_mul_eq_mul_div] at hs' hu'
  have h5 : q.eval s * q.derivative.eval r < 0 := by
    by_contra hcon
    exact absurd hs' (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon)
      (sub_nonpos.2 hs.2.le)))
  have h6 : 0 < q.eval u * q.derivative.eval r := by
    have := (div_pos_iff_of_pos_right (sub_pos.2 hu.1)).1 hu'
    exact this
  have h7 : 0 < q.derivative.eval r * q.derivative.eval r := mul_self_pos.2 h1
  nlinarith [mul_neg_of_neg_of_pos h5 h6]

variable {D : ℕ} {ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} {c r : ℝ}

theorem setOf_momentPt_mem_eq (hℓ : ℓ ≠ 0) (c : ℝ) :
    {t | ℓ (momentPt D t) = c} = ((functionalPoly D ℓ c).roots.toFinset : Set ℝ) := by
  ext t
  rw [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots (functionalPoly_ne_zero hℓ c),
    IsRoot, eval_functionalPoly, sub_eq_zero]

/-- A hyperplane contains only finitely many points of the moment curve. -/
theorem finite_momentPt_mem_hyperplane (hℓ : ℓ ≠ 0) (c : ℝ) :
    {t | ℓ (momentPt D t) = c}.Finite := by
  rw [setOf_momentPt_mem_eq hℓ]
  exact Finset.finite_toSet _

/-- **A hyperplane of `ℝ^D` contains at most `D` points of the moment curve.** -/
theorem ncard_momentPt_mem_hyperplane_le (hℓ : ℓ ≠ 0) (c : ℝ) :
    {t | ℓ (momentPt D t) = c}.ncard ≤ D := by
  rw [setOf_momentPt_mem_eq hℓ, ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_functionalPoly_le ℓ c))

private theorem derivative_eval_ne_zero (hℓ : ℓ ≠ 0) (h : {t | ℓ (momentPt D t) = c}.ncard = D)
    (hr : ℓ (momentPt D r) = c) : (functionalPoly D ℓ c).derivative.eval r ≠ 0 := by
  have h0 := functionalPoly_ne_zero hℓ c
  rw [setOf_momentPt_mem_eq hℓ, ncard_coe_finset] at h
  have h1 : (functionalPoly D ℓ c).roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    refine (Multiset.toFinset_card_le _).antisymm ?_
    rw [h]
    exact (card_roots' _).trans (natDegree_functionalPoly_le ℓ c)
  have hroot : (functionalPoly D ℓ c).IsRoot r := by
    rw [IsRoot, eval_functionalPoly, hr, sub_self]
  intro h2
  have h3 := (one_lt_rootMultiplicity_iff_isRoot h0).2 ⟨hroot, h2⟩
  rw [← count_roots] at h3
  exact absurd (Multiset.nodup_iff_count_le_one.1 h1 r) (not_le.2 h3)

/-- If a hyperplane contains `D` points of the moment curve, then the curve is not tangent to the
hyperplane at any of these points. -/
theorem deriv_momentPt_ne_zero_of_ncard_eq (hℓ : ℓ ≠ 0)
    (h : {t | ℓ (momentPt D t) = c}.ncard = D) (hr : ℓ (momentPt D r) = c) :
    deriv (fun t => ℓ (momentPt D t)) r ≠ 0 := by
  have h1 : (fun t => ℓ (momentPt D t)) = fun t => (functionalPoly D ℓ c).eval t + c := by
    funext t
    rw [eval_functionalPoly, sub_add_cancel]
  rw [h1, ((functionalPoly D ℓ c).hasDerivAt r |>.add_const c).deriv]
  exact derivative_eval_ne_zero hℓ h hr

/-- **If a hyperplane contains `D` points of the moment curve, then the curve passes from one side
of the hyperplane to the other at each of these points.** -/
theorem exists_forall_mul_neg_of_ncard_eq (hℓ : ℓ ≠ 0)
    (h : {t | ℓ (momentPt D t) = c}.ncard = D) (hr : ℓ (momentPt D r) = c) :
    ∃ ε > 0, ∀ s ∈ Ioo (r - ε) r, ∀ u ∈ Ioo r (r + ε),
      (ℓ (momentPt D s) - c) * (ℓ (momentPt D u) - c) < 0 := by
  have h1 := exists_forall_eval_mul_eval_neg
    (by rw [eval_functionalPoly, hr, sub_self]) (derivative_eval_ne_zero hℓ h hr)
  simpa only [eval_functionalPoly] using h1

end TopComb.Polytope
