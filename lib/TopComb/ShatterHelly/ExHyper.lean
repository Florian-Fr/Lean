module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Convex.Basic

/-!
# Hyperplanes in general position

For a real number `t` let `H_t` be the hyperplane of the points `x` of `ℝ^(k+1)` with
`∑_j x_j t^j = t^(k+1)`. A point `x` lies on `H_t` if and only if `t` is a root of the monic
polynomial `T^(k+1) - ∑_j x_j T^j`. Hence no point lies on `k + 2` of these hyperplanes with
distinct parameters, and the points on `k` of them form an affine space on which the last
coordinate `x_k` takes every value. Together with the cylinders `{x | x_k ∈ L}` over finite sets
`L ⊆ ℝ` these hyperplanes give examples of families whose intersections are finite unions of
parallel affine subspaces.

## Main results

* `TopComb.ShatterHelly.card_le_of_mem_hyp`: a point lies on at most `k + 1` of the hyperplanes.
* `TopComb.ShatterHelly.exists_mem_hyp`: `k` of the hyperplanes meet every hyperplane `x_k = v`.
* `TopComb.ShatterHelly.convex_hyp`: the hyperplanes are convex.
* `TopComb.ShatterHelly.convex_hyp_inter`, `TopComb.ShatterHelly.convex_cyl_inter`: the
  intersections with the hyperplanes `x_k = v` are convex.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace TopComb.ShatterHelly

variable {k : ℕ}

/-- The hyperplane `H_t` of the points `x` with `∑_j x_j t^j = t^(k+1)`. -/
def hyp (k : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | ∑ j : Fin (k + 1), x j * t ^ (j : ℕ) = t ^ (k + 1)}

/-- The cylinder of the points whose last coordinate lies in `L`. -/
def cyl (k : ℕ) (L : Set ℝ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | x (Fin.last k) ∈ L}

/-- The last coordinate. -/
def lastCoord (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ := x (Fin.last k)

theorem continuous_lastCoord : Continuous (lastCoord k) := by
  unfold lastCoord
  fun_prop

/-- The polynomial `T^(k+1) - ∑_j x_j T^j` of a point. -/
def pointPoly (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ[X] :=
  X ^ (k + 1) - ∑ j : Fin (k + 1), C (x j) * X ^ (j : ℕ)

theorem eval_pointPoly (x : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ) :
    (pointPoly x).eval t = t ^ (k + 1) - ∑ j : Fin (k + 1), x j * t ^ (j : ℕ) := by
  simp [pointPoly, eval_finsetSum]

theorem coeff_pointPoly (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (pointPoly x).coeff (k + 1) = 1 := by
  rw [pointPoly, coeff_sub, coeff_X_pow_self, finsetSum_coeff]
  have : ∀ j : Fin (k + 1), (C (x j) * X ^ (j : ℕ)).coeff (k + 1) = 0 := fun j => by
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  simp [this]

theorem natDegree_pointPoly_le (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (pointPoly x).natDegree ≤ k + 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem pointPoly_ne_zero (x : EuclideanSpace ℝ (Fin (k + 1))) : pointPoly x ≠ 0 := by
  intro h
  have := coeff_pointPoly x
  rw [h, coeff_zero] at this
  exact zero_ne_one this

/-- **No point lies on `k + 2` of the hyperplanes.** If a point lies on all hyperplanes `H_t` with
`t` in a finite set `T`, then `T` has at most `k + 1` elements. -/
theorem card_le_of_mem_hyp {x : EuclideanSpace ℝ (Fin (k + 1))} {T : Finset ℝ}
    (h : ∀ t ∈ T, x ∈ hyp k t) : T.card ≤ k + 1 := by
  refine (card_le_degree_of_subset_roots fun t ht => ?_).trans (natDegree_pointPoly_le x)
  rw [mem_roots (pointPoly_ne_zero x), IsRoot, eval_pointPoly]
  have := h t ht
  simp only [hyp, Set.mem_ofPred_eq] at this
  rw [this, sub_self]

/-- **`k` hyperplanes meet in a line on which the last coordinate takes every value.** For a set
`T` of `k` real numbers and every `v`, some point with last coordinate `v` lies on all `H_t` with
`t ∈ T`. -/
theorem exists_mem_hyp {T : Finset ℝ} (hT : T.card = k) (v : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin (k + 1)), lastCoord k x = v ∧ ∀ t ∈ T, x ∈ hyp k t := by
  set M : Multiset ℝ := T.val + {v - ∑ t ∈ T, t} with hM
  set P : ℝ[X] := (M.map fun a => X - C a).prod with hP
  have hcard : Multiset.card M = k + 1 := by
    simp [hM, hT]
  have hdeg : P.natDegree = k + 1 := by
    rw [hP, natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hmonic : P.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hlead : P.coeff (k + 1) = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  have hnext : P.coeff k = -M.sum := by
    have := multiset_prod_X_sub_C_coeff_card_pred M (by omega)
    rwa [hcard, Nat.add_sub_cancel] at this
  refine ⟨WithLp.toLp 2 fun j => -P.coeff (j : ℕ), ?_, fun t ht => ?_⟩
  · simp [lastCoord, hnext, hM]
  · have hroot : P.eval t = 0 := by
      rw [hP, eval_multiset_prod]
      refine Multiset.prod_eq_zero ?_
      refine Multiset.mem_map.2 ⟨X - C t, Multiset.mem_map.2 ⟨t, ?_, rfl⟩, by simp⟩
      rw [hM]
      exact Multiset.mem_add.2 (Or.inl ht)
    rw [eval_eq_sum_range, hdeg, sum_range_succ, hlead, one_mul] at hroot
    simp only [hyp, Set.mem_ofPred_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j => -P.coeff j * t ^ j) (k + 1)]
    simp only [neg_mul, sum_neg_distrib]
    linarith

/-- The hyperplane `x_k = v` is convex. -/
theorem convex_lastCoord_preimage (v : ℝ) :
    Convex ℝ (lastCoord k ⁻¹' {v}) := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_preimage, Set.mem_singleton_iff, lastCoord] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
  rw [← add_mul, hab, one_mul]

/-- The hyperplane `H_t` is convex. -/
theorem convex_hyp (t : ℝ) : Convex ℝ (hyp k t) := by
  intro x hx y hy a b ha hb hab
  simp only [hyp, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum, hx, hy]
  rw [← add_mul, hab, one_mul]

/-- The intersection of a hyperplane `H_t` with a hyperplane `x_k = v` is convex. -/
theorem convex_hyp_inter (t v : ℝ) : Convex ℝ (hyp k t ∩ lastCoord k ⁻¹' {v}) :=
  (convex_hyp t).inter (convex_lastCoord_preimage v)

/-- The intersection of a cylinder with a hyperplane `x_k = v` is convex. -/
theorem convex_cyl_inter (L : Set ℝ) (v : ℝ) :
    Convex ℝ (cyl k L ∩ lastCoord k ⁻¹' {v}) := by
  by_cases hv : v ∈ L
  · have : cyl k L ∩ lastCoord k ⁻¹' {v} = lastCoord k ⁻¹' {v} := by
      ext x
      simp only [cyl, lastCoord, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, and_iff_right_iff_imp]
      rintro rfl
      exact hv
    rw [this]
    exact convex_lastCoord_preimage v
  · have : cyl k L ∩ lastCoord k ⁻¹' {v} = ∅ := by
      ext x
      simp only [cyl, lastCoord, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro h rfl
      exact hv h
    rw [this]
    exact convex_empty

end TopComb.ShatterHelly
