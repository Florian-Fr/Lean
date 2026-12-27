module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hyperplanes in general position from the moment curve

For `t ∈ ℝ` let `H_t = {x ∈ ℝ^d | x_0 + t x_1 + ⋯ + t^{d-1} x_{d-1} = t^d}`. A point `x` belongs to
`H_t` if and only if `t` is a root of the polynomial `X^d - ∑ x_k X^k`, so that a point belongs to
at most `d` of these hyperplanes and any at most `d` of them have a common point:

* `TopComb.momentHyperplane_inter_nonempty_iff`: the hyperplanes `H_t`, `t ∈ s`, have a common point
  if and only if `|s| ≤ d`.
* `TopComb.linearIndependent_momentNormal`: the normal vectors of any at most `d` of them are
  linearly independent, so that the intersection of `k ≤ d` of them has dimension `d - k`.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb

variable {d : ℕ}

/-- The normal vector `(1, t, …, t^{d-1})` of the hyperplane `H_t`. -/
def momentNormal (d : ℕ) (t : ℝ) : Fin d → ℝ := fun k => t ^ (k : ℕ)

/-- The hyperplane `{x | x_0 + t x_1 + ⋯ + t^{d-1} x_{d-1} = t^d}` of `ℝ^d`; it is empty for
`d = 0`. -/
def momentHyperplane (d : ℕ) (t : ℝ) : Set (Fin d → ℝ) := {x | momentNormal d t ⬝ᵥ x = t ^ d}

theorem mem_momentHyperplane {t : ℝ} {x : Fin d → ℝ} :
    x ∈ momentHyperplane d t ↔ ∑ k : Fin d, t ^ (k : ℕ) * x k = t ^ d :=
  Iff.rfl

theorem convex_momentHyperplane (t : ℝ) : Convex ℝ (momentHyperplane d t) := by
  intro x hx y hy a b _ _ hab
  simp only [momentHyperplane, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hx hy ⊢
  rw [hx, hy, ← add_mul, hab, one_mul]

/-- A point belongs to at most `d` of the hyperplanes. -/
theorem card_le_of_forall_mem_momentHyperplane {s : Finset ℝ} {x : Fin d → ℝ}
    (h : ∀ t ∈ s, x ∈ momentHyperplane d t) : #s ≤ d := by
  let q : ℝ[X] := ∑ k : Fin d, C (x k) * Polynomial.X ^ (k : ℕ)
  have hq : q.degree < d := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun k _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 k.2)
  have hmonic : (Polynomial.X ^ d - q).Monic := monic_X_pow_sub hq
  have hdeg : (Polynomial.X ^ d - q).natDegree = d := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  refine (card_le_card fun t ht => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' (Polynomial.X ^ d - q)).trans hdeg.le))
  rw [Multiset.mem_toFinset, mem_roots hmonic.ne_zero, IsRoot, eval_sub, sub_eq_zero]
  have := mem_momentHyperplane.1 (h t ht)
  simp only [q, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [← this]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- Any at most `d` of the hyperplanes have a common point. -/
theorem exists_forall_mem_momentHyperplane {s : Finset ℝ} (hs : #s ≤ d) :
    ∃ x, ∀ t ∈ s, x ∈ momentHyperplane d t := by
  let p : ℝ[X] := (∏ t ∈ s, (Polynomial.X - C t)) * Polynomial.X ^ (d - #s)
  have hmonic : p.Monic := (monic_prod_X_sub_C _ s).mul (monic_X_pow _)
  have hdeg : p.natDegree = d := by
    rw [(monic_prod_X_sub_C _ s).natDegree_mul (monic_X_pow _), natDegree_X_pow,
      natDegree_finsetProd_X_sub_C_eq_card]
    omega
  refine ⟨fun k => -p.coeff k, fun t ht => ?_⟩
  have h0 : p.eval t = 0 := by
    simp only [p, eval_mul, eval_prod]
    rw [prod_eq_zero ht (by simp), zero_mul]
  rw [eval_eq_sum_range, hdeg, sum_range_succ, ← hdeg, hmonic.coeff_natDegree, hdeg, one_mul,
    ← Fin.sum_univ_eq_sum_range (fun k => p.coeff k * t ^ k)] at h0
  rw [mem_momentHyperplane, eq_comm, ← sub_eq_zero, ← h0, add_comm, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- **The hyperplanes `H_t` are in general position**: finitely many of them have a common point if
and only if there are at most `d` of them. -/
theorem momentHyperplane_inter_nonempty_iff {s : Finset ℝ} :
    (⋂ t ∈ s, momentHyperplane d t).Nonempty ↔ #s ≤ d := by
  refine ⟨fun ⟨x, hx⟩ => card_le_of_forall_mem_momentHyperplane (Set.mem_iInter₂.1 hx), fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_forall_mem_momentHyperplane h
  exact ⟨x, Set.mem_iInter₂.2 hx⟩

/-- The normal vectors of any at most `d` of the hyperplanes `H_t` are linearly independent. -/
theorem linearIndependent_momentNormal {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ d)
    {t : ι → ℝ} (ht : Function.Injective t) :
    LinearIndependent ℝ fun i => momentNormal d (t i) := by
  let e := Fintype.equivFin ι
  have hdet : (Matrix.vandermonde (t ∘ e.symm)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.2 (ht.comp e.symm.injective)
  have hrows := Matrix.linearIndependent_row_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castLE hι)
  have h : LinearIndependent ℝ (f ∘ (fun i => momentNormal d (t i)) ∘ e.symm) := by
    convert hrows using 1
    ext j k
    simp [f, momentNormal, LinearMap.funLeft_apply, Matrix.vandermonde_apply]
  exact (linearIndependent_equiv e.symm).1 h.of_comp

end TopComb
