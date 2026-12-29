module

public import TopComb.RadonPartitions.Count
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import TopComb.RadonPartitions.Product

/-!
# Two families of points with one common Radon partition

Let `I` and `J` be sets with `n + 1` and `m + 1` elements. There are points `x_k ∈ ℝ^n` and
`y_k ∈ ℝ^m` for `k ∈ I ∪ J` such that `{I, J}` is the only partition of `I ∪ J` that is a Radon
partition for both families, see `exists_unique_common_partition`.

The points `x_i`, `i ∈ I`, are the vertices of a simplex and the points `x_j`, `j ∈ J`, lie in its
interior, with barycentric coordinates close to the center. For the points `y_k` the roles of `I`
and `J` are interchanged, and the deviations from the center are the opposite ones. If they are
small, then a common Radon partition different from `{I, J}` would give a solution of a linear
system for the matrix `1 / (x_i + y_j)` that has only the zero solution.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset Module Polynomial

namespace TopComb.RadonPartitions

section Cauchy

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}

/-- A linear system for a Cauchy matrix. -/
theorem eq_zero_of_cauchy {S : Finset ι} {T : Finset κ} (hcard : #T ≤ #S)
    (hx : Function.Injective x) (hy : Function.Injective y) (hx0 : ∀ i, 0 < x i)
    (hy0 : ∀ j, 0 < y j) {l : κ → ℝ} {β : ℝ} (hl : ∑ j ∈ T, l j = 0)
    (h : ∀ i ∈ S, β + ∑ j ∈ T, l j / (x i + y j) = 0) : ∀ j ∈ T, l j = 0 := by
  classical
  intro j₀ hj₀
  have hT : 0 < #T := card_pos.2 ⟨j₀, hj₀⟩
  obtain ⟨S', hS', hSc⟩ := exists_subset_card_eq hcard
  let P : ℝ[X] := ∏ j ∈ T, (X - C (-y j))
  let Q : ℝ[X] := ∏ i ∈ S', (X - C (x i))
  let L : κ → ℝ[X] := fun j ↦ ∏ k ∈ T.erase j, (X - C (-y k))
  let R : ℝ[X] := C β * P + ∑ j ∈ T, C (l j) * L j
  have hL : ∀ j ∈ T, (L j).Monic ∧ (L j).natDegree = #T - 1 := fun j hj ↦
    ⟨monic_prod_X_sub_C _ _, by rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hj]⟩
  have hP : P.Monic ∧ P.natDegree = #T :=
    ⟨monic_prod_X_sub_C _ _, natDegree_finsetProd_X_sub_C_eq_card _ _⟩
  have hQ : Q.Monic ∧ Q.natDegree = #T :=
    ⟨monic_prod_X_sub_C _ _, by rw [natDegree_finsetProd_X_sub_C_eq_card, hSc]⟩
  -- The polynomial `R - β Q` has small degree and vanishes at the points `x i`.
  have hdeg : (R - C β * Q).degree < #T := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    simp only [R, coeff_sub, coeff_add, coeff_C_mul, finsetSum_coeff]
    have h1 : P.coeff m = Q.coeff m := by
      obtain rfl | hm := hm.eq_or_lt
      · have h2 := hP.1.coeff_natDegree
        have h3 := hQ.1.coeff_natDegree
        rw [hP.2] at h2
        rw [hQ.2] at h3
        rw [h2, h3]
      · rw [coeff_eq_zero_of_natDegree_lt (hP.2.trans_lt hm),
          coeff_eq_zero_of_natDegree_lt (hQ.2.trans_lt hm)]
    rw [h1, sum_eq_zero fun j hj ↦ ?_]
    · ring
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(hL j hj).2]; lia), mul_zero]
  have hprod : ∀ j ∈ T, ∀ z, (X - C (-y j)).eval z * (L j).eval z = P.eval z := fun j hj z ↦ by
    rw [← eval_mul]
    exact congrArg (eval z) (mul_prod_erase T (fun j ↦ X - C (-y j)) hj)
  have hRQ : R - C β * Q = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (S'.image x)
      (by rwa [card_image_of_injective _ hx, hSc]) fun z hz ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have h1 : Q.eval (x i) = 0 := by
      simp only [Q, eval_prod]
      exact prod_eq_zero hi (by simp)
    have h2 : R.eval (x i) = P.eval (x i) * (β + ∑ j ∈ T, l j / (x i + y j)) := by
      simp only [R, eval_add, eval_mul, eval_C, eval_finsetSum, mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun j hj ↦ ?_
        rw [← hprod j hj]
        have := hx0 i
        have := hy0 j
        simp only [eval_sub, eval_X, eval_C, sub_neg_eq_add]
        field_simp
    rw [eval_sub, eval_mul, h1, h2, h i (hS' hi), mul_zero, mul_zero, sub_zero]
  -- The second coefficient shows that `β = 0`.
  have hβ : β = 0 := by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff (#T - 1)) hRQ
    have h2 : Q.coeff (#T - 1) = -∑ i ∈ S', x i := by
      rw [← hSc]
      exact prod_X_sub_C_coeff_card_pred S' x (hSc ▸ hT)
    have h3 : P.coeff (#T - 1) = -∑ j ∈ T, -y j := prod_X_sub_C_coeff_card_pred T _ hT
    have h4 : ∀ j ∈ T, (L j).coeff (#T - 1) = 1 := fun j hj ↦ by
      rw [← (hL j hj).2]
      exact (hL j hj).1.coeff_natDegree
    simp only [R, coeff_sub, coeff_add, coeff_C_mul, finsetSum_coeff, coeff_zero, h2, h3] at h1
    have h8 : ∑ j ∈ T, l j * (L j).coeff (#T - 1) = 0 :=
      (sum_congr rfl fun j hj ↦ by rw [h4 j hj, mul_one]).trans hl
    rw [h8, sum_neg_distrib] at h1
    have h5 : 0 < ∑ j ∈ T, y j := sum_pos (fun j _ ↦ hy0 j) ⟨j₀, hj₀⟩
    have h6 : 0 ≤ ∑ i ∈ S', x i := sum_nonneg fun i _ ↦ (hx0 i).le
    have h7 : β * (∑ j ∈ T, y j + ∑ i ∈ S', x i) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h7).resolve_right (by positivity)
  have h1 := congrArg (eval (-y j₀)) hRQ
  simp only [R, hβ, C_0, zero_mul, zero_add, sub_zero, eval_finsetSum, eval_mul, eval_C,
    eval_zero] at h1
  rw [sum_eq_single_of_mem j₀ hj₀ fun j hj hne ↦ ?_] at h1
  · refine (mul_eq_zero.1 h1).resolve_right ?_
    simp only [L, eval_prod, prod_ne_zero_iff, mem_erase, eval_sub, eval_X, eval_C]
    rintro k ⟨hk, -⟩ h0
    exact hk (hy (by linarith))
  · rw [show (L j).eval (-y j₀) = 0 from ?_, mul_zero]
    simp only [L, eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨hne.symm, hj₀⟩) (by simp)

variable [Fintype ι] [Fintype κ]

/-- The limit case of the sign conditions has only the zero solution. -/
theorem eq_zero_or_eq_zero_of_cauchy (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, 0 < x i) (hy0 : ∀ j, 0 < y j) {a : ι → ℝ} {l : κ → ℝ} {α β : ℝ}
    (ha : ∑ i, a i = 0) (hl : ∑ j, l j = 0)
    (h1 : ∀ i, a i * (β + ∑ j, l j / (x i + y j)) ≤ 0)
    (h2 : ∀ j, l j * (α - ∑ i, a i / (x i + y j)) ≤ 0) : a = 0 ∨ l = 0 := by
  classical
  have hs1 : ∑ i, a i * (β + ∑ j, l j / (x i + y j)) = ∑ i, ∑ j, a i * l j / (x i + y j) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, ha, zero_mul, zero_add, mul_sum, mul_div_assoc]
  have hs2 : ∑ j, l j * (α - ∑ i, a i / (x i + y j)) = -∑ i, ∑ j, a i * l j / (x i + y j) := by
    rw [sum_comm (γ := ι)]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hl, zero_mul, zero_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  have h3 := sum_nonpos fun i (_ : i ∈ univ) ↦ h1 i
  have h4 := sum_nonpos fun j (_ : j ∈ univ) ↦ h2 j
  have h5 : ∑ i, ∑ j, a i * l j / (x i + y j) = 0 := by linarith
  have h1' : ∀ i, a i * (β + ∑ j, l j / (x i + y j)) = 0 := fun i ↦
    (sum_eq_zero_iff_of_nonpos fun i _ ↦ h1 i).1 (hs1.trans h5) i (mem_univ i)
  have h2' : ∀ j, l j * (α - ∑ i, a i / (x i + y j)) = 0 := fun j ↦
    (sum_eq_zero_iff_of_nonpos fun j _ ↦ h2 j).1 (hs2.trans (by rw [h5, neg_zero])) j (mem_univ j)
  let S := univ.filter fun i ↦ a i ≠ 0
  let T := univ.filter fun j ↦ l j ≠ 0
  have hS : ∀ i ∉ S, a i = 0 := fun i hi ↦ by simpa [S] using hi
  have hT : ∀ j ∉ T, l j = 0 := fun j hj ↦ by simpa [T] using hj
  rcases le_total (#T) (#S) with hc | hc
  · right
    have := eq_zero_of_cauchy (β := β) (l := l) hc hx hy hx0 hy0
      (by rw [sum_subset (subset_univ T) fun j _ hj ↦ hT j hj, hl]) fun i hi ↦ by
        rw [sum_subset (subset_univ T) fun j _ hj ↦ by rw [hT j hj, zero_div]]
        exact (mul_eq_zero.1 (h1' i)).resolve_left (mem_filter.1 hi).2
    ext j
    by_cases hj : j ∈ T
    · exact this j hj
    · exact hT j hj
  · left
    have := eq_zero_of_cauchy (β := -α) (l := a) hc hy hx hy0 hx0
      (by rw [sum_subset (subset_univ S) fun i _ hi ↦ hS i hi, ha]) fun j hj ↦ by
        rw [sum_subset (subset_univ S) fun i _ hi ↦ by rw [hS i hi, zero_div]]
        have h6 := (mul_eq_zero.1 (h2' j)).resolve_left (mem_filter.1 hj).2
        rw [sum_congr rfl fun i _ ↦ by rw [add_comm (y j)]]
        linarith
    ext i
    by_cases hi : i ∈ S
    · exact this i hi
    · exact hS i hi

omit [Fintype ι] in
/-- A sum with positive weights of numbers `l j ≤ 0`, not all zero, is negative. -/
theorem sum_mul_neg {l w : κ → ℝ} (hw : ∀ j, 0 < w j) (hl : ∀ j, l j ≤ 0) (hl0 : l ≠ 0) :
    ∑ j, l j * w j < 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hl0
  exact sum_neg' (fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hl j) (hw j).le)
    ⟨j, mem_univ j, mul_neg_of_neg_of_pos (lt_of_le_of_ne (hl j) hj) (hw j)⟩

/-- The vectors `a` and `l` have constant and opposite signs. -/
def HasOppositeSigns (a : ι → ℝ) (l : κ → ℝ) : Prop :=
  ((∀ i, 0 ≤ a i) ∧ ∀ j, l j ≤ 0) ∨ ((∀ i, a i ≤ 0) ∧ ∀ j, 0 ≤ l j)

omit [Fintype ι] in
/-- If the numbers `l j` have constant sign, then the sign conditions determine the signs of the
numbers `a i`. -/
theorem hasOppositeSigns_of_forall {a : ι → ℝ} {l : κ → ℝ} {G : ι → κ → ℝ} (hG : ∀ i j, 0 < G i j)
    (hl0 : l ≠ 0) (h : ∀ i, a i * ∑ j, l j * G i j ≤ 0) (hl : (∀ j, l j ≤ 0) ∨ ∀ j, 0 ≤ l j) :
    HasOppositeSigns a l := by
  rcases hl with hl | hl
  · exact .inl ⟨fun i ↦ by_contra fun hi ↦ absurd (h i) (not_le.2
      (mul_pos_of_neg_of_neg (not_le.1 hi) (sum_mul_neg (hG i) hl hl0))), hl⟩
  · refine .inr ⟨fun i ↦ by_contra fun hi ↦ absurd (h i) (not_le.2 (mul_pos (not_le.1 hi) ?_)), hl⟩
    have := sum_mul_neg (hG i) (l := -l) (fun j ↦ by simpa using hl j) (neg_ne_zero.2 hl0)
    simpa [sum_neg_distrib] using this

omit [Fintype ι] [Fintype κ] in
theorem HasOppositeSigns.symm {a : ι → ℝ} {l : κ → ℝ} (h : HasOppositeSigns l a) :
    HasOppositeSigns a l := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr ⟨h2, h1⟩
  · exact .inl ⟨h2, h1⟩

/-- For small `δ > 0` the sign conditions for the matrices `1 ± δ / (x_i + y_j)` are satisfied only
by vectors with constant and opposite signs. -/
theorem exists_forall_hasOppositeSigns (hx : Function.Injective x) (hy : Function.Injective y)
    (hx0 : ∀ i, 0 < x i) (hy0 : ∀ j, 0 < y j) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, δ / (x i + y j) < 1) ∧ ∀ (a : ι → ℝ) (l : κ → ℝ), a ≠ 0 → l ≠ 0 →
      (∀ i, a i * ∑ j, l j * (1 + δ / (x i + y j)) ≤ 0) →
      (∀ j, l j * ∑ i, a i * (1 - δ / (x i + y j)) ≤ 0) → HasOppositeSigns a l := by
  classical
  let D : ℝ := ∑ i, ∑ j, 1 / (x i + y j)
  have hxy : ∀ i j, 0 < x i + y j := fun i j ↦ add_pos (hx0 i) (hy0 j)
  have hD0 : 0 ≤ D := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ (one_div_pos.2 (hxy i j)).le
  have hDi : ∀ i, ∑ j, 1 / (x i + y j) ≤ D := fun i ↦
    single_le_sum (f := fun i ↦ ∑ j, 1 / (x i + y j))
      (fun i _ ↦ sum_nonneg fun j _ ↦ (one_div_pos.2 (hxy i j)).le) (mem_univ i)
  have hDj : ∀ j, ∑ i, 1 / (x i + y j) ≤ D := fun j ↦ by
    have : D = ∑ j, ∑ i, 1 / (x i + y j) := sum_comm
    rw [this]
    exact single_le_sum (f := fun j ↦ ∑ i, 1 / (x i + y j))
      (fun j _ ↦ sum_nonneg fun i _ ↦ (one_div_pos.2 (hxy i j)).le) (mem_univ j)
  have hDij : ∀ i j, 1 / (x i + y j) ≤ D := fun i j ↦
    (single_le_sum (f := fun j ↦ 1 / (x i + y j)) (fun j _ ↦ (one_div_pos.2 (hxy i j)).le)
      (mem_univ j)).trans (hDi i)
  let δ : ℕ → ℝ := fun k ↦ 1 / (D + 1) * (1 / ((k : ℝ) + 1))
  have hδ0 : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ1 : ∀ k i j, δ k / (x i + y j) < 1 := fun k i j ↦ by
    have h1 : δ k ≤ 1 / (D + 1) := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc δ k / (x i + y j) = δ k * (1 / (x i + y j)) := by ring
      _ ≤ 1 / (D + 1) * D := mul_le_mul h1 (hDij i j) (one_div_pos.2 (hxy i j)).le (by positivity)
      _ < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]
        linarith
  by_contra! hno
  -- Solutions for a sequence of parameters, normalized.
  have hsol : ∀ k, ∃ (a : ι → ℝ) (l : κ → ℝ) (α β : ℝ), ‖a‖ = 1 ∧ ‖l‖ = 1 ∧ |α| ≤ D ∧ |β| ≤ D ∧
      ∑ i, a i = δ k * α ∧ ∑ j, l j = δ k * β ∧
      (∀ i, a i * (β + ∑ j, l j / (x i + y j)) ≤ 0) ∧
      ∀ j, l j * (α - ∑ i, a i / (x i + y j)) ≤ 0 := by
    intro k
    obtain ⟨a', l', ha0, hl0, h1, h2, h3⟩ := hno (δ k) (hδ0 k) (hδ1 k)
    have ha := norm_pos_iff.2 ha0
    have hl := norm_pos_iff.2 hl0
    let a := ‖a'‖⁻¹ • a'
    let l := ‖l'‖⁻¹ • l'
    have ha1 : ‖a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    have hl1 : ‖l‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl.ne']
    have hG1 : ∀ i j, 0 < 1 + δ k / (x i + y j) := fun i j ↦
      add_pos one_pos (div_pos (hδ0 k) (hxy i j))
    have hG2 : ∀ j i, 0 < 1 - δ k / (x i + y j) := fun j i ↦ sub_pos.2 (hδ1 k i j)
    have h1' : ∀ i, a i * ∑ j, l j * (1 + δ k / (x i + y j)) ≤ 0 := fun i ↦ by
      have : a i * ∑ j, l j * (1 + δ k / (x i + y j)) =
          (‖a'‖⁻¹ * ‖l'‖⁻¹) * (a' i * ∑ j, l' j * (1 + δ k / (x i + y j))) := by
        simp only [a, l, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
        ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h1 i)
    have h2' : ∀ j, l j * ∑ i, a i * (1 - δ k / (x i + y j)) ≤ 0 := fun j ↦ by
      have : l j * ∑ i, a i * (1 - δ k / (x i + y j)) =
          (‖a'‖⁻¹ * ‖l'‖⁻¹) * (l' j * ∑ i, a' i * (1 - δ k / (x i + y j))) := by
        simp only [a, l, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
        ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h2 j)
    have h3' : ¬ HasOppositeSigns a l := fun h ↦ h3 (by
      refine h.imp (fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩) fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · exact (mul_nonneg_iff_of_pos_left (inv_pos.2 ha)).1 (h.1 i)
      · exact nonpos_of_mul_nonpos_right (h.2 j) (inv_pos.2 hl)
      · exact nonpos_of_mul_nonpos_right (h.1 i) (inv_pos.2 ha)
      · exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hl)).1 (h.2 j))
    have ha0' : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha1]; exact one_ne_zero)
    have hl0' : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl1]; exact one_ne_zero)
    let α := (∑ i, a i) / δ k
    let β := (∑ j, l j) / δ k
    have hα : ∑ i, a i = δ k * α := (mul_div_cancel₀ _ (hδ0 k).ne').symm
    have hβ : ∑ j, l j = δ k * β := (mul_div_cancel₀ _ (hδ0 k).ne').symm
    have hs1 : ∀ i, ∑ j, l j * (1 + δ k / (x i + y j)) =
        δ k * (β + ∑ j, l j / (x i + y j)) := fun i ↦ by
      simp only [mul_add, mul_one, sum_add_distrib, hβ, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∀ j, ∑ i, a i * (1 - δ k / (x i + y j)) =
        δ k * (α - ∑ i, a i / (x i + y j)) := fun j ↦ by
      simp only [mul_sub, mul_one, sum_sub_distrib, hα, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ ↦ by ring
    have hb1 : ∀ i, |∑ j, l j / (x i + y j)| ≤ D := fun i ↦ by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun j _ ↦ ?_) (hDi i))
      rw [abs_div, abs_of_pos (hxy i j)]
      exact div_le_div_of_nonneg_right (hl1 ▸ norm_le_pi_norm l j) (hxy i j).le
    have hb2 : ∀ j, |∑ i, a i / (x i + y j)| ≤ D := fun j ↦ by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ ↦ ?_) (hDj j))
      rw [abs_div, abs_of_pos (hxy i j)]
      exact div_le_div_of_nonneg_right (ha1 ▸ norm_le_pi_norm a i) (hxy i j).le
    refine ⟨a, l, α, β, ha1, hl1, ?_, ?_, hα, hβ, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_contra! hα'
      refine h3' (hasOppositeSigns_of_forall hG1 hl0' h1' ?_)
      rcases lt_abs.1 hα' with h | h
      · refine .inl fun j ↦ nonpos_of_mul_nonpos_left (h2' j) ?_
        rw [hs2]
        exact mul_pos (hδ0 k) (by linarith [(abs_le.1 (hb2 j)).2])
      · refine .inr fun j ↦ nonneg_of_mul_nonpos_left (h2' j) ?_
        rw [hs2]
        exact mul_neg_of_pos_of_neg (hδ0 k) (by linarith [(abs_le.1 (hb2 j)).1])
    · by_contra! hβ'
      refine h3' (hasOppositeSigns_of_forall hG2 ha0' h2' ?_).symm
      rcases lt_abs.1 hβ' with h | h
      · refine .inl fun i ↦ nonpos_of_mul_nonpos_left (h1' i) ?_
        rw [hs1]
        exact mul_pos (hδ0 k) (by linarith [(abs_le.1 (hb1 i)).1])
      · refine .inr fun i ↦ nonneg_of_mul_nonpos_left (h1' i) ?_
        rw [hs1]
        exact mul_neg_of_pos_of_neg (hδ0 k) (by linarith [(abs_le.1 (hb1 i)).2])
    · have := h1' i
      rw [hs1, mul_left_comm] at this
      exact nonpos_of_mul_nonpos_right this (hδ0 k)
    · have := h2' j
      rw [hs2, mul_left_comm] at this
      exact nonpos_of_mul_nonpos_right this (hδ0 k)
  choose a l α β ha hl hα hβ hsa hsl h1 h2 using hsol
  -- A limit of these solutions.
  have hK : IsCompact ((Metric.sphere (0 : ι → ℝ) 1 ×ˢ Metric.sphere (0 : κ → ℝ) 1) ×ˢ
      (Set.Icc (-D) D ×ˢ Set.Icc (-D) D)) :=
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨⟨a₀, l₀⟩, α₀, β₀⟩, ⟨⟨ha₀, hl₀⟩, -⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun k ↦ ((a k, l k), α k, β k)) fun k ↦
      ⟨⟨by simpa using ha k, by simpa using hl k⟩, abs_le.1 (hα k), abs_le.1 (hβ k)⟩
  have hδlim : Filter.Tendsto (fun k ↦ δ (φ k)) Filter.atTop (nhds 0) := by
    have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (D + 1))
    rw [mul_zero] at h5
    exact h5.comp hφ.tendsto_atTop
  have hla := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hll := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hlα := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hlβ := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hlai := fun i ↦ ((continuous_apply i).continuousAt (x := a₀)).tendsto.comp hla
  have hllj := fun j ↦ ((continuous_apply j).continuousAt (x := l₀)).tendsto.comp hll
  have hsa0 : ∑ i, a₀ i = 0 := by
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun i _ ↦ hlai i) ?_
    have := hδlim.mul hlα
    rw [zero_mul] at this
    exact this.congr fun k ↦ (hsa (φ k)).symm
  have hsl0 : ∑ j, l₀ j = 0 := by
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun j _ ↦ hllj j) ?_
    have := hδlim.mul hlβ
    rw [zero_mul] at this
    exact this.congr fun k ↦ (hsl (φ k)).symm
  have h1₀ : ∀ i, a₀ i * (β₀ + ∑ j, l₀ j / (x i + y j)) ≤ 0 := fun i ↦
    le_of_tendsto' ((hlai i).mul (hlβ.add (tendsto_finsetSum univ fun j _ ↦
      (hllj j).div_const (x i + y j)))) fun k ↦ h1 (φ k) i
  have h2₀ : ∀ j, l₀ j * (α₀ - ∑ i, a₀ i / (x i + y j)) ≤ 0 := fun j ↦
    le_of_tendsto' ((hllj j).mul (hlα.sub (tendsto_finsetSum univ fun i _ ↦
      (hlai i).div_const (x i + y j)))) fun k ↦ h2 (φ k) j
  rcases eq_zero_or_eq_zero_of_cauchy hx hy hx0 hy0 hsa0 hsl0 h1₀ h2₀ with rfl | rfl
  · simp at ha₀
  · simp at hl₀

end Cauchy

section Configuration

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

/-- An affine dependence between the vertices `b i` of a simplex and points with given barycentric
coordinates is determined by the coefficients of these points. -/
theorem add_sum_mul_eq_zero {b : ι → E} (hb : AffineIndependent ℝ b) {c : ι → κ → ℝ}
    (hc : ∀ j, ∑ i, c i j = 1) {w : ι → ℝ} {w' : κ → ℝ} (hw : ∑ i, w i + ∑ j, w' j = 0)
    (hw' : ∑ i, w i • b i + ∑ j, w' j • ∑ i, c i j • b i = 0) (i : ι) :
    w i + ∑ j, w' j * c i j = 0 := by
  have h1 : ∑ i, (w i + ∑ j, w' j * c i j) = 0 := by
    rw [sum_add_distrib, sum_comm]
    simpa only [← mul_sum, hc, mul_one] using hw
  refine (affineIndependent_iff_of_fintype ℝ b).1 hb (fun i ↦ w i + ∑ j, w' j * c i j) h1 ?_ i
  rw [weightedVSub_eq_linear_combination _ h1]
  simp only [add_smul, sum_add_distrib, sum_smul, mul_smul]
  rw [sum_comm]
  simpa only [smul_sum] using hw'

variable [AddCommGroup F] [Module ℝ F]

/-- The signs of an affine dependence are determined by a partition. -/
theorem mul_nonneg_of_dependence {ι : Type*} {A : Finset ι} {w v : ι → ℝ} (h1 : ∀ k ∈ A, 0 ≤ w k)
    (h2 : ∀ k ∉ A, w k ≤ 0) (h3 : ∀ k ∈ A, 0 ≤ v k) (h4 : ∀ k ∉ A, v k ≤ 0) (k : ι) :
    0 ≤ w k * v k := by
  classical
  by_cases hk : k ∈ A
  · exact mul_nonneg (h1 k hk) (h3 k hk)
  · exact mul_nonneg_of_nonpos_of_nonpos (h2 k hk) (h4 k hk)

/-- **Two families with one common Radon partition**: let `I` and `J` have `n + 1` and `m + 1`
elements, where `n` and `m` are the dimensions of `E` and `F`. There are points `x k` in `E` and
`y k` in `F`, for `k` in the disjoint union of `I` and `J`, such that no partition except `{I, J}`
is a Radon partition for both families. -/
theorem exists_unique_common_partition [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ (x : Fin (finrank ℝ E + 1) ⊕ Fin (finrank ℝ F + 1) → E)
      (y : Fin (finrank ℝ E + 1) ⊕ Fin (finrank ℝ F + 1) → F),
      ∀ A, IsRadonPart x A → IsRadonPart y A →
        ((∀ i, .inl i ∈ A) ∧ ∀ j, .inr j ∉ A) ∨ ((∀ i, .inl i ∉ A) ∧ ∀ j, .inr j ∈ A) := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (finrank ℝ E + 1)) (k := ℝ) (P := E) (by simp)
  obtain ⟨b'⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (finrank ℝ F + 1)) (k := ℝ) (P := F) (by simp)
  let ξ : ∀ n, Fin n → ℝ := fun n i ↦ (i : ℕ) + 1
  have hξ : ∀ n, Function.Injective (ξ n) := fun n i j h ↦
    Fin.ext (by exact_mod_cast add_right_cancel h)
  have hξ0 : ∀ n i, 0 < ξ n i := fun n i ↦ by positivity
  obtain ⟨δ, hδ, hδ1, hsign⟩ := exists_forall_hasOppositeSigns
    (hξ (finrank ℝ E + 1)) (hξ (finrank ℝ F + 1)) (hξ0 _) (hξ0 _)
  let G : Fin (finrank ℝ E + 1) → Fin (finrank ℝ F + 1) → ℝ := fun i j ↦ 1 + δ / (ξ _ i + ξ _ j)
  let G' : Fin (finrank ℝ E + 1) → Fin (finrank ℝ F + 1) → ℝ := fun i j ↦ 1 - δ / (ξ _ i + ξ _ j)
  have hG : ∀ i j, 0 < G i j := fun i j ↦
    add_pos one_pos (div_pos hδ (add_pos (hξ0 _ i) (hξ0 _ j)))
  have hG' : ∀ i j, 0 < G' i j := fun i j ↦ sub_pos.2 (hδ1 i j)
  let r : Fin (finrank ℝ F + 1) → ℝ := fun j ↦ ∑ i, G i j
  let q : Fin (finrank ℝ E + 1) → ℝ := fun i ↦ ∑ j, G' i j
  have hr : ∀ j, 0 < r j := fun j ↦ sum_pos (fun i _ ↦ hG i j) univ_nonempty
  have hq : ∀ i, 0 < q i := fun i ↦ sum_pos (fun j _ ↦ hG' i j) univ_nonempty
  refine ⟨Sum.elim b fun j ↦ ∑ i, (G i j / r j) • b i,
    Sum.elim (fun i ↦ ∑ j, (G' i j / q i) • b' j) b', fun A hA hA' ↦ ?_⟩
  obtain ⟨w, hw0, hws, hwx, hwA, hwA'⟩ := hA.exists_dependence
  obtain ⟨v, hv0, hvs, hvy, hvA, hvA'⟩ := hA'.exists_dependence
  rw [Fintype.sum_sum_type] at hws hwx hvs hvy
  simp only [Sum.elim_inl, Sum.elim_inr] at hwx hvy
  have hwv := mul_nonneg_of_dependence hwA hwA' hvA hvA'
  let l : Fin (finrank ℝ F + 1) → ℝ := fun j ↦ w (.inr j) / r j
  let a : Fin (finrank ℝ E + 1) → ℝ := fun i ↦ v (.inl i) / q i
  have hw1 : ∀ i, w (.inl i) = -∑ j, l j * G i j := fun i ↦ by
    have := add_sum_mul_eq_zero b.ind (c := fun i j ↦ G i j / r j)
      (fun j ↦ by rw [← sum_div]; exact div_self (hr j).ne') hws hwx i
    rw [eq_neg_iff_add_eq_zero, ← this]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  have hv1 : ∀ j, v (.inr j) = -∑ i, a i * G' i j := fun j ↦ by
    have := add_sum_mul_eq_zero b'.ind (c := fun j i ↦ G' i j / q i)
      (fun i ↦ by rw [← sum_div]; exact div_self (hq i).ne') ((add_comm _ _).trans hvs)
      ((add_comm _ _).trans hvy) j
    rw [eq_neg_iff_add_eq_zero, ← this]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  have hl0 : l ≠ 0 := fun h ↦ hw0 (by
    ext (i | j)
    · rw [hw1, h]
      simp
    · exact (div_eq_zero_iff.1 (congrFun h j)).resolve_right (hr j).ne')
  have ha0 : a ≠ 0 := fun h ↦ hv0 (by
    ext (i | j)
    · exact (div_eq_zero_iff.1 (congrFun h i)).resolve_right (hq i).ne'
    · rw [hv1, h]
      simp)
  have h1 : ∀ i, a i * ∑ j, l j * G i j ≤ 0 := fun i ↦ by
    have h2 := div_nonneg (hwv (.inl i)) (hq i).le
    rw [hw1] at h2
    have h3 : a i * ∑ j, l j * G i j = -(-(∑ j, l j * G i j) * v (.inl i) / q i) := by ring
    linarith
  have h2 : ∀ j, l j * ∑ i, a i * G' i j ≤ 0 := fun j ↦ by
    have h2 := div_nonneg (hwv (.inr j)) (hr j).le
    rw [hv1] at h2
    have h3 : l j * ∑ i, a i * G' i j = -(w (.inr j) * -(∑ i, a i * G' i j) / r j) := by ring
    linarith
  have hneg : ∀ {κ : Type} [Fintype κ] {f g : κ → ℝ}, (∀ j, 0 < g j) → (∀ j, 0 ≤ f j) → f ≠ 0 →
      0 < ∑ j, f j * g j := fun {κ} _ f g hg hf hf0 ↦ by
    have := sum_mul_neg hg (l := -f) (fun j ↦ by simpa using hf j) (neg_ne_zero.2 hf0)
    simpa [sum_neg_distrib] using this
  rcases hsign a l ha0 hl0 h1 h2 with ⟨ha, hl⟩ | ⟨ha, hl⟩
  · refine .inl ⟨fun i ↦ by_contra fun hi ↦ ?_, fun j hj ↦ ?_⟩
    · have := hwA' _ hi
      rw [hw1] at this
      linarith [sum_mul_neg (hG i) hl hl0]
    · have := hvA _ hj
      rw [hv1] at this
      linarith [hneg (fun i ↦ hG' i j) ha ha0]
  · refine .inr ⟨fun i hi ↦ ?_, fun j ↦ by_contra fun hj ↦ ?_⟩
    · have := hwA _ hi
      rw [hw1] at this
      linarith [hneg (hG i) hl hl0]
    · have := hvA' _ hj
      rw [hv1] at this
      linarith [sum_mul_neg (fun i ↦ hG' i j) ha ha0]

end Configuration

end TopComb.RadonPartitions
