import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary positive-dependence lemmas on spheres

Three elementary facts used throughout the manuscript (`SphericalRips.tex`).

* `norm_sq_wsum_ge`, `wsum_ne_zero`, `wsum_ne_zero_of_strict` (Lemma `lem:norm`, "no small
  circuits"): if unit vectors have pairwise inner products at least `-α`, then any probability
  vector `p` satisfies `‖∑ pᵢ xᵢ‖² ≥ (1+α)∑ pᵢ² - α`; in particular `k` such vectors carry no
  balanced probability when `α (k-1) < 1`, nor when the pair bound is strict and
  `α (k-1) ≤ 1`.
* `eq_neg_of_mem_cone` and `eq_of_positive_basis_exchange` (Lemma `lem:cone`, "tight-basis
  cone rigidity"): if every `y ∈ Y` is tight with `x` (`⟪y, x⟫ = -α`), then `-x` is the only unit
  vector `v` of the cone spanned by `Y` with `⟪y, v⟫ ≤ α` for all `y ∈ Y`; hence no other
  compatible vector forms a positive dependence with `Y`.
* `interp_pair_bound` (proof of Lemma `lem:regular`): the strict pair inequality
  `uᵀ A v > c √(uᵀAu · vᵀAv)` (`c < 0`) is preserved by convex combinations of positive
  semidefinite forms.
-/

noncomputable section

open Finset
open scoped RealInnerProductSpace Matrix

namespace SphericalRips

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Circuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem lower_sum (p : ι → ℝ) (α : ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, ∑ j, p i * p j * (-α) = -α := by
  have e1 : ∀ i, ∑ j, p i * p j * (-α) = p i * (-α) := fun i => by
    rw [← sum_mul, ← mul_sum, hsum]; ring
  simp_rw [e1]; rw [← sum_mul, hsum]; ring

theorem lower_eq (p : ι → ℝ) (α : ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, ∑ j, (p i * p j * (-α) + (if i = j then (1 + α) * (p i * p j) else 0))
      = (1 + α) * ∑ i, p i ^ 2 - α := by
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [lower_sum p α hsum, mul_sum]
  have : ∑ i, (1 + α) * (p i * p i) = ∑ i, (1 + α) * p i ^ 2 :=
    sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- The squared-norm estimate for weighted sums of unit vectors with pair bound `-α`. -/
theorem norm_sq_wsum_ge (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (α : ℝ)
    (hpair : ∀ i j, i ≠ j → -α ≤ ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (1 + α) * ∑ i, p i ^ 2 - α ≤ ‖∑ i, p i • x i‖ ^ 2 := by
  have key : ∀ i j, p i * p j * (-α) + (if i = j then (1 + α) * (p i * p j) else 0)
      ≤ p i * p j * ⟪x i, x j⟫ := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [ite_true, real_inner_self_eq_norm_sq, hx, one_pow]; ring_nf; rfl
    · simp only [h, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (hpair i j h) (mul_nonneg (hp i) (hp j))
  have expand : ‖∑ i, p i • x i‖ ^ 2 = ∑ i, ∑ j, p i * p j * ⟪x i, x j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [expand]
  have lower : ∑ i, ∑ j, (p i * p j * (-α) + (if i = j then (1 + α) * (p i * p j) else 0))
      = (1 + α) * ∑ i, p i ^ 2 - α := by
    exact lower_eq p α hsum
  rw [← lower]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => key i j

omit [DecidableEq ι] in
/-- Cauchy–Schwarz: a probability vector on `k` labels has `∑ pᵢ² ≥ 1/k`. -/
theorem one_le_card_mul_sum_sq (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i, p i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) p (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  rw [hsum] at h; linarith

/-- No small positive circuits: `k` unit vectors with pair bound `-α`, `0 ≤ α`, `α (k-1) < 1`,
carry no probability vector with zero mean. -/
theorem wsum_ne_zero (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((Fintype.card ι : ℝ) - 1) < 1)
    (hpair : ∀ i j, i ≠ j → -α ≤ ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, p i • x i ≠ 0 := by
  intro h0
  have h1 := norm_sq_wsum_ge x hx α hpair p hp hsum
  rw [h0, norm_zero] at h1
  have h2 := one_le_card_mul_sum_sq p hsum
  have hs : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 < (Fintype.card ι : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h] at h2; simp at h2; linarith
    · exact_mod_cast h
  -- (1+α) S ≤ α and k S ≥ 1 give 1 + α ≤ α k
  nlinarith

/-- The strict version: with strict pair bounds, `0 ≤ α` and `α (k-1) ≤ 1`, there is still no
balanced probability (Lemma `lem:norm`, strict case: no positive dependence on at most `d`
vectors of a strict clique in the band `1/d < α ≤ 1/(d-1)`). -/
theorem wsum_ne_zero_of_strict (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((Fintype.card ι : ℝ) - 1) ≤ 1)
    (hpair : ∀ i j, i ≠ j → -α < ⟪x i, x j⟫) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, p i • x i ≠ 0 := by
  -- margin: all pair inner products exceed `-α'` for a slightly smaller `α'`
  by_contra h0
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < p i := by
    by_contra hneg; push Not at hneg
    have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => hneg i
    linarith
  by_cases hone : ∀ j, j ≠ i₀ → p j = 0
  · have hsingle : ∑ i, p i • x i = p i₀ • x i₀ :=
      sum_eq_single i₀ (fun j _ hj => by rw [hone j hj, zero_smul]) (by simp)
    have hp1 : p i₀ = 1 := by
      rw [← hsum]; exact (sum_eq_single i₀ (fun j _ hj => hone j hj) (by simp)).symm
    rw [hsingle, hp1, one_smul] at h0
    have := hx i₀; rw [h0, norm_zero] at this; exact zero_ne_one this
  push Not at hone
  obtain ⟨j₀, hj₀, hpj⟩ := hone
  have hpj' : 0 < p j₀ := lt_of_le_of_ne (hp j₀) (Ne.symm hpj)
  -- exact expansion with the strict excess on the pair (i₀, j₀)
  have expand : ‖∑ i, p i • x i‖ ^ 2 = ∑ i, ∑ j, p i * p j * ⟪x i, x j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  set f : ι → ι → ℝ := fun i j =>
    p i * p j * (-α) + (if i = j then (1 + α) * (p i * p j) else 0) with hf
  have key : ∀ i j, f i j ≤ p i * p j * ⟪x i, x j⟫ := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [hf, ite_true, real_inner_self_eq_norm_sq, hx, one_pow]; ring_nf; rfl
    · simp only [hf, h, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (hpair i j h).le (mul_nonneg (hp i) (hp j))
  have keystrict : f j₀ i₀ < p j₀ * p i₀ * ⟪x j₀, x i₀⟫ := by
    simp only [hf, hj₀, ite_false, add_zero]
    exact mul_lt_mul_of_pos_left (hpair j₀ i₀ hj₀) (mul_pos hpj' hi₀)
  have lower : ∑ i, ∑ j, f i j = (1 + α) * ∑ i, p i ^ 2 - α := by
    exact lower_eq p α hsum
  have hlt : ∑ i, ∑ j, f i j < ∑ i, ∑ j, p i * p j * ⟪x i, x j⟫ := by
    apply sum_lt_sum (fun i _ => sum_le_sum fun j _ => key i j)
    exact ⟨j₀, mem_univ _, sum_lt_sum (fun j _ => key j₀ j) ⟨i₀, mem_univ _, keystrict⟩⟩
  rw [lower, ← expand, h0, norm_zero] at hlt
  have h2 := one_le_card_mul_sum_sq p hsum
  have hs : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hc : 0 < (Fintype.card ι : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h] at h2; simp at h2; linarith
    · exact_mod_cast h
  nlinarith

end Circuits

section Cone

variable {ι : Type*} (s : Finset ι)

/-- Tight-basis cone rigidity (proof of Lemma `lem:cone`): if `x` is a unit vector with
`⟪y, x⟫ = -α` for all `y ∈ Y`, then `-x` is the unique unit vector `v = ∑ aᵢ yᵢ` (`aᵢ ≥ 0`) of
the cone over `Y` with `⟪yᵢ, v⟫ ≤ α` for all `i`. -/
theorem eq_neg_of_mem_cone (Y : ι → E) (x : E) (hx : ‖x‖ = 1) (α : ℝ)
    (htight : ∀ i ∈ s, ⟪Y i, x⟫ = -α) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (v : E) (hv : v = ∑ i ∈ s, a i • Y i) (hvn : ‖v‖ = 1) (hbound : ∀ i ∈ s, ⟪Y i, v⟫ ≤ α) :
    v = -x := by
  have h1 : (1 : ℝ) ≤ α * ∑ i ∈ s, a i := by
    have : ‖v‖ ^ 2 = ∑ i ∈ s, a i * ⟪Y i, v⟫ := by
      rw [← real_inner_self_eq_norm_sq]; nth_rewrite 1 [hv]
      rw [sum_inner]; exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    rw [hvn, one_pow] at this
    rw [this, mul_sum]
    exact sum_le_sum fun i hi => by
      rw [mul_comm α]; exact mul_le_mul_of_nonneg_left (hbound i hi) (ha i hi)
  have h2 : ⟪v, x⟫ = -(α * ∑ i ∈ s, a i) := by
    rw [hv, sum_inner, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [real_inner_smul_left, htight i hi]; ring
  have h3 : ‖v + x‖ ^ 2 = 0 := by
    have := norm_add_sq_real v x
    rw [hvn, hx, h2] at this
    have : ‖v + x‖ ^ 2 ≤ 0 := by nlinarith
    exact le_antisymm this (sq_nonneg _)
  have : v + x = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    exact norm_eq_zero.mp this
  exact eq_neg_of_add_eq_zero_left this

/-- Exchange rigidity (Lemma `lem:cone`, in a stronger form: no range on `α` and no
independence of `Y` is needed): if `Y ∪ {x}` is tight at `x` and `Y ∪ {x'}` carries a
nonnegative dependence with positive coefficient on a compatible unit vector `x'`, then
`x' = x`. -/
theorem eq_of_positive_basis_exchange (Y : ι → E) (x x' : E) (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1)
    (α : ℝ) (htight : ∀ i ∈ s, ⟪Y i, x⟫ = -α) (hcompat : ∀ i ∈ s, -α ≤ ⟪Y i, x'⟫)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (c' : ℝ) (hc' : 0 < c')
    (hdep : ∑ i ∈ s, c i • Y i + c' • x' = 0) : x' = x := by
  have hv : -x' = ∑ i ∈ s, (c i / c') • Y i := by
    have : c' • x' = -∑ i ∈ s, c i • Y i := eq_neg_of_add_eq_zero_right hdep
    have hx'eq : x' = c'⁻¹ • -∑ i ∈ s, c i • Y i := by
      rw [← this, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
    rw [hx'eq, smul_neg, neg_neg, smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
  have := eq_neg_of_mem_cone s Y x hx α htight (fun i => c i / c')
    (fun i hi => div_nonneg (hc i hi) hc'.le) (-x') hv (by rw [norm_neg, hx'])
    (fun i hi => by rw [inner_neg_right]; linarith [hcompat i hi])
  exact neg_injective this

end Cone

section Interp

/-- The real inequality behind Gram interpolation:
`(1-t)√(a₁a₂) + t√(b₁b₂) ≤ √(((1-t)a₁+tb₁)((1-t)a₂+tb₂))`. -/
theorem interp_geom_mean {a₁ a₂ b₁ b₂ t : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * √(a₁ * a₂) + t * √(b₁ * b₂) ≤
      √(((1 - t) * a₁ + t * b₁) * ((1 - t) * a₂ + t * b₂)) := by
  apply Real.le_sqrt_of_sq_le
  have hA := Real.sq_sqrt (mul_nonneg ha₁ ha₂)
  have hB := Real.sq_sqrt (mul_nonneg hb₁ hb₂)
  have hAB : √(a₁ * a₂) * √(b₁ * b₂) = √(a₁ * b₂) * √(b₁ * a₂) := by
    rw [← Real.sqrt_mul (mul_nonneg ha₁ ha₂), ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]
    congr 1; ring
  have hC := Real.sq_sqrt (mul_nonneg ha₁ hb₂)
  have hD := Real.sq_sqrt (mul_nonneg hb₁ ha₂)
  have amgm : 2 * (√(a₁ * b₂) * √(b₁ * a₂)) ≤ a₁ * b₂ + b₁ * a₂ := by
    nlinarith [sq_nonneg (√(a₁ * b₂) - √(b₁ * a₂))]
  have h1t : 0 ≤ 1 - t := by linarith
  have := mul_le_mul_of_nonneg_left amgm (mul_nonneg h1t ht₀)
  have e : ((1 - t) * √(a₁ * a₂) + t * √(b₁ * b₂)) ^ 2 = (1 - t) ^ 2 * √(a₁ * a₂) ^ 2
      + t ^ 2 * √(b₁ * b₂) ^ 2 + (1 - t) * t * (2 * (√(a₁ * a₂) * √(b₁ * b₂))) := by ring
  rw [e, hA, hB, hAB]
  nlinarith [this]

variable {d : Type*} [Fintype d]

/-- Gram interpolation (proof of Lemma `lem:regular`): for `c < 0` and positive semidefinite
forms `A`, `B`, the strict pair inequality `uᵀMv > c √(uᵀMu · vᵀMv)` holding for `M = A` and
`M = B` also holds for every convex combination `M = (1-t)A + tB`. -/
theorem interp_pair_bound (A B : Matrix d d ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u v : d → ℝ) {c : ℝ} (hc : c < 0)
    (hAuv : c * √((u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v)) < u ⬝ᵥ A *ᵥ v)
    (hBuv : c * √((u ⬝ᵥ B *ᵥ u) * (v ⬝ᵥ B *ᵥ v)) < u ⬝ᵥ B *ᵥ v)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let M := (1 - t) • A + t • B
    c * √((u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v)) < u ⬝ᵥ M *ᵥ v := by
  intro M
  have lin : ∀ w z : d → ℝ, w ⬝ᵥ M *ᵥ z = (1 - t) * (w ⬝ᵥ A *ᵥ z) + t * (w ⬝ᵥ B *ᵥ z) := by
    intro w z
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have nn : ∀ (N : Matrix d d ℝ), N.PosSemidef → ∀ w : d → ℝ, 0 ≤ w ⬝ᵥ N *ᵥ w := by
    intro N hN w; simpa using hN.dotProduct_mulVec_nonneg w
  rw [lin, lin, lin]
  have hg := interp_geom_mean (nn A hA u) (nn A hA v) (nn B hB u) (nn B hB v) ht₀ ht₁
  have h1t : 0 ≤ 1 - t := by linarith
  have step : c * √(((1 - t) * (u ⬝ᵥ A *ᵥ u) + t * (u ⬝ᵥ B *ᵥ u)) *
      ((1 - t) * (v ⬝ᵥ A *ᵥ v) + t * (v ⬝ᵥ B *ᵥ v))) ≤
      (1 - t) * (c * √((u ⬝ᵥ A *ᵥ u) * (v ⬝ᵥ A *ᵥ v))) +
        t * (c * √((u ⬝ᵥ B *ᵥ u) * (v ⬝ᵥ B *ᵥ v))) := by
    have := mul_le_mul_of_nonpos_left hg hc.le
    linarith
  rcases eq_or_lt_of_le ht₀ with h0 | h0
  · subst h0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at step ⊢
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hAuv.le h1t
    have e2 := mul_lt_mul_of_pos_left hBuv h0
    linarith

end Interp

end SphericalRips
