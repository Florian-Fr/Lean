module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Products of linear forms in the plane

* `TopComb.GNumbers.eq_zero_of_dvd_prod_add_prod`: let `a_i`, `b_i` for `i < n`, and `c, c'` be
  linear forms in the plane such that for all `i, j` some combinations of `a_i, b_j, c` and of
  `a_i, b_j, c'` with positive coefficients are zero. If `α ∏ a_i + β ∏ b_i` is divisible by `c c'`,
  then `α = β = 0`.

On the line `c = 0` the forms `a_i` have one sign and the forms `b_j` have the other sign. If `c`
and `c'` have different zeros, then the values of `α ∏ a_i + β ∏ b_i` at these zeros show the claim,
because the quotients `a_i / b_i` all increase or all decrease from one zero to the other. If the
zeros are equal, then the derivative is used in place of the second value.
-/

@[expose] public section

open Finset

namespace TopComb.GNumbers

/-! ### Products of linear forms in the plane -/

section Plane

theorem prod_ne_prod_of_lt {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (h : (∀ i, x i < y i) ∨ ∀ i, y i < x i) : ∏ i, x i ≠ ∏ i, y i := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rcases h with h | h
  · exact (prod_lt_prod_of_nonempty₀ (fun i _ => hx i) (fun i _ => h i) hne).ne
  · exact (prod_lt_prod_of_nonempty₀ (fun i _ => hy i) (fun i _ => h i) hne).ne'

/-- A nonzero vector of the plane at which a linear form is zero. -/
theorem exists_ne_zero_apply_eq_zero (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) : ∃ z, z ≠ 0 ∧ f z = 0 := by
  have h : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨z, hz0, hz⟩

variable {n : ℕ} {a b : Fin n → (Fin 2 → ℝ) →ₗ[ℝ] ℝ} {c c' : (Fin 2 → ℝ) →ₗ[ℝ] ℝ}

/-- On the line on which the form `c` is zero, the forms `a i` have one sign and the forms `b i`
have the other sign. -/
theorem exists_pos_neg (hn : 1 ≤ n)
    (h : ∀ i j, ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ ∀ z, s * a i z + t * b j z + r * c z = 0)
    (h0 : ∀ z, (∀ i, a i z = 0) → (∀ j, b j z = 0) → z = 0) {z : Fin 2 → ℝ} (hz : z ≠ 0)
    (hc : c z = 0) : ∃ e : ℝ, (∀ i, 0 < a i (e • z)) ∧ ∀ j, b j (e • z) < 0 := by
  have hab (y : Fin 2 → ℝ) (hy : c y = 0) (i j) : ∃ q : ℝ, 0 < q ∧ b j y = -q * a i y := by
    obtain ⟨s, t, r, hs, ht, -, h1⟩ := h i j
    refine ⟨s / t, div_pos hs ht, ?_⟩
    have h2 := h1 y
    rw [hy] at h2
    field_simp
    linarith
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : a i₀ z ≠ 0 := fun h1 => by
    have hb (j) : b j z = 0 := by
      obtain ⟨q, -, hq⟩ := hab z hc i₀ j
      rw [hq, h1, mul_zero]
    refine hz (h0 z (fun i => ?_) hb)
    obtain ⟨q, hq0, hq⟩ := hab z hc i i₀
    rw [hb, zero_eq_mul] at hq
    exact hq.resolve_left (by linarith)
  let e := a i₀ z
  have hcy : c (e • z) = 0 := by rw [map_smul, hc, smul_zero]
  have h1 : 0 < a i₀ (e • z) := by
    rw [map_smul, smul_eq_mul]
    exact mul_self_pos.mpr hne
  have hb (j) : b j (e • z) < 0 := by
    obtain ⟨q, hq0, hq⟩ := hab _ hcy i₀ j
    rw [hq]
    nlinarith [mul_pos hq0 h1]
  refine ⟨e, fun i => ?_, hb⟩
  obtain ⟨q, hq0, hq⟩ := hab _ hcy i i₀
  have h2 := hb i₀
  rw [hq] at h2
  by_contra! h3
  nlinarith [mul_nonneg hq0.le (neg_nonneg.mpr h3)]

theorem exists_apply_ne_zero (hn : 1 ≤ n)
    (h : ∀ i j, ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ ∀ z, s * a i z + t * b j z + r * c z = 0)
    (h0 : ∀ z, (∀ i, a i z = 0) → (∀ j, b j z = 0) → z = 0) : ∃ y, c y ≠ 0 := by
  by_contra! hc
  obtain ⟨z, hz, haz⟩ := exists_ne_zero_apply_eq_zero (a ⟨0, hn⟩)
  obtain ⟨e, ha, -⟩ := exists_pos_neg hn h h0 hz (hc z)
  have := ha ⟨0, hn⟩
  rw [map_smul, haz, smul_zero] at this
  exact lt_irrefl _ this

/-- **Products of linear forms in the plane.** Let `a i`, `b i` for `i < n`, and `c, c'` be linear
forms in the plane such that for all `i, j` a combination of `a i`, `b j`, `c` with positive
coefficients is zero, and also of `a i`, `b j`, `c'`. If `α ∏ a i + β ∏ b i` is divisible by the
product `c c'`, then `α = β = 0`. -/
theorem eq_zero_of_dvd_prod_add_prod (hn : 1 ≤ n)
    (h : ∀ i j, ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ ∀ z, s * a i z + t * b j z + r * c z = 0)
    (h' : ∀ i j, ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ ∀ z, s * a i z + t * b j z + r * c' z = 0)
    (h0 : ∀ z, (∀ i, a i z = 0) → (∀ j, b j z = 0) → z = 0) {α β : ℝ}
    {g : (Fin 2 → ℝ) → ℝ} (hg : ∀ z y, DifferentiableAt ℝ (fun t : ℝ => g (z + t • y)) 0)
    (heq : ∀ z, α * ∏ i, a i z + β * ∏ i, b i z = c z * c' z * g z) : α = 0 ∧ β = 0 := by
  -- it is enough to show `α = 0`
  suffices hα : α = 0 by
    refine ⟨hα, ?_⟩
    obtain ⟨z, hz, hcz⟩ := exists_ne_zero_apply_eq_zero c
    obtain ⟨e, -, hb⟩ := exists_pos_neg hn h h0 hz hcz
    have h1 := heq (e • z)
    rw [hα, zero_mul, zero_add, map_smul, hcz, smul_zero, zero_mul, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (prod_ne_zero_iff.mpr fun i _ => (hb i).ne)
  -- the determinants `a i z * b i y - a i y * b i z` have the sign of `- c y` if `c z = 0`
  have hdet (z y : Fin 2 → ℝ) (hz : c z = 0) (hpos : ∀ i, 0 < a i z) (i) :
      ∃ q : ℝ, 0 < q ∧ a i z * b i y - a i y * b i z = -q * c y := by
    obtain ⟨s, t, r, hs, ht, hr, h1⟩ := h i i
    refine ⟨r * a i z / t, div_pos (mul_pos hr (hpos i)) ht, ?_⟩
    have h2 := h1 z
    have h3 := h1 y
    rw [hz] at h2
    field_simp
    linear_combination a i z * h3 - a i y * h2
  obtain ⟨z₂, hz₂, hc₂⟩ := exists_ne_zero_apply_eq_zero c'
  by_cases hcz : c z₂ = 0
  · -- both forms are zero at `z₂`: compare the derivatives
    obtain ⟨e, ha, hb⟩ := exists_pos_neg hn h h0 hz₂ hcz
    have hcz0 : c (e • z₂) = 0 := by rw [map_smul, hcz, smul_zero]
    have hcz0' : c' (e • z₂) = 0 := by rw [map_smul, hc₂, smul_zero]
    generalize e • z₂ = z at ha hb hcz0 hcz0'
    obtain ⟨y, hy⟩ := exists_apply_ne_zero hn h h0
    have hprod (f : Fin n → (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ i, f i z ≠ 0) :
        HasDerivAt (fun t : ℝ => ∏ i, f i (z + t • y))
          ((∏ i, f i z) * ∑ i, f i y / f i z) 0 := by
      have h1 (i) : HasDerivAt (fun t : ℝ => f i (z + t • y)) (f i y) 0 := by
        have h2 : (fun t : ℝ => f i (z + t • y)) = fun t => f i z + t * f i y := by
          funext t
          rw [map_add, map_smul, smul_eq_mul]
        rw [h2]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f i y)).const_add (f i z)
      have h2 := HasDerivAt.fun_finsetProd (u := univ) fun i _ => h1 i
      refine h2.congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zero_smul, add_zero, smul_eq_mul]
      rw [← Finset.mul_prod_erase univ (fun j => f j z) (mem_univ i)]
      field_simp [hf i]
    have h1 := ((hprod a fun i => (ha i).ne').const_mul α).add
      ((hprod b fun i => (hb i).ne).const_mul β)
    have h2 : HasDerivAt (fun t : ℝ => t * t * (c y * c' y * g (z + t • y))) 0 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul
        ((hg z y).hasDerivAt.const_mul (c y * c' y))
      refine h3.congr_deriv ?_
      simp
    have h4 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      change α * ∏ i, a i (z + t • y) + β * ∏ i, b i (z + t • y) = _
      rw [heq, map_add, map_add, map_smul, map_smul, hcz0, hcz0', smul_eq_mul, smul_eq_mul]
      ring))
    have h5 := heq z
    rw [hcz0, zero_mul, zero_mul] at h5
    have h6 : α * (∏ i, a i z) * ∑ i, (a i y / a i z - b i y / b i z) = 0 := by
      rw [Finset.sum_sub_distrib]
      linear_combination h4 - (∑ i, b i y / b i z) * h5
    have h7 : ∑ i, (a i y / a i z - b i y / b i z) ≠ 0 := by
      have h8 (i) : ∃ q : ℝ, 0 < q ∧ a i y / a i z - b i y / b i z = -q * c y := by
        obtain ⟨q, hq, h9⟩ := hdet z y hcz0 ha i
        have h10 := (ha i).ne'
        have h11 := (hb i).ne
        have h12 : 0 < -(a i z * b i z) := by nlinarith [mul_pos (ha i) (neg_pos.mpr (hb i))]
        refine ⟨q / -(a i z * b i z), div_pos hq h12, ?_⟩
        field_simp
        linear_combination -h9
      choose q hq h9 using h8
      simp only [h9, ← Finset.sum_mul]
      refine mul_ne_zero ?_ hy
      rw [Finset.sum_neg_distrib, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => hq i) ⟨⟨0, hn⟩, mem_univ _⟩).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right h7)).resolve_right
      (prod_ne_zero_iff.mpr fun i _ => (ha i).ne')
  · -- compare the values at a zero of `c` and a zero of `c'`
    obtain ⟨z₁, hz₁, hc₁⟩ := exists_ne_zero_apply_eq_zero c
    obtain ⟨e₁, ha₁, hb₁⟩ := exists_pos_neg hn h h0 hz₁ hc₁
    obtain ⟨e₂, ha₂, hb₂⟩ := exists_pos_neg hn h' h0 hz₂ hc₂
    set z := e₁ • z₁ with hz
    set y := e₂ • z₂ with hy
    have hcz0 : c z = 0 := by rw [hz, map_smul, hc₁, smul_zero]
    have hcy0 : c' y = 0 := by rw [hy, map_smul, hc₂, smul_zero]
    have hcy : c y ≠ 0 := by
      rw [hy, map_smul, smul_ne_zero_iff]
      refine ⟨fun h1 => ?_, hcz⟩
      have := ha₂ ⟨0, hn⟩
      rw [hy, h1, zero_smul, map_zero] at this
      exact lt_irrefl _ this
    have h1 := heq z
    have h2 := heq y
    rw [hcz0, zero_mul, zero_mul] at h1
    rw [hcy0, mul_zero, zero_mul] at h2
    have h3 : ∏ i, a i z * -b i y ≠ ∏ i, a i y * -b i z := by
      refine prod_ne_prod_of_lt hn (fun i => mul_pos (ha₁ i) (neg_pos.mpr (hb₂ i)))
        (fun i => mul_pos (ha₂ i) (neg_pos.mpr (hb₁ i))) ?_
      rcases lt_or_gt_of_ne hcy with h4 | h4
      · left
        intro i
        obtain ⟨q, hq, h5⟩ := hdet z y hcz0 ha₁ i
        nlinarith [mul_pos hq (neg_pos.mpr h4)]
      · right
        intro i
        obtain ⟨q, hq, h5⟩ := hdet z y hcz0 ha₁ i
        nlinarith [mul_pos hq h4]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_neg, Finset.prod_neg] at h3
    by_contra hα
    refine h3 (mul_left_cancel₀ hα ?_)
    linear_combination (-1) ^ (univ : Finset (Fin n)).card *
      ((∏ i, b i y) * h1 - (∏ i, b i z) * h2)

end Plane

end TopComb.GNumbers
