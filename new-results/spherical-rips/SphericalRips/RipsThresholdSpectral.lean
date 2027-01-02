import SphericalRips.FiniteCertificate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Algebra.Order.Chebyshev

/-!
# Pentagon threshold: the spectral bound

The step "the cycle length is five" of Proposition `prop:pentstress` of the manuscript
(`SphericalRips.tex`, Section `sec:pentagon`, inequality `(eq:theta)`).  There `H` is the
normalized stress matrix, written as the Gram matrix of vectors `h_i`, and
`1ᵀH1 = ‖∑ h_i‖²`, `tr H = ∑ ‖h_i‖²`.

* `norm_sum_sq_le_of_C5`: if five of the vectors are orthogonal along a five-cycle, then
  `‖∑ h_i‖² ≤ (q - 5 + √5) ∑ ‖h_i‖²` (inequality `(eq:theta)` for `m = 5`, where the
  coefficient `5 cos(π/5)/(1 + cos(π/5))` equals `√5`, combined with Cauchy–Schwarz on the
  remaining `q - 5` vectors).  The five-cycle bound itself is the existing certificate
  `SphericalRipsCertificate.C5_theta_bound` (Lovász `θ(C₅) = √5`).
* `norm_sum_sq_le_of_matching`: if three disjoint pairs are orthogonal, then
  `‖∑ h_i‖² ≤ (q - 3) ∑ ‖h_i‖²`.  This replaces inequality `(eq:theta)` for cycles of length
  `m ≥ 7`: an odd cycle of length at least seven contains three disjoint edges.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- Combining two block bounds by Cauchy–Schwarz. -/
theorem norm_add_sq_le_of {x y : F} {w w' A B : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hx : ‖x‖ ^ 2 ≤ w * A) (hy : ‖y‖ ^ 2 ≤ w' * B) :
    ‖x + y‖ ^ 2 ≤ (w + w') * (A + B) := by
  have ha := norm_nonneg x; have hb := norm_nonneg y
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ w * B + w' * A := by
    have hsq : (2 * (‖x‖ * ‖y‖)) ^ 2 ≤ (w * B + w' * A) ^ 2 := by
      have e1 : (2 * (‖x‖ * ‖y‖)) ^ 2 = 4 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
      have e2 : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ (w * A) * (w' * B) :=
        mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hw hA)
      nlinarith [sq_nonneg (w * B - w' * A)]
    have hnn : 0 ≤ w * B + w' * A := by positivity
    exact (abs_le_of_sq_le_sq' hsq hnn).2
  nlinarith

omit [InnerProductSpace ℝ F] in
/-- Cauchy–Schwarz for a block of singletons. -/
theorem norm_sum_sq_le_card {ι : Type*} (s : Finset ι) (h : ι → F) :
    ‖∑ i ∈ s, h i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖h i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, h i‖ ^ 2 ≤ (∑ i ∈ s, ‖h i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s h) 2
  exact h1.trans (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖h i‖))

omit [InnerProductSpace ℝ F] in
/-- Combining two disjoint blocks. -/
theorem norm_sum_union_sq_le {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    (h : ι → F) {w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (hs : ‖∑ i ∈ s, h i‖ ^ 2 ≤ w * ∑ i ∈ s, ‖h i‖ ^ 2)
    (ht : ‖∑ i ∈ t, h i‖ ^ 2 ≤ w' * ∑ i ∈ t, ‖h i‖ ^ 2) :
    ‖∑ i ∈ s ∪ t, h i‖ ^ 2 ≤ (w + w') * ∑ i ∈ s ∪ t, ‖h i‖ ^ 2 := by
  rw [sum_union hst, sum_union hst]
  exact norm_add_sq_le_of hw hw' (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) hs ht

/-- An orthogonal pair is a block of weight one. -/
theorem norm_pair_sq {ι : Type*} [DecidableEq ι] (h : ι → F) {a b : ι} (hab : a ≠ b)
    (horth : ⟪h a, h b⟫ = 0) :
    ‖∑ i ∈ ({a, b} : Finset ι), h i‖ ^ 2 ≤ 1 * ∑ i ∈ ({a, b} : Finset ι), ‖h i‖ ^ 2 := by
  rw [sum_pair hab, sum_pair hab, one_mul, norm_add_sq_real, horth]; simp

/-- **Matching bound**: three disjoint orthogonal pairs give `‖∑ h‖² ≤ (q - 3) ∑ ‖h‖²`. -/
theorem norm_sum_sq_le_of_matching {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι → F)
    (a : Fin 6 → ι) (ha : Function.Injective a) (h01 : ⟪h (a 0), h (a 1)⟫ = 0)
    (h23 : ⟪h (a 2), h (a 3)⟫ = 0) (h45 : ⟪h (a 4), h (a 5)⟫ = 0) :
    ‖∑ i, h i‖ ^ 2 ≤ ((Fintype.card ι : ℝ) - 3) * ∑ i, ‖h i‖ ^ 2 := by
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij e => hij (ha e)
  set s1 : Finset ι := {a 0, a 1}
  set s2 : Finset ι := {a 2, a 3}
  set s3 : Finset ι := {a 4, a 5}
  set T := s1 ∪ s2 ∪ s3
  set R := univ \ T
  have d12 : Disjoint s1 s2 := by
    simp only [s1, s2, disjoint_insert_left, disjoint_singleton_left, mem_insert,
      mem_singleton, not_or]
    exact ⟨⟨hne 0 2 (by decide), hne 0 3 (by decide)⟩, hne 1 2 (by decide), hne 1 3 (by decide)⟩
  have d123 : Disjoint (s1 ∪ s2) s3 := by
    simp only [s1, s2, s3, disjoint_union_left, disjoint_insert_left, disjoint_singleton_left,
      mem_insert, mem_singleton, not_or]
    exact ⟨⟨⟨hne 0 4 (by decide), hne 0 5 (by decide)⟩, hne 1 4 (by decide),
      hne 1 5 (by decide)⟩, ⟨hne 2 4 (by decide), hne 2 5 (by decide)⟩, hne 3 4 (by decide),
      hne 3 5 (by decide)⟩
  have hT : T.card = 6 := by
    simp only [T, s1, s2, s3]
    rw [card_union_of_disjoint d123, card_union_of_disjoint d12, card_pair (hne 0 1 (by decide)),
      card_pair (hne 2 3 (by decide)), card_pair (hne 4 5 (by decide))]
  have hR : (R.card : ℝ) = (Fintype.card ι : ℝ) - 6 := by
    have := card_sdiff_of_subset (subset_univ T); rw [card_univ, hT] at this
    have h6 : 6 ≤ Fintype.card ι := by rw [← hT]; exact card_le_univ T
    simp only [R, this]; push_cast [h6]; ring
  have bT := norm_sum_union_sq_le d123 h (by norm_num : (0 : ℝ) ≤ 1 + 1) zero_le_one
    (norm_sum_union_sq_le d12 h zero_le_one zero_le_one
      (norm_pair_sq h (hne 0 1 (by decide)) h01) (norm_pair_sq h (hne 2 3 (by decide)) h23))
    (norm_pair_sq h (hne 4 5 (by decide)) h45)
  have hd : Disjoint T R := disjoint_sdiff
  have hall := norm_sum_union_sq_le hd h (by norm_num) (Nat.cast_nonneg _) bT
    (norm_sum_sq_le_card R h)
  rw [union_sdiff_of_subset (subset_univ T), hR] at hall
  convert hall using 2; ring

/-- The five-cycle bound for vectors: `θ(C₅) = √5`. -/
theorem norm_sum_sq_le_C5 (g : Fin 5 → F) (hz : ∀ k : Fin 5, ⟪g k, g (k + 1)⟫ = 0) :
    ‖∑ k, g k‖ ^ 2 ≤ √5 * ∑ k, ‖g k‖ ^ 2 := by
  have hH := Matrix.posSemidef_gram ℝ g
  have hz' : ∀ i j : Fin 5, (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val →
      Matrix.gram ℝ g i j = 0 := by
    intro i j hij
    rw [Matrix.gram_apply]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact hz _
      | (rw [real_inner_comm]; exact hz _)
  have hb := SphericalRipsCertificate.C5_theta_bound (√5) rfl _ hH hz'
  have e1 : (SphericalRipsCertificate.ones5 * Matrix.gram ℝ g).trace = ‖∑ k, g k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, SphericalRipsCertificate.ones5,
      one_mul, Matrix.gram_apply, inner_sum]
    rw [sum_comm]
  have e2 : (Matrix.gram ℝ g).trace = ∑ k, ‖g k‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.gram_apply, real_inner_self_eq_norm_sq]
  rw [e1, e2] at hb; exact hb

/-- **Inequality `(eq:theta)` for `m = 5` with the remaining vectors**:
`‖∑ h‖² ≤ (q - 5 + √5) ∑ ‖h‖²` when `h ∘ c` is orthogonal along a five-cycle. -/
theorem norm_sum_sq_le_of_C5 {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι → F)
    (c : Fin 5 → ι) (hc : Function.Injective c) (hz : ∀ k : Fin 5, ⟪h (c k), h (c (k + 1))⟫ = 0) :
    ‖∑ i, h i‖ ^ 2 ≤ ((Fintype.card ι : ℝ) - 5 + √5) * ∑ i, ‖h i‖ ^ 2 := by
  set C : Finset ι := univ.map ⟨c, hc⟩
  set R := univ \ C
  have hC : C.card = 5 := by simp [C]
  have hR : (R.card : ℝ) = (Fintype.card ι : ℝ) - 5 := by
    have := card_sdiff_of_subset (subset_univ C); rw [card_univ, hC] at this
    have h5 : 5 ≤ Fintype.card ι := by rw [← hC]; exact card_le_univ C
    simp only [R, this]; push_cast [h5]; ring
  have bC : ‖∑ i ∈ C, h i‖ ^ 2 ≤ √5 * ∑ i ∈ C, ‖h i‖ ^ 2 := by
    simp only [C, sum_map, Function.Embedding.coeFn_mk]
    exact norm_sum_sq_le_C5 (fun k => h (c k)) hz
  have hall := norm_sum_union_sq_le (disjoint_sdiff : Disjoint C R) h (by positivity)
    (Nat.cast_nonneg _) bC (norm_sum_sq_le_card R h)
  rw [union_sdiff_of_subset (subset_univ C), hR] at hall
  convert hall using 2; ring

end SphericalRips
