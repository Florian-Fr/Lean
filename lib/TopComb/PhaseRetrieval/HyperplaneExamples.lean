module

public import TopComb.PhaseRetrieval.Subspaces
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Examples for phase retrieval by hyperplanes

The examples of S. Botelho-Andrade, P. G. Casazza, D. Cheng, J. Haas and T. T. Tran, *Phase
retrieval by hyperplanes*, arXiv:1703.02678.

* `exists_linesDoPR_not_hyperplanesDoNR`: for every `d ≥ 3` there are `2 d - 1` vectors in `ℝ^d`
  that do phase retrieval and whose hyperplanes do not do norm retrieval, hence no phase retrieval.
* `exists_hyperplanesDoPR_not_linesDoPR_three`: five vectors in `ℝ^3` that do not do phase retrieval
  and whose hyperplanes do.
* `exists_hyperplanesDoPR_four`: six hyperplanes in `ℝ^4` that do phase retrieval. By
  `le_card_of_hyperplanesDoPR` this is the least possible number.

## The six hyperplanes

The normal vectors are the rows of `sixNormals`. With `s i j = u i * v j + u j * v i` and
`t i j = u i * v j - u j * v i`, the six equations `⟪φ i, u⟫ * ⟪φ i, v⟫ = ‖φ i‖ ^ 2 * ⟪u, v⟫` are
linear in the `s i j`. The equation between ten squares in the proof of `sixNormals_products` is a
consequence of these equations, so the four `s i j` and the six `t i j` in them vanish, and by the
equations all products `u i * v j` vanish.
-/

noncomputable section

namespace TopComb.PhaseRetrieval

open Module Submodule Finset
open scoped RealInnerProductSpace

section Four

/-- The normal vectors of six hyperplanes in `ℝ^4` that do phase retrieval. -/
def sixNormals : Fin 6 → EuclideanSpace ℝ (Fin 4) :=
  ![!₂[1, 1, 1, 0], !₂[1, -1, 1, 0], !₂[1, -1, 1, 1], !₂[2, 1, -1, 1], !₂[0, 1, 2, 1],
    !₂[1, 1, 0, 0]]

theorem eq_zero_of_sum_sq_ten {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : ℝ}
    (h : 1 / 31616 * p0 ^ 2 + 1 / 3347344 * p1 ^ 2 + 1 / 988428672 * p2 ^ 2 +
      45637 / 145872 * p3 ^ 2 + 1 / 128 * p4 ^ 2 + 1 / 45952 * p5 ^ 2 + 1 / 5146624 * p6 ^ 2 +
      1 / 6666240 * p7 ^ 2 + 1 / 209927040 * p8 ^ 2 + 29181 / 225728 * p9 ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 ∧ p8 = 0 ∧ p9 = 0 := by
  have hs : ∀ p : ℝ, p ^ 2 ≤ 0 → p = 0 := fun p hp =>
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hp (sq_nonneg p))
  have := sq_nonneg p0
  have := sq_nonneg p1
  have := sq_nonneg p2
  have := sq_nonneg p3
  have := sq_nonneg p4
  have := sq_nonneg p5
  have := sq_nonneg p6
  have := sq_nonneg p7
  have := sq_nonneg p8
  have := sq_nonneg p9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine hs _ ?_ <;> linarith

/-- The equations of the six hyperplanes have no common solution with `u, v ≠ 0`. -/
theorem sixNormals_products {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (h0 : (a0 + a1 + a2) * (b0 + b1 + b2) = 3 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3))
    (h1 : (a0 - a1 + a2) * (b0 - b1 + b2) = 3 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3))
    (h2 : (a0 - a1 + a2 + a3) * (b0 - b1 + b2 + b3) =
      4 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3))
    (h3 : (2 * a0 + a1 - a2 + a3) * (2 * b0 + b1 - b2 + b3) =
      7 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3))
    (h4 : (a1 + 2 * a2 + a3) * (b1 + 2 * b2 + b3) =
      6 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3))
    (h5 : (a0 + a1) * (b0 + b1) = 2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3)) :
    (a0 * b0 = 0 ∧ a0 * b1 = 0 ∧ a0 * b2 = 0 ∧ a0 * b3 = 0) ∧
    (a1 * b0 = 0 ∧ a1 * b1 = 0 ∧ a1 * b2 = 0 ∧ a1 * b3 = 0) ∧
    (a2 * b0 = 0 ∧ a2 * b1 = 0 ∧ a2 * b2 = 0 ∧ a2 * b3 = 0) ∧
    (a3 * b0 = 0 ∧ a3 * b1 = 0 ∧ a3 * b2 = 0 ∧ a3 * b3 = 0) := by
  have hsum : 1 / 31616 * (76 * (a1 * b3 + a3 * b1) - 8 * (a2 * b2) + 3 * (a2 * b3 + a3 * b2) -
        47 * (a3 * b3)) ^ 2 +
      1 / 3347344 * (847 * (a2 * b2) - 244 * (a2 * b3 + a3 * b2) + 314 * (a3 * b3)) ^ 2 +
      1 / 988428672 * (9117 * (a2 * b3 + a3 * b2) + 11435 * (a3 * b3)) ^ 2 +
      45637 / 145872 * (a3 * b3) ^ 2 +
      1 / 128 * (8 * (a0 * b1 - a1 * b0) - (a0 * b2 - a2 * b0) + (a0 * b3 - a3 * b0) -
        9 * (a1 * b3 - a3 * b1) + 10 * (a2 * b3 - a3 * b2)) ^ 2 +
      1 / 45952 * (359 * (a0 * b2 - a2 * b0) + 33 * (a0 * b3 - a3 * b0) +
        352 * (a1 * b2 - a2 * b1) - 9 * (a1 * b3 - a3 * b1) + 106 * (a2 * b3 - a3 * b2)) ^ 2 +
      1 / 5146624 * (896 * (a0 * b3 - a3 * b0) - 1452 * (a1 * b2 - a2 * b1) +
        82 * (a1 * b3 - a3 * b1) + 191 * (a2 * b3 - a3 * b2)) ^ 2 +
      1 / 6666240 * (1860 * (a1 * b2 - a2 * b1) - 118 * (a1 * b3 - a3 * b1) +
        419 * (a2 * b3 - a3 * b2)) ^ 2 +
      1 / 209927040 * (7054 * (a1 * b3 - a3 * b1) - 8087 * (a2 * b3 - a3 * b2)) ^ 2 +
      29181 / 225728 * (a2 * b3 - a3 * b2) ^ 2 = 0 := by
    linear_combination
      (3 / 104 * (a0 * b1 + a1 * b0) + 717 / 416 * (a0 * b2 + a2 * b0) +
        271 / 832 * (a0 * b3 + a3 * b0) - 275 / 208 * (a1 * b1) + 2167 / 416 * (a1 * b2 + a2 * b1) +
        53 / 26 * (a1 * b3 + a3 * b1) + 191 / 832 * (a2 * b2) - 3191 / 1664 * (a2 * b3 + a3 * b2) +
        1835 / 1664 * (a3 * b3)) * h0 +
      (-11 / 104 * (a0 * b1 + a1 * b0) + 101 / 416 * (a0 * b2 + a2 * b0) -
        179 / 832 * (a0 * b3 + a3 * b0) + 367 / 208 * (a1 * b1) - 839 / 416 * (a1 * b2 + a2 * b1) -
        15 / 26 * (a1 * b3 + a3 * b1) + 2317 / 832 * (a2 * b2) - 917 / 1664 * (a2 * b3 + a3 * b2) -
        1543 / 1664 * (a3 * b3)) * h1 +
      (1 / 26 * (a0 * b1 + a1 * b0) + 11 / 26 * (a0 * b2 + a2 * b0) +
        15 / 52 * (a0 * b3 + a3 * b0) - 35 / 26 * (a1 * b1) + 185 / 104 * (a1 * b2 + a2 * b1) -
        7 / 13 * (a1 * b3 + a3 * b1) + 81 / 104 * (a2 * b2) + 101 / 104 * (a2 * b3 + a3 * b2) +
        19 / 104 * (a3 * b3)) * h2 +
      (-1 / 52 * (a0 * b1 + a1 * b0) - 11 / 52 * (a0 * b2 + a2 * b0) -
        21 / 416 * (a0 * b3 + a3 * b0) - 47 / 104 * (a1 * b1) - 55 / 208 * (a1 * b2 + a2 * b1) +
        47 / 104 * (a1 * b3 + a3 * b1) + 551 / 416 * (a2 * b2) - 263 / 832 * (a2 * b3 + a3 * b2) -
        41 / 832 * (a3 * b3)) * h3 +
      (-3 / 52 * (a0 * b1 + a1 * b0) - 33 / 52 * (a0 * b2 + a2 * b0) -
        63 / 416 * (a0 * b3 + a3 * b0) + 67 / 104 * (a1 * b1) - 217 / 208 * (a1 * b2 + a2 * b1) +
        7 / 104 * (a1 * b3 + a3 * b1) + 597 / 416 * (a2 * b2) + 131 / 832 * (a2 * b3 + a3 * b2) +
        157 / 832 * (a3 * b3)) * h4 +
      (23 / 52 * (a0 * b1 + a1 * b0) - 79 / 104 * (a0 * b2 + a2 * b0) -
        11 / 416 * (a0 * b3 + a3 * b0) + 275 / 104 * (a1 * b1) - 1023 / 208 * (a1 * b2 + a2 * b1) -
        293 / 104 * (a1 * b3 + a3 * b1) - 4035 / 416 * (a2 * b2) +
        2519 / 832 * (a2 * b3 + a3 * b2) - 943 / 832 * (a3 * b3)) * h5
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := eq_zero_of_sum_sq_ten hsum
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> linarith

theorem inner_eq_sum_four (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
  ring

theorem sixNormals_ne_zero (i : Fin 6) : sixNormals i ≠ 0 := by
  intro h
  have h' : ⟪sixNormals i, sixNormals i⟫ = 0 := by rw [h, inner_zero_left]
  rw [inner_eq_sum_four] at h'
  fin_cases i <;> simp [sixNormals] at h' <;> norm_num at h'

/-- The hyperplanes orthogonal to `sixNormals` do phase retrieval. -/
theorem hyperplanesDoPR_sixNormals : SubspacesDoPR fun i => (ℝ ∙ sixNormals i)ᗮ := by
  rw [hyperplanesDoPR_iff_nonsingular sixNormals_ne_zero]
  intro u v huv
  simp only [← real_inner_self_eq_norm_sq, inner_eq_sum_four] at huv
  have h0 := huv 0
  have h1 := huv 1
  have h2 := huv 2
  have h3 := huv 3
  have h4 := huv 4
  have h5 := huv 5
  simp [sixNormals] at h0 h1 h2 h3 h4 h5
  have key := sixNormals_products (a0 := u 0) (a1 := u 1) (a2 := u 2) (a3 := u 3) (b0 := v 0)
    (b1 := v 1) (b2 := v 2) (b3 := v 3) (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
    (by linear_combination h5)
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne.1 (PiLp.ext h)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne.2 (PiLp.ext h)
  refine mul_ne_zero hi hj ?_
  obtain ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, h30, h31, h32, h33⟩ :=
    key
  fin_cases i <;> fin_cases j <;> assumption

/-- **Six hyperplanes in `ℝ^4` can do phase retrieval** (Theorem 4.2 and Corollary 4.3 of
arXiv:1703.02678), while the lines orthogonal to them do not. -/
theorem exists_hyperplanesDoPR_four : ∃ φ : Fin 6 → EuclideanSpace ℝ (Fin 4), (∀ i, φ i ≠ 0) ∧
    SubspacesDoPR (fun i => (ℝ ∙ φ i)ᗮ) ∧ ¬ SubspacesDoPR fun i => ℝ ∙ φ i := by
  refine ⟨sixNormals, sixNormals_ne_zero, hyperplanesDoPR_sixNormals, fun h => ?_⟩
  have h1 := le_card_of_linesDoPR h
  simp at h1

end Four

section Three

/-- The normal vectors `e₁, e₂, e₁ - e₂, e₂ - e₃, e₁ - e₃` in `ℝ^3`. -/
def fiveNormals : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1, -1, 0], !₂[0, 1, -1], !₂[1, 0, -1]]

/-- The equations of the five hyperplanes have no common solution with `u, v ≠ 0`. -/
theorem fiveNormals_products {a0 a1 a2 b0 b1 b2 : ℝ}
    (h0 : a0 * b0 = a0 * b0 + a1 * b1 + a2 * b2) (h1 : a1 * b1 = a0 * b0 + a1 * b1 + a2 * b2)
    (h2 : (a0 - a1) * (b0 - b1) = 2 * (a0 * b0 + a1 * b1 + a2 * b2))
    (h3 : (a1 - a2) * (b1 - b2) = 2 * (a0 * b0 + a1 * b1 + a2 * b2))
    (h4 : (a0 - a2) * (b0 - b2) = 2 * (a0 * b0 + a1 * b1 + a2 * b2)) :
    (a0 * b0 = 0 ∧ a0 * b1 = 0 ∧ a0 * b2 = 0) ∧ (a1 * b0 = 0 ∧ a1 * b1 = 0 ∧ a1 * b2 = 0) ∧
      (a2 * b0 = 0 ∧ a2 * b1 = 0 ∧ a2 * b2 = 0) := by
  have key : ∀ {x y : ℝ}, x + y = 0 → 0 ≤ x * y → x = 0 ∧ y = 0 := by
    intro x y h h'
    have hy : y = -x := by linarith
    subst hy
    have : x * x = 0 := le_antisymm (by linarith) (mul_self_nonneg x)
    have hx := mul_self_eq_zero.1 this
    exact ⟨hx, by rw [hx, neg_zero]⟩
  have h01 : a0 * b1 + a1 * b0 = 0 := by linarith
  obtain ⟨e01, e10⟩ := key h01 (by
    rw [show a0 * b1 * (a1 * b0) = a0 * b0 * (a1 * b1) by ring,
      show a0 * b0 = a1 * b1 by linarith]
    exact mul_self_nonneg _)
  have e : a0 * b0 * (a1 * b1) = 0 := by
    rw [show a0 * b0 * (a1 * b1) = a0 * b1 * (a1 * b0) by ring, e01, zero_mul]
  have e00 : a0 * b0 = 0 := by
    rw [show a1 * b1 = a0 * b0 by linarith] at e
    exact mul_self_eq_zero.1 e
  have e11 : a1 * b1 = 0 := by linarith
  have e22 : a2 * b2 = 0 := by linarith
  obtain ⟨e12, e21⟩ := key (show a1 * b2 + a2 * b1 = 0 by linarith) (by
    rw [show a1 * b2 * (a2 * b1) = a1 * b1 * (a2 * b2) by ring, e11, zero_mul])
  obtain ⟨e02, e20⟩ := key (show a0 * b2 + a2 * b0 = 0 by linarith) (by
    rw [show a0 * b2 * (a2 * b0) = a0 * b0 * (a2 * b2) by ring, e00, zero_mul])
  exact ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, e20, e21, e22⟩

theorem inner_eq_sum_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem fiveNormals_ne_zero (i : Fin 5) : fiveNormals i ≠ 0 := by
  intro h
  have h' : ⟪fiveNormals i, fiveNormals i⟫ = 0 := by rw [h, inner_zero_left]
  rw [inner_eq_sum_three] at h'
  fin_cases i <;> simp [fiveNormals] at h'

/-- **Five vectors in `ℝ^3` that do not do phase retrieval, although their hyperplanes do** (Example
3.9 of arXiv:1703.02678, with the same hyperplanes). -/
theorem exists_hyperplanesDoPR_not_linesDoPR_three : ∃ φ : Fin 5 → EuclideanSpace ℝ (Fin 3),
    (∀ i, φ i ≠ 0) ∧ SubspacesDoPR (fun i => (ℝ ∙ φ i)ᗮ) ∧ ¬ SubspacesDoPR fun i => ℝ ∙ φ i := by
  refine ⟨fiveNormals, fiveNormals_ne_zero, ?_, ?_⟩
  · rw [hyperplanesDoPR_iff_nonsingular fiveNormals_ne_zero]
    intro u v huv
    simp only [← real_inner_self_eq_norm_sq, inner_eq_sum_three] at huv
    have h0 := huv 0
    have h1 := huv 1
    have h2 := huv 2
    have h3 := huv 3
    have h4 := huv 4
    simp [fiveNormals] at h0 h1 h2 h3 h4
    have key := fiveNormals_products (a0 := u 0) (a1 := u 1) (a2 := u 2) (b0 := v 0) (b1 := v 1)
      (b2 := v 2) (by linear_combination h0) (by linear_combination h1)
      (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne.1 (PiLp.ext h)
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne.2 (PiLp.ext h)
    refine mul_ne_zero hi hj ?_
    obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := key
    fin_cases i <;> fin_cases j <;> assumption
  · rw [linesDoPR_iff_nonsingular]
    intro h
    rcases h !₂[0, 0, 1] !₂[1, 1, 1] fun i => by
      rw [inner_eq_sum_three, inner_eq_sum_three]
      fin_cases i <;> simp [fiveNormals] with h1 | h1
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
      simp at this
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
      simp at this

end Three

section FullSpark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If every hyperplane through the origin contains only finitely many points of a curve, there are
arbitrarily many parameters such that at most `dim E` of the points are linearly independent. -/
theorem exists_finset_linearIndepOn {c : ℝ → E} (hc : ∀ v : E, v ≠ 0 → {t | ⟪c t, v⟫ = 0}.Finite)
    (n : ℕ) : ∃ T : Finset ℝ, T.card = n ∧
      ∀ S : Finset ℝ, S ⊆ T → S.card ≤ finrank ℝ E → LinearIndepOn ℝ c (S : Set ℝ) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, rfl, fun S hS _ => ?_⟩
    rw [Finset.subset_empty.1 hS, Finset.coe_empty]
    exact linearIndepOn_empty ℝ c
  | succ n ih =>
    obtain ⟨T, hT, hTi⟩ := ih
    have hfin : ∀ S : Finset ℝ, S.card < finrank ℝ E →
        {t | c t ∈ span ℝ (c '' (S : Set ℝ))}.Finite := by
      intro S hS
      have h1 : span ℝ (c '' (S : Set ℝ)) ≠ ⊤ := by
        intro h1
        have h2 := finrank_span_finset_le_card (R := ℝ) (S.image c)
        rw [Finset.coe_image, Set.finrank, h1, finrank_top] at h2
        exact absurd (h2.trans Finset.card_image_le) (not_le.2 hS)
      obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_span_ne_top h1
      refine (hc v hv).subset fun t ht => ?_
      have h2 : span ℝ (c '' (S : Set ℝ)) ≤ (ℝ ∙ v)ᗮ := by
        rw [span_le]
        intro s hs
        rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_left]
        exact hv' s hs
      exact mem_orthogonal_singleton_iff_inner_left.1 (h2 ht)
    have hbad : ((T : Set ℝ) ∪ ⋃ S ∈ T.powerset.filter fun S => S.card < finrank ℝ E,
        {t | c t ∈ span ℝ (c '' (S : Set ℝ))}).Finite :=
      T.finite_toSet.union (Set.Finite.biUnion (Finset.finite_toSet _) fun S hS =>
        hfin S (Finset.mem_filter.1 hS).2)
    obtain ⟨t, ht⟩ := hbad.exists_notMem
    rw [Set.mem_union, not_or] at ht
    have htT : t ∉ T := fun h => ht.1 h
    refine ⟨insert t T, by rw [Finset.card_insert_of_notMem htT, hT], fun S hS hSc => ?_⟩
    by_cases h : t ∈ S
    · have h1 : S.erase t ⊆ T := fun s hs =>
        (Finset.mem_insert.1 (hS (Finset.mem_of_mem_erase hs))).resolve_left
          (Finset.ne_of_mem_erase hs)
      have h2 : (S.erase t).card < finrank ℝ E := by
        have := Finset.card_erase_lt_of_mem h
        omega
      rw [← Finset.insert_erase h, Finset.coe_insert]
      refine (hTi _ h1 h2.le).insert fun h3 => ht.2 ?_
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩))
        h3
    · exact hTi S (fun s hs => (Finset.mem_insert.1 (hS hs)).resolve_left
        fun h' => h (h' ▸ hs)) hSc

/-- If every hyperplane through the origin contains only finitely many points of a curve, some
`2 d - 1` points of the curve do phase retrieval in dimension `d`. -/
theorem exists_linesDoPR_of_curve {d : ℕ} (hd : finrank ℝ E = d) {c : ℝ → E}
    (hc : ∀ v : E, v ≠ 0 → {t | ⟪c t, v⟫ = 0}.Finite) :
    ∃ t : Fin (2 * d - 1) → ℝ, SubspacesDoPR fun i => ℝ ∙ c (t i) := by
  classical
  subst hd
  obtain ⟨T, hT, hTi⟩ := exists_finset_linearIndepOn hc (2 * finrank ℝ E - 1)
  have key : ∀ S : Finset ℝ, S ⊆ T → finrank ℝ E ≤ S.card → span ℝ (c '' (S : Set ℝ)) = ⊤ := by
    intro S hS hSc
    obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq hSc
    have h1 := (hTi S' (hS'.trans hS) hS'c.le).linearIndependent
    have h2 := h1.span_eq_top_of_card_eq_finrank' (by
      rw [← hS'c]
      exact Fintype.card_coe S')
    rw [← top_le_iff, ← h2]
    refine span_mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s, hS' s.2, rfl⟩
  let e : Fin (2 * finrank ℝ E - 1) ≃ T := (T.equivFinOfCardEq hT).symm
  refine ⟨fun i => e i, ?_⟩
  rw [linesDoPR_iff_complement]
  intro I
  have himg : ∀ J : Finset (Fin (2 * finrank ℝ E - 1)), finrank ℝ E ≤ J.card →
      span ℝ ((fun i => c (e i)) '' (J : Set (Fin (2 * finrank ℝ E - 1)))) = ⊤ := by
    intro J hJ
    have hinj : Function.Injective fun i => ((e i : T) : ℝ) :=
      Subtype.val_injective.comp e.injective
    have h1 := key (J.image fun i => ((e i : T) : ℝ))
      (by
        intro s hs
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact (e i).2)
      (by rwa [Finset.card_image_of_injective _ hinj])
    rwa [Finset.coe_image, Set.image_image] at h1
  have hcard := Finset.card_add_card_compl (Finset.univ.filter fun i => i ∈ I)
  rw [Fintype.card_fin] at hcard
  have hI : ((Finset.univ.filter fun i => i ∈ I : Finset (Fin (2 * finrank ℝ E - 1))) :
      Set (Fin (2 * finrank ℝ E - 1))) = I := by ext; simp
  rcases le_or_gt (finrank ℝ E) (Finset.univ.filter fun i => i ∈ I).card with h | h
  · left
    have := himg _ h
    rwa [hI] at this
  · right
    have := himg (Finset.univ.filter fun i => i ∈ I)ᶜ (by omega)
    rwa [Finset.coe_compl, hI] at this

end FullSpark

section AllDimensions

/-- A curve on a quadratic cone in `ℝ^(m + 3)`: the coordinates are `∑ k ≤ m + 1, t ^ (2 k)` and
`1, t, …, t ^ (m + 1)`. -/
def coneCurve (m : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 3)) :=
  WithLp.toLp 2 (Fin.cons (∑ k ∈ range (m + 2), t ^ (2 * k)) fun i : Fin (m + 2) => t ^ (i : ℕ))

theorem inner_coneCurve (m : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin (m + 3))) :
    ⟪coneCurve m t, v⟫ = (∑ k ∈ range (m + 2), t ^ (2 * k)) * v 0 +
      ∑ i : Fin (m + 2), t ^ (i : ℕ) * v i.succ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ (n := m + 2),
    coneCurve, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A hyperplane through the origin contains only finitely many points of `coneCurve`. -/
theorem finite_coneCurve (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 3))) (hv : v ≠ 0) :
    {t | ⟪coneCurve m t, v⟫ = 0}.Finite := by
  classical
  let p : Polynomial ℝ := (∑ k ∈ range (m + 2), Polynomial.X ^ (2 * k)) * Polynomial.C (v 0) +
    ∑ i : Fin (m + 2), Polynomial.X ^ (i : ℕ) * Polynomial.C (v i.succ)
  have hp : ∀ t, p.eval t = ⟪coneCurve m t, v⟫ := by
    intro t
    rw [inner_coneCurve]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hp0 : p ≠ 0 := by
    intro hp0
    have hcoeff : ∀ j, p.coeff j = (∑ k ∈ range (m + 2), if j = 2 * k then 1 else 0) * v 0 +
        ∑ i : Fin (m + 2), if j = (i : ℕ) then v i.succ else 0 := by
      intro j
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff,
        Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
    have h0 : v 0 = 0 := by
      have h1 := hcoeff (2 * (m + 1))
      rw [hp0, Polynomial.coeff_zero, Finset.sum_eq_single (m + 1) (fun k _ hk => by
          rw [ite_eq_right]; omega) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
        Finset.sum_eq_zero fun i _ => by
          have := i.2
          rw [ite_eq_right]
          omega] at h1
      simpa using h1.symm
    refine hv (PiLp.ext fun j => ?_)
    refine Fin.cases h0 (fun i => ?_) j
    have h1 := hcoeff i
    rw [hp0, Polynomial.coeff_zero, h0, mul_zero, zero_add, Finset.sum_eq_single i (fun k _ hk => by
      rw [ite_eq_right]
      exact fun h => hk (Fin.ext h.symm)) (fun h => absurd (Finset.mem_univ i) h)] at h1
    simpa using h1.symm
  refine (p.roots.toFinset.finite_toSet).subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp]
  exact ht

/-- **Phase retrieval by vectors without phase retrieval by their hyperplanes** (Examples 3.6 and
3.8 and Corollary 3.7 of arXiv:1703.02678): for `d ≥ 3` there are `2 d - 1` vectors in `ℝ^d` that do
phase retrieval, while the hyperplanes orthogonal to them do not do norm retrieval and hence do not
do phase retrieval. -/
theorem exists_linesDoPR_not_hyperplanesDoNR {d : ℕ} (hd : 3 ≤ d) :
    ∃ φ : Fin (2 * d - 1) → EuclideanSpace ℝ (Fin d), (∀ i, φ i ≠ 0) ∧
      SubspacesDoPR (fun i => ℝ ∙ φ i) ∧ ¬ SubspacesDoNR (fun i => (ℝ ∙ φ i)ᗮ) ∧
      ¬ SubspacesDoPR fun i => (ℝ ∙ φ i)ᗮ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  obtain ⟨t, ht⟩ := exists_linesDoPR_of_curve (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (finite_coneCurve m)
  have hne : ∀ s, coneCurve m s ≠ 0 := by
    intro s h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 3)) => x (Fin.succ 0)) h
    simp [coneCurve] at this
  -- two vectors whose projections to all hyperplanes are orthogonal
  let e : EuclideanSpace ℝ (Fin (m + 3)) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin (m + 3)) := e + EuclideanSpace.single (Fin.succ 0) 1
  have hef : ⟪e, f⟫ = 1 := by
    have h01 : (0 : Fin (m + 3)) ≠ Fin.succ 0 := (Fin.succ_ne_zero 0).symm
    simp only [e, f, inner_add_right, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply, h01, ite_true, ite_false, add_zero]
  have hc : ∀ s, ⟪coneCurve m s, e⟫ * ⟪coneCurve m s, f⟫ = ‖coneCurve m s‖ ^ 2 := by
    intro s
    have h1 : ⟪coneCurve m s, e⟫ = ∑ k ∈ range (m + 2), s ^ (2 * k) := by
      simp [e, coneCurve, EuclideanSpace.inner_single_right]
    have h2 : ⟪coneCurve m s, f⟫ = ∑ k ∈ range (m + 2), s ^ (2 * k) + 1 := by
      rw [inner_add_right, h1]
      simp [coneCurve, EuclideanSpace.inner_single_right]
    have h3 : ∑ i : Fin (m + 2), s ^ (i : ℕ) * s ^ (i : ℕ) = ∑ k ∈ range (m + 2), s ^ (2 * k) := by
      rw [← Fin.sum_univ_eq_sum_range fun k => s ^ (2 * k)]
      exact Finset.sum_congr rfl fun i _ => by rw [← pow_add, two_mul]
    rw [h1, h2, ← real_inner_self_eq_norm_sq, inner_coneCurve]
    simp only [coneCurve, Fin.cons_zero, Fin.cons_succ, h3]
    ring
  have hnr : ¬ SubspacesDoNR fun i => (ℝ ∙ coneCurve m (t i))ᗮ := by
    intro h
    have h1 := h (e + f) (e - f) fun i => by
      rw [norm_starProjection_eq_iff, show e + f + (e - f) = (2 : ℝ) • e by rw [two_smul]; abel,
        show e + f - (e - f) = (2 : ℝ) • f by rw [two_smul]; abel, map_smul, inner_smul_left,
        inner_smul_right, inner_starProjection_hyperplane, hc, hef,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne _))), sub_self, mul_zero, mul_zero]
    have h2 := norm_add_sq_real e f
    have h3 := norm_sub_sq_real e f
    rw [h1, h3, hef] at h2
    linarith
  exact ⟨fun i => coneCurve m (t i), fun i => hne _, ht, hnr, fun h => hnr h.doNR⟩

end AllDimensions

end TopComb.PhaseRetrieval
