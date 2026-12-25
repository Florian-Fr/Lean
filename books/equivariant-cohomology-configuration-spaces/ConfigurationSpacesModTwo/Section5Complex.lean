module

public import ConfigurationSpacesModTwo.Basic
public import TopComb.RegularMaps.Corollaries

/-!
# Complex highly regular embeddings (Section 5.4)

Theorem 5.26 on complex `k`-regular embeddings `ℝ^d → ℂ^N` and Theorem 5.28 on complex `l`-skew
embeddings `ℂ^d → ℂ^N`. The bounds for `N` are stated with rational numbers.

In Theorem 5.26 for `d` not a power of two the number `M` of the text is `(d - 1) (k - ε(k))`. The
statement here has `M = (d - 1) (k - ε(k)) / 2`, the degree of the dual class in Theorem 5.13 (2)
that the proof in the text uses. The number of the text would exclude the embedding of
`exists_complex_two_regular`.
-/

public section

noncomputable section

open TopComb TopComb.RegularMaps

namespace ConfigurationSpacesModTwo

variable {d k l N : ℕ}

/-- The difference `2^{γ(d)+1} - 2d - 1`, computed with rational numbers. -/
theorem cast_two_pow_γ_succ_sub (d : ℕ) :
    ((2 ^ (γ d + 1) - 2 * d - 1 : ℕ) : ℚ) = 2 ^ (γ d + 1) - 2 * d - 1 := by
  have h : 2 * d + 1 ≤ 2 ^ (γ d + 1) := by
    have := lt_two_pow_γ d
    rw [pow_succ']
    omega
  rw [Nat.sub_sub, Nat.cast_sub h]
  push_cast
  ring

/-- **Theorem 5.26**, `d` a power of two. There is no complex `k`-regular embedding `ℝ^d → ℂ^N` for
`N < (M + k) / 2`, where `M = (d - 1) (k - α(k))`. -/
theorem theorem_5_26_two_pow {a : ℕ} (hd : d = 2 ^ a)
    (hN : (N : ℚ) < ((d - 1) * (k - α k) + k) / 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f :=
  have hd1 : 1 ≤ d := hd ▸ Nat.one_le_two_pow
  not_isComplexRegular_two_pow hd (by
    rw [← Nat.cast_lt (α := ℚ)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (α_le k),
      Nat.cast_pred hd1]
    linarith)

/-- **Theorem 5.26**, all `d ≥ 1`. There is no complex `k`-regular embedding `ℝ^d → ℂ^N` for
`N < (M + k) / 2`, where `M = (d - 1) (k - ε(k)) / 2`. In the text `d` is not a power of two and
`M = (d - 1) (k - ε(k))`; see `exists_complex_two_regular`. -/
theorem theorem_5_26 (hd : 1 ≤ d) (hN : (N : ℚ) < ((d - 1) * (k - ε k) / 2 + k) / 2) :
    ¬∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexRegular k f :=
  not_isComplexRegular_half hd (by
    rw [show ((k : ℚ) - (ε k : ℕ)) = 2 * ((k / 2 : ℕ) : ℚ) by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (Nat.div_add_mod k 2).symm] at hN
    rw [← Nat.cast_lt (α := ℚ)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pred hd]
    linarith)

/-- There is a complex `2`-regular embedding `ℝ⁵ → ℂ⁴`. For `d = 5` and `k = 2` the number
`(M + k) / 2` is `3` for `M = (d - 1) (k - ε(k)) / 2`, and `5` for `M = (d - 1) (k - ε(k))`. -/
theorem exists_complex_two_regular :
    ∃ f : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℂ (Fin 4), IsComplexRegular 2 f :=
  (exists_isComplexRegular_two_iff (c := 3) (by norm_num)).2 le_rfl

/-- The numbers `M` of Theorem 5.28: `2^{γ(d)+1} - 2d - 1` for `l = 2`, `(2d - 1) (l - α(l))` for
`d` a power of two, and `(2^{γ(d)+1} - 2d - 1) (l - ε(l)) / 2`. -/
def IsSkewDegree (d l : ℕ) (M : ℚ) : Prop :=
  (l = 2 ∧ M = 2 ^ (γ d + 1) - 2 * d - 1) ∨
    ((∃ a, d = 2 ^ a) ∧ M = (2 * d - 1) * (l - α l)) ∨
      M = (2 ^ (γ d + 1) - 2 * d - 1) * (l - ε l) / 2

/-- **Theorem 5.28.** Let `d, l ≥ 1`. There is no complex `l`-skew embedding `ℂ^d → ℂ^N` for
`N ≤ d + (M - l - 2) / 2`, where `M` is one of the numbers of `IsSkewDegree`. In the text the third
number is taken for `d ≥ 3` that are not powers of two; here for all `d ≥ 1`. -/
theorem theorem_5_28 {M : ℚ} (hd : 1 ≤ d) (hl : 1 ≤ l) (hM : IsSkewDegree d l M)
    (hN : (N : ℚ) ≤ d + (M - l - 2) / 2) :
    ¬∃ f : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin N), IsComplexSkewEmbedding l f := by
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ℚ) = M ∧ ((l = 2 ∧ m = 2 ^ (γ d + 1) - 2 * d - 1) ∨
      ((∃ a, d = 2 ^ a) ∧ m = (2 * d - 1) * (l - α l)) ∨
        m = (2 ^ (γ d + 1) - 2 * d - 1) * (l / 2)) := by
    rcases hM with ⟨h, rfl⟩ | ⟨h, rfl⟩ | rfl
    · exact ⟨_, cast_two_pow_γ_succ_sub d, .inl ⟨h, rfl⟩⟩
    · refine ⟨_, ?_, .inr (.inl ⟨h, rfl⟩)⟩
      rw [Nat.cast_mul, Nat.cast_sub (α_le l), Nat.cast_pred (by omega), Nat.cast_mul,
        Nat.cast_ofNat]
    · refine ⟨_, ?_, .inr (.inr rfl)⟩
      rw [Nat.cast_mul, cast_two_pow_γ_succ_sub,
        show ((l : ℚ) - (ε l : ℕ)) = 2 * ((l / 2 : ℕ) : ℚ) by
        rw [sub_eq_iff_eq_add]
        exact_mod_cast (Nat.div_add_mod l 2).symm]
      ring
  refine not_isComplexSkewEmbedding_of_le hd hl hm' ?_
  rw [← hm] at hN
  rw [← Nat.cast_le (α := ℚ)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end ConfigurationSpacesModTwo
