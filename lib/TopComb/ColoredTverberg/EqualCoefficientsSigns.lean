module

public import TopComb.ColoredTverberg.EqualCoefficients
public import TopComb.LinAlg.AlgebraicallyIndependentPoint

/-!
# Colored Tverberg partitions with equal coefficients and prescribed signs

Let `F i`, `i < (r - 1) d + 1`, be color classes of `r` points of `ℝ^d` such that the coordinates of
all points are algebraically independent, and let `M` be a set of colors. There are a partition of
the points into `r` sets with one point of every color and coefficients `α i ≠ 0` with sum `1` such
that all `r` sets have the same affine combination with these coefficients, and such that either
exactly the coefficients of the colors in `M` are negative, or exactly the other coefficients are
negative (`TopComb.exists_equal_coefficients_signs`).

For `M = ∅` this is the theorem of P. Soberón on colored Tverberg partitions with equal
coefficients, which is applied to the classes `F i` for `i ∈ M` and `-F i` for `i ∉ M`. For
algebraically independent points the sum of the coefficients of the original points is not zero
(`TopComb.eq_zero_of_colorful_sums_eq`).

## References

* I. Bárány, P. Soberón, *Tverberg plus minus*, Discrete Comput. Geom. 60 (2018), 588–598,
  arXiv:1612.05630, Section 4.
* P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*, Combinatorica 35
  (2015), 235–252, arXiv:1204.1202.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace TopComb

/-- Let `F i` be classes of `r` points of `ℝ^d` with algebraically independent coordinates, and let
`σ i` be permutations. If the combinations `∑ i, α i • F i (σ i j)`, over a set `s` of classes,
agree for all `j`, then all coefficients vanish, provided that `s` has at most `(r - 1) d` elements,
and also if `s` has one more element and the sum of the coefficients is zero. -/
theorem eq_zero_of_colorful_sums_eq {ι : Type*} {r d : ℕ} {F : ι → Fin r → Fin d → ℝ}
    (hF : AlgebraicIndependent ℚ fun p : ι × Fin r × Fin d => F p.1 p.2.1 p.2.2) (hr : 1 ≤ r)
    (σ : ι → Equiv.Perm (Fin r)) (s : Finset ι) {α : ι → ℝ} {z : Fin d → ℝ}
    (hs : #s ≤ (r - 1) * d ∨ #s ≤ (r - 1) * d + 1 ∧ ∑ i ∈ s, α i = 0)
    (h : ∀ j, ∑ i ∈ s, α i • F i (σ i j) = z) : ∀ i ∈ s, α i = 0 := by
  classical
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℚ, ε * ∑ i ∈ s, α i = 0 ∧
      (#s ≤ (r - 1) * d ∨ #s ≤ (r - 1) * d + 1 ∧ ε = 1) := by
    rcases hs with hs | ⟨hs, hγ⟩
    exacts [⟨0, by simp, .inl hs⟩, ⟨1, by simp [hγ], .inr ⟨hs, rfl⟩⟩]
  let j₀ : Fin r := ⟨0, hr⟩
  let A : ((Fin r × Fin d) ⊕ Unit) → s → MvPolynomial (ι × Fin r × Fin d) ℚ :=
    Sum.elim (fun q i => MvPolynomial.X (i.1, σ i.1 q.1, q.2) -
      MvPolynomial.X (i.1, σ i.1 j₀, q.2)) fun _ _ => C ε
  have hA : ∀ (y : ι × Fin r × Fin d → ℝ) (v : s → ℝ), (∀ q, ∑ i, v i * aeval y (A q i) = 0) ↔
      (∀ j l, ∑ i, v i * (y (i.1, σ i.1 j, l) - y (i.1, σ i.1 j₀, l)) = 0) ∧
        (ε : ℝ) * ∑ i, v i = 0 := by
    intro y v
    rw [Sum.forall]
    refine and_congr ?_ ?_
    · simp [A]
    · simp only [A, Sum.elim_inr, forall_const, algHom_C, eq_ratCast, mul_comm (ε : ℝ), sum_mul]
  -- the special points: the coordinates are the unit vectors, and at most one row is zero
  let P := {j : Fin r // j ≠ j₀} × Fin d
  obtain ⟨q, hq, hqs⟩ : ∃ q : ι → Option P, Set.InjOn q s ∧ ∀ i ∈ s, q i = none → ε = 1 := by
    have hP : Fintype.card P = (r - 1) * d := by simp [P, Fintype.card_subtype_compl]
    let T : Finset (Option P) := if ε = 1 then univ else univ.erase none
    have hT : #s ≤ #T := by
      rcases hεs with h1 | ⟨h1, h2⟩
      · refine h1.trans (hP ▸ ?_)
        simp only [T]
        split_ifs
        · rw [card_univ, Fintype.card_option]
          exact Nat.le_succ _
        · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Nat.add_sub_cancel]
      · rwa [show T = univ from ite_eq_left h2, card_univ, Fintype.card_option, hP]
    obtain ⟨q, hq, hinj⟩ := (finite_toSet s).exists_injOn_of_encard_le (t := (T : Set (Option P)))
      (by simpa only [Set.encard_coe_eq_coe_finsetCard] using Nat.cast_le.2 hT)
    refine ⟨q, hinj, fun i hi h1 => ?_⟩
    by_contra h2
    have h3 : q i ∈ T := hq hi
    rw [h1, show T = univ.erase none from ite_eq_right h2] at h3
    exact notMem_erase _ _ h3
  let y : ι × Fin r × Fin d → ℝ := fun p =>
    if ∃ x : P, q p.1 = some x ∧ σ p.1 x.1 = p.2.1 ∧ x.2 = p.2.2 then 1 else 0
  have hy0 : ∀ i l, y (i, σ i j₀, l) = 0 := by
    intro i l
    refine ite_eq_right ?_
    rintro ⟨x, -, hx, -⟩
    exact x.1.2 ((σ i).injective hx)
  have hy1 : ∀ i (x : P), y (i, σ i x.1, x.2) = if q i = some x then 1 else 0 := by
    intro i x
    refine if_congr ⟨?_, fun h => ⟨x, h, rfl, rfl⟩⟩ rfl rfl
    rintro ⟨x', hx, h1, h2⟩
    rw [hx, show x' = x from Prod.ext (Subtype.ext ((σ i).injective h1)) h2]
  have hy : ∀ v : s → ℝ, (∀ q, ∑ i, v i * aeval y (A q i) = 0) → v = 0 := by
    intro v hv
    obtain ⟨h1, h2⟩ := (hA y v).1 hv
    have h3 : ∀ i : s, q i ≠ none → v i = 0 := by
      intro i hi
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hi
      have h4 := h1 x.1 x.2
      simp only [hy0, hy1, sub_zero] at h4
      rw [sum_eq_single i (fun k _ hk => ?_) fun h => absurd (mem_univ i) h] at h4
      · simpa [hx] using h4
      · rw [ite_eq_right fun h => hk (Subtype.ext (hq k.2 i.2 (h.trans hx.symm))), mul_zero]
    funext i
    by_cases hi : q i = none
    · rw [hqs i i.2 hi, Rat.cast_one, one_mul, sum_eq_single i (fun k _ hk => ?_)
        fun h => absurd (mem_univ i) h] at h2
      · exact h2
      · exact h3 k fun h => hk (Subtype.ext (hq k.2 i.2 (h.trans hi.symm)))
    · exact h3 i hi
  have h3 := eq_zero_of_algebraicIndependent A hF y hy (v := fun i => α i) ((hA _ _).2
    ⟨fun j l => ?_, ?_⟩)
  · exact fun i hi => congrFun h3 ⟨i, hi⟩
  · have h4 : ∀ j, ∑ i ∈ s, α i * F i (σ i j) l = z l := fun j => by
      rw [← h j, Finset.sum_apply]
      rfl
    rw [sum_coe_sort s fun i => α i * (F i (σ i j) l - F i (σ i j₀) l)]
    simp only [mul_sub, sum_sub_distrib, h4, sub_self]
  · rw [sum_coe_sort s α, hε]

/-- **Colored Tverberg partitions with equal coefficients and prescribed signs.** Let `F i`, for
`i < (r - 1) d + 1`, be classes of `r` points of `ℝ^d` such that the coordinates of all points are
algebraically independent, and let `M` be a set of classes. The points can be partitioned into the
`r` sets `{F i (σ i j) | i}`, `j < r`, with one point of every class, such that some coefficients
`α i` with sum `1` give the same point `∑ i, α i • F i (σ i j)` for all `j`, and such that either
`α i > 0` for `i ∈ M` and `α i < 0` for `i ∉ M`, or `α i < 0` for `i ∈ M` and `α i > 0` for `i ∉ M`.
This is Theorem 4.1 of I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630. -/
theorem exists_equal_coefficients_signs {r d : ℕ} (hr : 1 ≤ r)
    {F : Fin ((r - 1) * d + 1) → Fin r → Fin d → ℝ}
    (hF : AlgebraicIndependent ℚ fun p : Fin ((r - 1) * d + 1) × Fin r × Fin d =>
      F p.1 p.2.1 p.2.2) (M : Finset (Fin ((r - 1) * d + 1))) :
    ∃ (σ : Fin ((r - 1) * d + 1) → Equiv.Perm (Fin r)) (α : Fin ((r - 1) * d + 1) → ℝ)
      (z : Fin d → ℝ), ∑ i, α i = 1 ∧ (∀ j, ∑ i, α i • F i (σ i j) = z) ∧
        (((∀ i ∈ M, 0 < α i) ∧ ∀ i ∉ M, α i < 0) ∨ ((∀ i ∈ M, α i < 0) ∧ ∀ i ∉ M, 0 < α i)) := by
  let ε : Fin ((r - 1) * d + 1) → ℝ := fun i => if i ∈ M then 1 else -1
  have hε : ∀ i, ε i ≠ 0 := fun i => by
    simp only [ε]
    split_ifs <;> norm_num
  obtain ⟨σ, β, hβ, -, hβ1, hβF⟩ := exists_equal_coefficients hr fun i j => ε i • F i j
  let j₀ : Fin r := ⟨0, hr⟩
  let α : Fin ((r - 1) * d + 1) → ℝ := fun i => β i * ε i
  have hα : ∀ j, ∑ i, α i • F i (σ i j) = ∑ i, α i • F i (σ i j₀) := fun j => by
    simpa only [α, mul_smul] using hβF j j₀
  have hγ : ∑ i, α i ≠ 0 := by
    intro hγ
    have h1 := eq_zero_of_colorful_sums_eq hF hr σ univ (.inr ⟨by simp, hγ⟩) hα
    refine one_ne_zero (α := ℝ) (hβ1.symm.trans (sum_eq_zero fun i hi => ?_))
    exact (mul_eq_zero.1 (h1 i hi)).resolve_right (hε i)
  have hne : ∀ i, β i ≠ 0 := by
    intro i₀ h0
    have h1 : ∀ j, ∑ i ∈ univ.erase i₀, α i • F i (σ i j) = ∑ i, α i • F i (σ i j₀) := fun j => by
      rw [← hα j]
      exact sum_erase _ (by simp only [α, h0, zero_mul, zero_smul])
    have h2 := eq_zero_of_colorful_sums_eq hF hr σ (univ.erase i₀) (.inl (by simp)) h1
    refine hγ (sum_eq_zero fun i _ => ?_)
    by_cases hi : i = i₀
    · simp only [α, hi, h0, zero_mul]
    · exact h2 i (mem_erase.2 ⟨hi, mem_univ i⟩)
  have hpos : ∀ i, 0 < β i := fun i => lt_of_le_of_ne (hβ i) (hne i).symm
  have h1 : ∀ i ∈ M, α i = β i := fun i hi => by simp [α, ε, hi]
  have h2 : ∀ i ∉ M, α i = -β i := fun i hi => by simp [α, ε, hi]
  refine ⟨σ, fun i => (∑ i, α i)⁻¹ * α i, (∑ i, α i)⁻¹ • ∑ i, α i • F i (σ i j₀), ?_, fun j => ?_,
    ?_⟩
  · rw [← mul_sum, inv_mul_cancel₀ hγ]
  · simp only [mul_smul]
    rw [← smul_sum, hα]
  · rcases lt_or_gt_of_ne hγ with h | h
    · refine .inr ⟨fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [h1 i hi]
        exact mul_neg_of_neg_of_pos (inv_neg''.2 h) (hpos i)
      · dsimp only
        rw [h2 i hi]
        exact mul_pos_of_neg_of_neg (inv_neg''.2 h) (neg_neg_of_pos (hpos i))
    · refine .inl ⟨fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [h1 i hi]
        exact mul_pos (inv_pos.2 h) (hpos i)
      · dsimp only
        rw [h2 i hi]
        exact mul_neg_of_pos_of_neg (inv_pos.2 h) (neg_neg_of_pos (hpos i))

end TopComb
