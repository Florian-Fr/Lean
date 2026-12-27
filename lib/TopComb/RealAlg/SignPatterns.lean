module

public import TopComb.Piercing.ManyNets
public import TopComb.RealAlg.Warren

/-!
# The number of sign patterns of real polynomials

Let `f i` be `n` real polynomials of degree at most `D ≥ 1` in `d` variables. The sign patterns are
the vectors `(sign f_i(x))_i` in `{-1, 0, 1}^n` for the points `x`. If `n ≥ d`, there are at most
`(32 e D n / d) ^ d` of them. The patterns with zeros are distinct patterns without zeros of the
`2 n` polynomials `f i ± ε` for small `ε > 0`, and these are counted in `TopComb.RealAlg.Warren`.

For polynomials in one variable an elementary argument gives at most `2 n D + 1` patterns, see
`TopComb.RealAlg.UnivariateSigns`.

## Main definitions

* `RealAlg.signPatterns f`: the set of the sign patterns.

## Main results

* `RealAlg.sum_four_pow_mul_le`: an estimate for the sums that occur in the bounds of Warren.
* `RealAlg.ncard_signPatterns_le`: **the number of sign patterns**.

## References

* H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Trans. Amer. Math. Soc. 133
  (1968), 167–178.
* R. Pollack, M.-F. Roy, *On the number of cells defined by a set of polynomials*, C. R. Acad. Sci.
  Paris 316 (1993), 573–577.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.2.1.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace TopComb.RealAlg

variable {σ ι : Type*}

/-- **The sign patterns** `(sign f_i(x))_i` of a family of real polynomials. -/
def signPatterns (f : ι → MvPolynomial σ ℝ) : Set (ι → SignType) :=
  Set.range fun x : σ → ℝ => fun i => SignType.sign (eval x (f i))

/-- The sum of `4 ^ #S * (2 D) ^ d` over the sets `S` of at most `d` of `N ≥ d ≥ 1` elements is at
most `(8 e D N / d) ^ d`. -/
theorem sum_four_pow_mul_le (κ : Type*) [Fintype κ] {d : ℕ} (hd : 1 ≤ d)
    (hN : d ≤ Fintype.card κ) (D : ℕ) :
    ((∑ S ∈ (univ : Finset (Finset κ)).filter (fun S => #S ≤ d), 4 ^ #S * (2 * D) ^ d : ℕ) : ℝ) ≤
      (8 * Real.exp 1 * D * Fintype.card κ / d) ^ d := by
  classical
  have h0 : #((univ : Finset (Finset κ)).filter fun S => #S ≤ d) =
      ∑ j ∈ Iic d, (Fintype.card κ).choose j := by
    rw [card_eq_sum_card_fiberwise (f := card) (t := Iic d) fun S hS =>
      mem_coe.2 (mem_Iic.2 (mem_filter.1 (mem_coe.1 hS)).2)]
    refine sum_congr rfl fun j hj => ?_
    rw [← card_univ, ← card_powersetCard]
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_Iic.1 hj, h⟩⟩
  have h1 : (∑ S ∈ (univ : Finset (Finset κ)).filter (fun S => #S ≤ d), 4 ^ #S * (2 * D) ^ d) ≤
      (∑ j ∈ Iic d, (Fintype.card κ).choose j) * (4 ^ d * (2 * D) ^ d) := by
    rw [← h0]
    exact sum_le_card_nsmul _ _ _ fun S hS => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hS).2)
  have h2 := Piercing.sum_choose_le_exp_mul_div_pow hd hN
  calc ((∑ S ∈ (univ : Finset (Finset κ)).filter (fun S => #S ≤ d),
        4 ^ #S * (2 * D) ^ d : ℕ) : ℝ)
      ≤ ((∑ j ∈ Iic d, (Fintype.card κ).choose j : ℕ) : ℝ) * ((4 : ℝ) ^ d * (2 * D) ^ d) := by
        exact_mod_cast h1
    _ ≤ (Real.exp 1 * Fintype.card κ / d) ^ d * ((4 : ℝ) ^ d * (2 * D) ^ d) := by gcongr
    _ = (8 * Real.exp 1 * D * Fintype.card κ / d) ^ d := by
        rw [← mul_pow, ← mul_pow]
        ring

/-- The signs of `u` and `u'` agree if those of `u ∓ ε` and `u' ∓ ε` do, for numbers that are zero
or have absolute value at least `2 ε`. -/
private theorem sign_eq_of_shift {u u' ε : ℝ} (hε : 0 < ε) (hu : u = 0 ∨ 2 * ε ≤ |u|)
    (hu' : u' = 0 ∨ 2 * ε ≤ |u'|) (h1 : 0 < (u - ε) * (u' - ε)) (h2 : 0 < (u + ε) * (u' + ε)) :
    SignType.sign u = SignType.sign u' := by
  have key : ∀ v : ℝ, (v = 0 ∨ 2 * ε ≤ |v|) →
      (0 < v ↔ 0 < v - ε) ∧ (v < 0 ↔ v + ε < 0) := by
    intro v hv
    rcases hv with rfl | hv
    · constructor <;> constructor <;> intro h <;> linarith
    · rcases le_or_gt 0 v with h0 | h0
      · rw [abs_of_nonneg h0] at hv
        constructor <;> constructor <;> intro h <;> linarith
      · rw [abs_of_neg h0] at hv
        constructor <;> constructor <;> intro h <;> linarith
  obtain ⟨hp, hn⟩ := key u hu
  obtain ⟨hp', hn'⟩ := key u' hu'
  have hpos : 0 < u ↔ 0 < u' := by
    rw [hp, hp']
    exact pos_iff_pos_of_mul_pos h1
  have hneg : u < 0 ↔ u' < 0 := by
    rw [hn, hn']
    exact neg_iff_neg_of_mul_pos h2
  rcases lt_trichotomy u 0 with h | h | h
  · rw [sign_neg h, sign_neg (hneg.mp h)]
  · have h0 : u' = 0 := by
      rcases lt_trichotomy u' 0 with h' | h' | h'
      · exact absurd (hneg.mpr h') (h ▸ lt_irrefl _)
      · exact h'
      · exact absurd (hpos.mpr h') (h ▸ lt_irrefl _)
    rw [h, h0]
  · rw [sign_pos h, sign_pos (hpos.mp h)]

variable [Fintype σ] [Fintype ι]

/-- **The number of sign patterns** (H. E. Warren, 1968; R. Pollack and M.-F. Roy, 1993): `n ≥ d`
real polynomials of degree at most `D ≥ 1` in `d` variables have at most `(32 e D n / d) ^ d` sign
patterns in `{-1, 0, 1}^n`. -/
theorem ncard_signPatterns_le {D : ℕ} (hD : 1 ≤ D) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hn : Fintype.card σ ≤ Fintype.card ι) :
    ((signPatterns f).ncard : ℝ) ≤
      (32 * Real.exp 1 * D * Fintype.card ι / Fintype.card σ) ^ Fintype.card σ := by
  classical
  have hfin : (signPatterns f).Finite := Set.toFinite _
  set Q := hfin.toFinset with hQ
  have hQx : ∀ π ∈ Q, ∃ x : σ → ℝ, (fun i => SignType.sign (eval x (f i))) = π := fun π hπ => by
    simpa [Q, signPatterns] using hπ
  choose! x hx using hQx
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with hd | hd
  · -- no variables: there is one point
    have hσ : IsEmpty σ := Fintype.card_eq_zero_iff.mp hd
    have h1 : (signPatterns f).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.2 (by
        rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
        rw [Subsingleton.elim y z])
    rw [hd, pow_zero]
    exact_mod_cast h1
  -- the shift `ε`
  obtain ⟨η, hη, hηQ⟩ := exists_pos_le_of_finset
    (s := ((Q ×ˢ univ).filter fun q : (ι → SignType) × ι => eval (x q.1) (f q.2) ≠ 0).image
      fun q => |eval (x q.1) (f q.2)|) (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp ha
      exact abs_pos.mpr (mem_filter.mp hq).2)
  set ε := η / 2 with hεη
  have hε : 0 < ε := by positivity
  have hval : ∀ π ∈ Q, ∀ i, eval (x π) (f i) = 0 ∨ 2 * ε ≤ |eval (x π) (f i)| := by
    intro π hπ i
    refine or_iff_not_imp_left.2 fun h => ?_
    have := hηQ _ (mem_image.mpr ⟨(π, i), mem_filter.mpr
      ⟨mem_product.mpr ⟨hπ, mem_univ _⟩, h⟩, rfl⟩)
    linarith
  -- the `2 n` shifted polynomials
  let F : ι × Bool → MvPolynomial σ ℝ := fun q => if q.2 then f q.1 - C ε else f q.1 + C ε
  have hFdeg : ∀ q, (F q).totalDegree ≤ D := by
    rintro ⟨i, b⟩
    cases b
    · simp only [F, Bool.false_eq_true, ↓reduceIte]
      exact (totalDegree_add _ _).trans (max_le (hf i) (by simp))
    · simp only [F, ↓reduceIte]
      exact (totalDegree_sub _ _).trans (max_le (hf i) (by simp))
  have hF1 : ∀ y i, eval y (F (i, true)) = eval y (f i) - ε := by simp [F]
  have hF0 : ∀ y i, eval y (F (i, false)) = eval y (f i) + ε := by simp [F]
  have hxinj : Set.InjOn x Q := fun π hπ π' hπ' h => by rw [← hx π hπ, ← hx π' hπ', h]
  have hcard := card_le_of_strictSigns F hD hFdeg (Q.image x) (by
      intro y hy q
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hy
      obtain ⟨i, b⟩ := q
      intro h0
      have h3 : |eval (x π) (f i)| = ε := by
        cases b
        · rw [hF0] at h0
          rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_of_pos hε]
        · rw [hF1] at h0
          rw [sub_eq_zero.1 h0, abs_of_pos hε]
      rcases hval π hπ i with h | h
      · rw [h, abs_zero] at h3
        exact hε.ne h3
      · linarith) (by
      intro y hy y' hy' hsign
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hy
      obtain ⟨π', hπ', rfl⟩ := mem_image.mp hy'
      congr 1
      rw [← hx π hπ, ← hx π' hπ']
      funext i
      have h1 := hsign (i, true)
      have h2 := hsign (i, false)
      rw [hF1, hF1] at h1
      rw [hF0, hF0] at h2
      exact sign_eq_of_shift hε (hval π hπ i) (hval π' hπ' i) h1 h2)
  rw [card_image_of_injOn hxinj, hQ, ← Set.ncard_eq_toFinset_card _ hfin] at hcard
  -- the estimate
  have hκ : Fintype.card ((ι × Bool) ⊕ σ × Bool) = 2 * Fintype.card ι + 2 * Fintype.card σ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  have h1 := sum_four_pow_mul_le ((ι × Bool) ⊕ σ × Bool) hd (by omega) D
  refine ((Nat.cast_le.2 hcard).trans h1).trans ?_
  have hn' : (Fintype.card σ : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hd' : (0 : ℝ) < Fintype.card σ := by exact_mod_cast hd
  refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hd'.le) _
  rw [hκ]
  push_cast
  calc 8 * Real.exp 1 * D * (2 * Fintype.card ι + 2 * Fintype.card σ)
      ≤ 8 * Real.exp 1 * D * (2 * Fintype.card ι + 2 * Fintype.card ι) := by gcongr
    _ = 32 * Real.exp 1 * D * Fintype.card ι := by ring

end TopComb.RealAlg
