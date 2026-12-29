module

public import TopComb.HobbyRice.Measure
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The Hobby–Rice theorem for signed measures

A. Pinkus, *A simple proof of the Hobby–Rice theorem*, Proc. Amer. Math. Soc. 60 (1976), 82–84,
Theorem A: let `μ` be a finite nonatomic real measure on `[0, 1]` and let `f₁, …, fₙ` be integrable
with respect to `μ`. There are `r ≤ n` and points `0 = ξ₀ < ξ₁ < ⋯ < ξᵣ₊₁ = 1` with
`∑ₖ (-1)ᵏ ∫_{ξₖ}^{ξₖ₊₁} fᵢ dμ = 0` for all `i`.

* `TopComb.hobby_rice_signedMeasure`: this theorem, for a signed measure on the Borel sets of `ℝ`.
* `TopComb.HobbyRice.setIntegral_signedMeasure_eq`: the integral with respect to a signed measure is
  the integral of a function with a factor `1` or `-1` with respect to the total variation.
* `TopComb.HobbyRice.exists_strict_cuts`: cuts that may coincide are replaced by different ones.

The factor is `1` on a set in which the measure is nonnegative and `-1` on its complement. The
theorem for the total variation is `TopComb.hobby_rice_measure`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace TopComb

namespace HobbyRice

/-- Cuts `c 0 ≤ c 1 ≤ ⋯ ≤ c (n + 1)` that may coincide can be replaced by at most as many different
cuts, if alternating sums of functions `I i a b` of the intervals are considered that are additive
for adjacent intervals: an empty interval and one of the two equal cuts are left out, and its two
neighbors, which have the same sign, are joined. -/
theorem exists_strict_cuts {ι : Type*} {a b : ℝ} (hab : a < b) (I : ι → ℝ → ℝ → ℝ)
    (hadd : ∀ i x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → I i x z = I i x y + I i y z) (n : ℕ)
    (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = a) (h1 : c (n + 1) = b)
    (hz : ∀ i, ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * I i (c k) (c (k + 1)) = 0) :
    ∃ r ≤ n, ∃ ξ : ℕ → ℝ, ξ 0 = a ∧ ξ (r + 1) = b ∧ (∀ k ≤ r, ξ k < ξ (k + 1)) ∧
      ∀ i, ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * I i (ξ k) (ξ (k + 1)) = 0 := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hstrict : ∀ k ≤ n, c k < c (k + 1)
    · exact ⟨n, le_rfl, c, h0, h1, hstrict, hz⟩
    push Not at hstrict
    obtain ⟨k, hkn, hk⟩ := hstrict
    have hk : c (k + 1) = c k := le_antisymm hk (hc (Nat.le_succ k))
    have hmem (l) (hl : l ≤ n + 1) : a ≤ c l ∧ c l ≤ b := ⟨h0 ▸ hc (Nat.zero_le l), h1 ▸ hc hl⟩
    have hI (i) (x) (hx : a ≤ x ∧ x ≤ b) : I i x x = 0 := by
      have := hadd i x x x hx.1 le_rfl le_rfl hx.2
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- the first interval is empty
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl
        rw [h1, h0] at hk
        exact hab.ne' hk)
      obtain ⟨r, hr, ξ, h⟩ := ih m (Nat.lt_succ_self m) (fun l => c (l + 1))
        (fun x y hxy => hc (Nat.succ_le_succ hxy)) (hk.trans h0) h1 fun i => by
          have := hz i
          rw [Finset.sum_range_succ', hk, hI i _ (hmem 0 (by omega)), mul_zero, add_zero] at this
          rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
      exact ⟨r, by omega, ξ, h⟩
    rcases hkn.eq_or_lt with rfl | hkn
    · -- the last interval is empty
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      obtain ⟨r, hr, ξ, h⟩ := ih m (Nat.lt_succ_self m) c hc h0 (hk.symm.trans h1) fun i => by
        have := hz i
        rwa [Finset.sum_range_succ, hk, hI i _ (hmem _ (by omega)), mul_zero, add_zero] at this
      exact ⟨r, by omega, ξ, h⟩
    · -- an empty interval between two others
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      obtain ⟨m, rfl⟩ : ∃ m, n = l + 2 + m := Nat.exists_eq_add_of_le hkn
      let c' : ℕ → ℝ := fun x => if x ≤ l then c x else c (x + 2)
      have hc' : Monotone c' := by
        intro x y hxy
        simp only [c']
        split_ifs <;> exact hc (by omega)
      have h2 (x) (hx : l < x) : c' x = c (x + 2) := by simp [c', not_le.2 hx]
      have h3 (x) (hx : x ≤ l) : c' x = c x := by simp [c', hx]
      obtain ⟨r, hr, ξ, h⟩ := ih (l + m) (by omega) c' hc' ((h3 0 (by omega)).trans h0)
        (by rw [h2 _ (by omega), ← h1]; congr 1; omega) fun i => by
          have := hz i
          rw [show l + 2 + m + 1 = l + 3 + m by omega, Finset.sum_range_add,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at this
          rw [show l + m + 1 = l + 1 + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
          rw [← this]
          have e1 : ∑ x ∈ Finset.range l, (-1 : ℝ) ^ x * I i (c' x) (c' (x + 1)) =
              ∑ x ∈ Finset.range l, (-1 : ℝ) ^ x * I i (c x) (c (x + 1)) :=
            Finset.sum_congr rfl fun x hx => by
              have := Finset.mem_range.1 hx
              rw [h3 x (by omega), h3 (x + 1) (by omega)]
          have e2 : ∑ x ∈ Finset.range m, (-1 : ℝ) ^ (l + 1 + x) *
                I i (c' (l + 1 + x)) (c' (l + 1 + x + 1)) =
              ∑ x ∈ Finset.range m, (-1 : ℝ) ^ (l + 3 + x) *
                I i (c (l + 3 + x)) (c (l + 3 + x + 1)) :=
            Finset.sum_congr rfl fun x hx => by
              rw [h2 _ (by omega), h2 _ (by omega), show l + 1 + x + 2 = l + 3 + x by omega,
                show l + 1 + x + 1 + 2 = l + 3 + x + 1 by omega,
                show l + 3 + x = l + 1 + x + 2 by omega, pow_add _ (l + 1 + x) 2]
              norm_num
          have e3 : I i (c' l) (c' (l + 1)) =
              I i (c l) (c (l + 1)) + I i (c (l + 2)) (c (l + 3)) := by
            rw [h3 l le_rfl, h2 _ (by omega), show l + 1 + 2 = l + 3 by omega, hk]
            exact hadd i _ _ _ (hmem l (by omega)).1 (hc (by omega))
              (hk ▸ hc (by omega : l + 1 + 1 ≤ l + 3)) (hmem _ (by omega)).2
          have e5 : I i (c (l + 1)) (c (l + 1)) = 0 := hI i _ (hmem (l + 1) (by omega))
          simp only [e1, e2, e3, hk, e5]
          ring
      exact ⟨r, by omega, ξ, h⟩

variable {X : Type*} [MeasurableSpace X]

/-- **Integrals with respect to a signed measure.** There is a measurable function `h` with values
`1` and `-1` such that the integral of `f` with respect to `μ` on a measurable set is the integral
of `h f` with respect to the total variation of `μ`. -/
theorem setIntegral_signedMeasure_eq (μ : SignedMeasure X) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, h x = 1 ∨ h x = -1) ∧
      ∀ (f : X → ℝ) (s : Set X), MeasurableSet s → IntegrableOn f s μ.totalVariation →
        ∫ᵛ x in s, f x ∂<•μ = ∫ x in s, h x * f x ∂μ.totalVariation := by
  classical
  set j := μ.toJordanDecomposition
  obtain ⟨S, hS, -, -, hpos, hneg⟩ := j.exists_compl_positive_negative
  refine ⟨S.piecewise (fun _ => -1) fun _ => 1, measurable_const.piecewise hS measurable_const,
    fun x => ?_, fun f s hs hf => ?_⟩
  · by_cases hx : x ∈ S <;> simp [hx]
  have hf1 : IntegrableOn f s j.posPart := hf.mono_measure (Measure.le_add_right le_rfl)
  have hf2 : IntegrableOn f s j.negPart := hf.mono_measure (Measure.le_add_left le_rfl)
  have hμ : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  have h1 : ∫ᵛ x in s, f x ∂<•μ = ∫ x in s, f x ∂j.posPart - ∫ x in s, f x ∂j.negPart := by
    have hr : μ.restrict s =
        j.posPart.toSignedMeasure.restrict s - j.negPart.toSignedMeasure.restrict s := by
      nth_rw 1 [hμ]
      ext t ht
      simp [VectorMeasure.restrict_apply, hs, ht]
    rw [hr, VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.setIntegral_toSignedMeasure hs,
      VectorMeasure.setIntegral_toSignedMeasure hs]
    · simpa [VectorMeasure.Integrable, VectorMeasure.variation_restrict hs, IntegrableOn] using hf1
    · simpa [VectorMeasure.Integrable, VectorMeasure.variation_restrict hs, IntegrableOn] using hf2
  have hp : ∀ᵐ x ∂j.posPart.restrict s, S.piecewise (fun _ => (-1 : ℝ)) (fun _ => 1) x * f x =
      f x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpos] with x hx
    simp [hx]
  have hn : ∀ᵐ x ∂j.negPart.restrict s, S.piecewise (fun _ => (-1 : ℝ)) (fun _ => 1) x * f x =
      -f x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hneg] with x hx
    simp [not_not.1 hx]
  rw [h1, SignedMeasure.totalVariation, Measure.restrict_add, integral_add_measure
    ((integrable_congr hp).2 hf1) ((integrable_congr hn).2 hf2.neg), integral_congr_ae hp,
    integral_congr_ae hn, integral_neg, sub_eq_add_neg]

end HobbyRice

open HobbyRice

/-- **The Hobby–Rice theorem for signed measures** (A. Pinkus, *A simple proof of the Hobby–Rice
theorem*, 1976, Theorem A; C. R. Hobby and J. R. Rice, *A moment problem in L₁ approximation*,
1965). Let `μ` be a finite real measure on the Borel sets of `ℝ`, possibly with negative values, for
which points have measure zero, and let `f 0, …, f (n - 1)` be integrable on `[0, 1]` with respect
to the total variation of `μ`. Then there are `r ≤ n` and `0 = ξ 0 < ξ 1 < ⋯ < ξ (r + 1) = 1` such
that the alternating sums of the integrals of the `f i` over the intervals from `ξ k` to
`ξ (k + 1)` vanish. -/
theorem hobby_rice_signedMeasure (μ : SignedMeasure ℝ) (hμ : ∀ x, μ {x} = 0) (n : ℕ)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) (Icc 0 1) μ.totalVariation) :
    ∃ r ≤ n, ∃ ξ : ℕ → ℝ, ξ 0 = 0 ∧ ξ (r + 1) = 1 ∧ (∀ k ≤ r, ξ k < ξ (k + 1)) ∧
      ∀ i, ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ k * ∫ᵛ x in Ioc (ξ k) (ξ (k + 1)), f i x ∂<•μ = 0 := by
  have hnull : NullSingletonClass μ.totalVariation := by
    refine ⟨fun x => ?_⟩
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton, hμ x,
      eNorm_zero]
  obtain ⟨h, hm, hval, hint⟩ := setIntegral_signedMeasure_eq μ
  have hf' (i) : IntegrableOn (f i) (Ioc 0 1) μ.totalVariation :=
    (hf i).mono_set Ioc_subset_Icc_self
  have hhf (i) : IntegrableOn (fun x => h x * f i x) (Ioc 0 1) μ.totalVariation := by
    refine (hf' i).bdd_mul (c := 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rcases hval x with hx | hx <;> simp [hx]
  obtain ⟨c, hc, h0, h1, hz⟩ := hobby_rice_measure μ.totalVariation n (fun i x => h x * f i x) hhf
  obtain ⟨r, hr, ξ, hξ0, hξ1, hξ, hsum⟩ := exists_strict_cuts zero_lt_one
    (fun i a b => ∫ x in Ioc a b, h x * f i x ∂μ.totalVariation) (fun i x y z hx hxy hyz hz => by
      rw [← Ioc_union_Ioc_eq_Ioc hxy hyz, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc ((hhf i).mono_set (Ioc_subset_Ioc hx (hyz.trans hz)))
        ((hhf i).mono_set (Ioc_subset_Ioc (hx.trans hxy) hz))]) n c hc h0 h1 hz
  have hmono (k l) (hkl : k ≤ l) (hl : l ≤ r + 1) : ξ k ≤ ξ l := by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (ih (by omega)).trans (hξ l (by omega)).le
  have hmem (k) (hk : k ≤ r + 1) : 0 ≤ ξ k ∧ ξ k ≤ 1 :=
    ⟨hξ0 ▸ hmono 0 k (Nat.zero_le k) hk, hξ1 ▸ hmono k (r + 1) hk le_rfl⟩
  refine ⟨r, hr, ξ, hξ0, hξ1, hξ, fun i => ?_⟩
  rw [← hsum i]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [hint (f i) _ measurableSet_Ioc ((hf' i).mono_set
    (Ioc_subset_Ioc (hmem k (by omega)).1 (hmem (k + 1) (by omega)).2))]

end TopComb
