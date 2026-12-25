module

public import TopComb.HobbyRice.Theorem
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Probability.Quantile

@[expose] public section

/-!
# The Hobby–Rice theorem for finite nonatomic measures

Let `μ` be a finite measure on `ℝ` without atoms and `f₁, …, fₙ` functions that are `μ`-integrable
on `[0, 1]`. There are cuts `0 = c₀ ≤ c₁ ≤ ⋯ ≤ cₙ₊₁ = 1` with
`∑ₖ (-1)ᵏ ∫_{cₖ}^{cₖ₊₁} fⱼ dμ = 0` for all `j`.

The proof transports the theorem for Lebesgue measure by the quantile function `Q` of the
normalized measure: it pushes Lebesgue measure on `(0, 1)` forward to that
law, and the distribution function `F` satisfies `F (Q t) = t` since there are no atoms.

Main results: `exists_cuts_of_counter` (from a bounded monotone counter to alternating cuts),
`hobby_rice_measure_line`, `hobby_rice_measure_counter`, `hobby_rice_measure` (Borel measures) and
`hobby_rice_measure_of_borel_le` (measures on a σ-algebra that contains the Borel sets).

Reference: C. R. Hobby and J. R. Rice, *A moment problem in L₁ approximation*, Proc. Amer. Math.
Soc. 16 (1965), 665–670.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TopComb

/-- A monotone counter `g ≤ n` on `[0, 1]` has cuts `0 = c₀ ≤ ⋯ ≤ cₙ₊₁ = 1` such that `g = k` on the
open interval from `cₖ` to `cₖ₊₁`. -/
theorem exists_cuts_of_counter {n : ℕ} {g : ℝ → ℕ} (hg : MonotoneOn g (Icc 0 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ n) :
    ∃ c : ℕ → ℝ, Monotone c ∧ c 0 = 0 ∧ c (n + 1) = 1 ∧ (∀ k, c k ∈ Icc (0 : ℝ) 1) ∧
      ∀ k, ∀ x ∈ Ioo (c k) (c (k + 1)), g x = k := by
  let S : ℕ → Set ℝ := fun k => insert 0 {x | x ∈ Icc (0 : ℝ) 1 ∧ g x < k}
  have hS1 : ∀ k, ∀ x ∈ S k, x ∈ Icc (0 : ℝ) 1 := by
    rintro k x (rfl | hx)
    · simp
    · exact hx.1
  have hbdd : ∀ k, BddAbove (S k) := fun k => ⟨1, fun x hx => (hS1 k x hx).2⟩
  have hne : ∀ k, (S k).Nonempty := fun k => ⟨0, mem_insert _ _⟩
  have hmem : ∀ k, sSup (S k) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_csSup (hbdd k) (mem_insert _ _), csSup_le (hne k) fun x hx => (hS1 k x hx).2⟩
  refine ⟨fun k => sSup (S k), ?_, ?_, ?_, hmem, ?_⟩
  · intro k l hkl
    refine csSup_le_csSup (hbdd l) (hne k) ?_
    rintro x (rfl | hx)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hx.1, hx.2.trans_le (by exact_mod_cast hkl)⟩
  · have : S 0 = {0} := by
      ext x
      simp [S]
    simp [this]
  · refine le_antisymm (hmem _).2 (le_csSup (hbdd _) (mem_insert_of_mem _ ⟨by simp, ?_⟩))
    exact Nat.lt_succ_of_le (hn 1 (by simp))
  · intro k x hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨(hmem k).1.trans hx.1.le, hx.2.le.trans (hmem (k + 1)).2⟩
    apply le_antisymm
    · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (hne _) hx.2
      rcases hy with rfl | hy
      · exact absurd hxy (not_lt.2 hx01.1)
      · exact Nat.le_of_lt_succ ((hg hx01 hy.1 hxy.le).trans_lt hy.2)
    · by_contra h
      exact absurd (le_csSup (hbdd k) (mem_insert_of_mem _ ⟨hx01, not_le.1 h⟩)) (not_le.2 hx.1)

/-- A sign `(-1) ^ g` with a monotone counter `g ≤ n` that annihilates a `μ`-integrable function
gives an alternating sum of integrals over the intervals between the cuts of `g`. -/
theorem sum_neg_one_pow_mul_integral_of_cuts {μ : Measure ℝ} [NullSingletonClass μ] {n : ℕ}
    {g : ℝ → ℕ} {c : ℕ → ℝ} (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (n + 1) = 1)
    (hgc : ∀ k, ∀ x ∈ Ioo (c k) (c (k + 1)), g x = k) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1) μ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ∫ x in Ioc (c k) (c (k + 1)), f x ∂μ =
      ∫ x in Ioc (0 : ℝ) 1, f x * (-1) ^ g x ∂μ := by
  have hcell : ∀ k, ∀ᵐ x ∂μ.restrict (Ioc (c k) (c (k + 1))),
      (-1 : ℝ) ^ k * f x = f x * (-1) ^ g x := by
    intro k
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hgc k x hx, mul_comm]
  have hsub : ∀ k ∈ Finset.range (n + 1), Ioc (c k) (c (k + 1)) ⊆ Ioc 0 1 := by
    intro k hk
    rw [← h0, ← h1]
    exact Ioc_subset_Ioc (hc (Nat.zero_le _)) (hc (Finset.mem_range.1 hk))
  have hint : ∀ k < n + 1, IntervalIntegrable (fun x => f x * (-1) ^ g x) μ (c k) (c (k + 1)) := by
    intro k hk
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hc (Nat.le_succ k))]
    exact ((hf.mono_set (hsub k (Finset.mem_range.2 hk))).const_mul ((-1 : ℝ) ^ k)).congr (hcell k)
  have key := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h0, h1, intervalIntegral.integral_of_le zero_le_one] at key
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_of_le (hc (Nat.le_succ k)), ← integral_const_mul]
  exact integral_congr_ae (hcell k)

/-- The Hobby–Rice theorem for a finite measure `μ` without atoms on the whole real line: for `n`
functions that are `μ`-integrable there is a monotone `g : ℝ → ℕ` with `g ≤ n` such that `(-1) ^ g`
annihilates all of them. -/
theorem hobby_rice_measure_line (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (f : Fin n → ℝ → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∃ g : ℝ → ℕ, Monotone g ∧ (∀ x, g x ≤ n) ∧ ∀ j, ∫ x, f j x * (-1) ^ g x ∂μ = 0 := by
  by_cases h0 : μ univ = 0
  · refine ⟨fun _ => 0, monotone_const, fun _ => Nat.zero_le _, fun j => ?_⟩
    rw [Measure.measure_univ_eq_zero.1 h0, integral_zero_measure]
  let p : Measure ℝ := (μ univ)⁻¹ • μ
  have hp : IsProbabilityMeasure p :=
    ⟨by simp [p, ENNReal.inv_mul_cancel h0 (measure_ne_top μ _)]⟩
  have hinv : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hpa : NullSingletonClass p := by
    refine ⟨fun x => ?_⟩
    simp [p]
  have hfp : ∀ j, Integrable (f j) p := fun j => (hf j).smul_measure hinv
  have hQ : MeasurePreserving p.quantile (volume.restrict (Ioo (0 : ℝ) 1)) p :=
    ⟨p.measurable_quantile, p.map_quantile_volume_Ioo⟩
  have hG : ∀ j, IntervalIntegrable (fun t => f j (p.quantile t)) volume 0 1 := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hQ.integrable_comp_of_integrable (hfp j)
  obtain ⟨g, hg, hgn, hgz⟩ := hobby_rice_counter n _ hG
  refine ⟨fun x => g (cdf p x), hg.comp (monotone_cdf p), fun x => hgn _, fun j => ?_⟩
  have hmeas : Measurable fun x => (-1 : ℝ) ^ g (cdf p x) :=
    (measurable_of_countable (fun k : ℕ => (-1 : ℝ) ^ k)).comp
      (hg.comp (monotone_cdf p)).measurable
  have h1 : ∫ x, f j x * (-1 : ℝ) ^ g (cdf p x) ∂p = 0 := by
    have hsm : AEStronglyMeasurable (fun x => f j x * (-1) ^ g (cdf p x)) p :=
      (hfp j).aestronglyMeasurable.mul hmeas.aestronglyMeasurable
    rw [← p.map_quantile_volume_Ioo,
      integral_map p.measurable_quantile.aemeasurable
        (by rw [p.map_quantile_volume_Ioo]; exact hsm)]
    refine Eq.trans ?_ (hgz j).2
    rw [intervalIntegral.integral_of_le (zero_le_one' ℝ),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [p.map_quantile_volume_Ioo, p.cdf_quantile_of_noAtoms ht.1 ht.2]
  rw [integral_smul_measure, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  exact (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top μ _)) hinv).ne'

/-- **The Hobby–Rice theorem for finite nonatomic measures**, counter form: for a finite measure `μ`
on `ℝ` without atoms and `n` functions that are `μ`-integrable on `(0, 1]` there is a monotone
`g : ℝ → ℕ` with `g ≤ n` such that `(-1) ^ g` annihilates all of them on `(0, 1]`. -/
theorem hobby_rice_measure_counter (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (f : Fin n → ℝ → ℝ) (hf : ∀ j, IntegrableOn (f j) (Ioc 0 1) μ) :
    ∃ g : ℝ → ℕ, Monotone g ∧ (∀ x, g x ≤ n) ∧
      ∀ j, ∫ x in Ioc (0 : ℝ) 1, f j x * (-1) ^ g x ∂μ = 0 :=
  hobby_rice_measure_line (μ.restrict (Ioc 0 1)) n f hf

/-- **The Hobby–Rice theorem for finite nonatomic measures** (Hobby–Rice 1965, Theorem): for a
finite Borel measure `μ` on `ℝ` without atoms and `n` functions that are `μ`-integrable on `(0, 1]`
there are cuts `0 = c₀ ≤ c₁ ≤ ⋯ ≤ cₙ₊₁ = 1` such that the alternating sums of the integrals over
`(cₖ, cₖ₊₁]` vanish. -/
theorem hobby_rice_measure (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (n : ℕ)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, IntegrableOn (f j) (Ioc 0 1) μ) :
    ∃ c : ℕ → ℝ, Monotone c ∧ c 0 = 0 ∧ c (n + 1) = 1 ∧
      ∀ j, ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ∫ x in Ioc (c k) (c (k + 1)), f j x ∂μ = 0 := by
  obtain ⟨g, hg, hgn, hgz⟩ := hobby_rice_measure_counter μ n f hf
  obtain ⟨c, hc, h0, h1, -, hgc⟩ := exists_cuts_of_counter (hg.monotoneOn _) fun x _ => hgn x
  exact ⟨c, hc, h0, h1, fun j =>
    (sum_neg_one_pow_mul_integral_of_cuts hc h0 h1 hgc (hf j)).trans (hgz j)⟩

/-- The Hobby–Rice theorem for a finite measure on any σ-algebra of subsets of `ℝ` that contains
the Borel sets (so that all step functions are measurable) and for which points have measure
zero. -/
theorem hobby_rice_measure_of_borel_le {m : MeasurableSpace ℝ} (hm : borel ℝ ≤ m)
    (μ : @Measure ℝ m) [IsFiniteMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0) (n : ℕ)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, IntegrableOn (f j) (Ioc 0 1) μ) :
    ∃ c : ℕ → ℝ, Monotone c ∧ c 0 = 0 ∧ c (n + 1) = 1 ∧
      ∀ j, ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ∫ x in Ioc (c k) (c (k + 1)), f j x ∂μ = 0 := by
  have hm' : Real.measurableSpace ≤ m := by
    rw [Real.borelSpace.measurable_eq]
    exact hm
  have hIoc : ∀ a b : ℝ, MeasurableSet[Real.measurableSpace] (Ioc a b) := fun a b =>
    @measurableSet_Ioc ℝ _ Real.measurableSpace _ _ a b _
  let ν := μ.restrict (Ioc 0 1)
  let G : Fin n → ℝ → ℝ := fun j => ν[f j|Real.measurableSpace]
  have hfin : @IsFiniteMeasure ℝ Real.measurableSpace (ν.trim hm') := isFiniteMeasure_trim hm'
  have hna : @NullSingletonClass ℝ Real.measurableSpace (ν.trim hm') := by
    refine @NullSingletonClass.mk ℝ Real.measurableSpace _ fun x => ?_
    rw [trim_measurableSet_eq hm' (@measurableSet_singleton ℝ Real.measurableSpace _ x)]
    exact measure_mono_null Set.Subset.rfl (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self (hμ x))
  have hG : ∀ j, @IntegrableOn ℝ ℝ Real.measurableSpace _ _ (G j) (Ioc 0 1) (ν.trim hm') :=
    fun j => (integrable_condExp.trim hm' stronglyMeasurable_condExp).integrableOn
  obtain ⟨c, hc, h0, h1, hz⟩ := hobby_rice_measure (ν.trim hm') n G hG
  refine ⟨c, hc, h0, h1, fun j => ?_⟩
  rw [← hz j]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsub : Ioc (c k) (c (k + 1)) ⊆ Ioc 0 1 := by
    rw [← h0, ← h1]
    exact Ioc_subset_Ioc (hc (Nat.zero_le _)) (hc (Finset.mem_range.1 hk))
  rw [← setIntegral_trim hm' stronglyMeasurable_condExp (hIoc _ _),
    setIntegral_condExp hm' (hf j) (hIoc _ _), Measure.restrict_restrict (hm' _ (hIoc _ _)),
    inter_eq_left.2 hsub]

end TopComb
