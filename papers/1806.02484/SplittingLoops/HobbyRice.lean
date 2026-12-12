module

public import TopComb.Necklace.Alternating
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Hobby–Rice for measures without atoms

Theorem 2.1 of arXiv:1806.02484 for finite signed measures whose total variation has no atoms.
Continuous integral primitives give the nonnegative measure case; the Radon–Nikodym derivative
with respect to total variation gives the signed measure case.

The Hobby–Rice theorem is due to C. R. Hobby and J. R. Rice, *A moment problem in L1
approximation*, Proc. Amer. Math. Soc. 16 (1965), 665–670.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory TopComb.Necklace

namespace SplittingLoops

/--
The nonnegative measure case of Theorem 2.1 of arXiv:1806.02484. Continuous integral primitives
reduce Hobby–Rice to alternating increments. See C. R. Hobby and J. R. Rice, *A moment problem
in L1 approximation*, Proc. Amer. Math. Soc. 16 (1965), 665–670.
-/
theorem theorem_2_1_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (n : ℕ) (f : Fin n → ℝ → ℝ) (hf : ∀ i, IntervalIntegrable (f i) μ 0 1) :
    ∃ t : Fin (n + 2) → ℝ, IsCutSeq t ∧
      ∀ i, ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) *
        ∫ x in t j.castSucc..t j.succ, f i x ∂μ = 0 := by
  have : NullSingletonClass μ := ⟨fun x ↦ by
    by_contra h
    exact NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr h))⟩
  let F : Fin n → ℝ → ℝ := fun i s ↦ ∫ x in (0 : ℝ)..s, f i x ∂μ
  have hF : ∀ i, ContinuousOn (F i) (Icc 0 1) := by
    intro i
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' (hf i) left_mem_uIcc
  have hint (i : Fin n) (x : ℝ) (hx : x ∈ Icc 0 1) :
      IntervalIntegrable (f i) μ 0 x := by
    apply (hf i).mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hx.2
  obtain ⟨t, ht, hzero⟩ := exists_alternating_increment_partition n F hF
  refine ⟨t, ht, fun i ↦ ?_⟩
  have hpiece (j : Fin (n + 1)) : F i (t j.succ) - F i (t j.castSucc) =
      ∫ x in t j.castSucc..t j.succ, f i x ∂μ :=
    intervalIntegral.integral_interval_sub_left
      (hint i _ (ht.mem_Icc j.succ)) (hint i _ (ht.mem_Icc j.castSucc))
  simpa only [hpiece] using hzero i

private theorem integrableOn_rnDeriv_mul_of_le (ν : Measure ℝ) [SigmaFinite ν]
    (μ : Measure ℝ) (hμν : μ ≤ ν) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f s ν) :
    IntegrableOn (fun x ↦ (μ.rnDeriv ν x).toReal * f x) s ν := by
  apply hf.bdd_mul (c := 1)
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le hμν)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hx

private theorem integrableOn_signed_rnDeriv_mul (μ : SignedMeasure ℝ)
    {s : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f s μ.totalVariation) :
    IntegrableOn (fun x ↦ μ.rnDeriv μ.totalVariation x * f x) s μ.totalVariation := by
  have hp : μ.toJordanDecomposition.posPart ≤ μ.totalVariation :=
    Measure.le_add_right le_rfl
  have hn : μ.toJordanDecomposition.negPart ≤ μ.totalVariation :=
    Measure.le_add_left le_rfl
  simp_rw [SignedMeasure.rnDeriv_def, sub_mul]
  exact Integrable.sub' (integrableOn_rnDeriv_mul_of_le _ _ hp hf)
    (integrableOn_rnDeriv_mul_of_le _ _ hn hf)

private theorem signed_setIntegral_eq_rnDeriv_mul (μ : SignedMeasure ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ}
    (hf : IntegrableOn f s μ.totalVariation) :
    (∫ᵛ x in s, f x ∂<•μ) =
      ∫ x in s, μ.rnDeriv μ.totalVariation x * f x ∂μ.totalVariation := by
  have hp : μ.toJordanDecomposition.posPart ≤ μ.totalVariation :=
    Measure.le_add_right le_rfl
  have hn : μ.toJordanDecomposition.negPart ≤ μ.totalVariation :=
    Measure.le_add_left le_rfl
  have hpv : (μ.toJordanDecomposition.posPart.toSignedMeasure.restrict s).Integrable f := by
    simpa only [VectorMeasure.Integrable, IntegrableOn, VectorMeasure.variation_restrict hs,
      Measure.variation_toSignedMeasure] using hf.mono_measure hp
  have hnv : (μ.toJordanDecomposition.negPart.toSignedMeasure.restrict s).Integrable f := by
    simpa only [VectorMeasure.Integrable, IntegrableOn, VectorMeasure.variation_restrict hs,
      Measure.variation_toSignedMeasure] using hf.mono_measure hn
  calc
    (∫ᵛ x in s, f x ∂<•μ) =
        (∫ x in s, f x ∂μ.toJordanDecomposition.posPart) -
          ∫ x in s, f x ∂μ.toJordanDecomposition.negPart := by
      conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
      rw [JordanDecomposition.toSignedMeasure, VectorMeasure.restrict_sub,
        VectorMeasure.integral_sub_vectorMeasure hpv hnv,
        VectorMeasure.setIntegral_toSignedMeasure hs, VectorMeasure.setIntegral_toSignedMeasure hs]
    _ = ∫ x in s, μ.rnDeriv μ.totalVariation x * f x ∂μ.totalVariation := by
      simp_rw [SignedMeasure.rnDeriv_def, sub_mul]
      rw [integral_sub (integrableOn_rnDeriv_mul_of_le _ _ hp hf)
        (integrableOn_rnDeriv_mul_of_le _ _ hn hf),
        setIntegral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hp) hs,
        setIntegral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hn) hs]

/--
Theorem 2.1 of arXiv:1806.02484: Hobby–Rice for a finite signed measure with atomless total
variation. The integrands are integrable against total variation on the unit interval, and the
alternating signed integrals vanish. See C. R. Hobby and J. R. Rice, *A moment problem in L1
approximation*, Proc. Amer. Math. Soc. 16 (1965), 665–670.
-/
theorem theorem_2_1 (μ : SignedMeasure ℝ) [NoAtoms μ.totalVariation]
    (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) μ.totalVariation 0 1) :
    ∃ t : Fin (n + 2) → ℝ, IsCutSeq t ∧
      ∀ i, ∑ j : Fin (n + 1), (-1 : ℝ) ^ (j : ℕ) *
        (∫ᵛ x in Ioc (t j.castSucc) (t j.succ), f i x ∂<•μ) = 0 := by
  have hg (i : Fin n) :
      IntervalIntegrable (fun x ↦ μ.rnDeriv μ.totalVariation x * f i x)
        μ.totalVariation 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integrableOn_signed_rnDeriv_mul μ (hf i).1
  obtain ⟨t, ht, hzero⟩ := theorem_2_1_nonneg μ.totalVariation n
    (fun i x ↦ μ.rnDeriv μ.totalVariation x * f i x) hg
  refine ⟨t, ht, fun i ↦ ?_⟩
  have hpiece (j : Fin (n + 1)) :
      (∫ᵛ x in Ioc (t j.castSucc) (t j.succ), f i x ∂<•μ) =
        ∫ x in t j.castSucc..t j.succ,
          μ.rnDeriv μ.totalVariation x * f i x ∂μ.totalVariation := by
    rw [intervalIntegral.integral_of_le (ht.1 (Fin.castSucc_le_succ j))]
    apply signed_setIntegral_eq_rnDeriv_mul μ measurableSet_Ioc
    exact (hf i).1.mono_set (Ioc_subset_Ioc (ht.mem_Icc j.castSucc).1 (ht.mem_Icc j.succ).2)
  simpa only [hpiece] using hzero i

end SplittingLoops
