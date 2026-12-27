module

public import TauCeti.Probability.McDiarmid.Independent
public import TauCeti.Probability.Moments.Azuma

/-!
# Chapter 14: The Laplace functional and product spaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3, bibliography, pp. 340–341.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace LecturesOnDiscreteGeometry

variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]

/-- The Laplace functional `E(l)` (p. 340) of a space with a metric and a probability measure `P`:
the supremum of the expectations of `e^(l f)` over the functions `f` with Lipschitz constant `1` and
expectation `0`. The value may be infinite. -/
noncomputable def laplaceFunctional (P : Measure Ω) (l : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Ω → ℝ) (_ : LipschitzWith 1 f ∧ Integrable f P ∧ ∫ x, f x ∂P = 0),
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * f x)) ∂P

variable [OpensMeasurableSpace Ω]

/-- **A bound on the Laplace functional implies concentration** (p. 340). Suppose that
`E(l) ≤ e^(a l² / 2)` for all `l > 0`, where `a > 0`. Then `P[f ≥ E f + t] ≤ e^(-t² / (2 a))` for
every integrable function `f` with Lipschitz constant `1` and every `t ≥ 0`. -/
theorem page_340_laplace (P : Measure Ω) [IsProbabilityMeasure P] {a : ℝ} (ha : 0 < a)
    (h : ∀ l > 0, laplaceFunctional P l ≤ ENNReal.ofReal (Real.exp (a * l ^ 2 / 2)))
    {f : Ω → ℝ} (hf : LipschitzWith 1 f) (hint : Integrable f P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | ∫ y, f y ∂P + t ≤ f x} ≤ Real.exp (-t ^ 2 / (2 * a)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  set g : Ω → ℝ := fun x => f x - ∫ y, f y ∂P with hg
  have hgL : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [hg] using hf.dist_le_mul x y
  have hgi : Integrable g P := hint.sub (integrable_const _)
  have hg0 : ∫ x, g x ∂P = 0 := by
    rw [hg, integral_sub hint (integrable_const _)]
    simp
  have hl : 0 < t / a := by positivity
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (t / a * g x)) ∂P ≤
      ENNReal.ofReal (Real.exp (a * (t / a) ^ 2 / 2)) :=
    (le_iSup₂ (f := fun (g : Ω → ℝ) (_ : LipschitzWith 1 g ∧ Integrable g P ∧ ∫ x, g x ∂P = 0) =>
      ∫⁻ x, ENNReal.ofReal (Real.exp (t / a * g x)) ∂P) g ⟨hgL, hgi, hg0⟩).trans (h _ hl)
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (t / a * g x))) P :=
    (hgL.continuous.measurable.const_mul _).exp.ennreal_ofReal.aemeasurable
  have h2 := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp (t / a * t)))
  have h3 : {x | ∫ y, f y ∂P + t ≤ f x} ⊆ {x | ENNReal.ofReal (Real.exp (t / a * t)) ≤
      ENNReal.ofReal (Real.exp (t / a * g x))} := fun x hx => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl.le))
    have : ∫ y, f y ∂P + t ≤ f x := hx
    simp only [hg]
    linarith
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h2.trans h1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm, ← le_div_iff₀ (Real.exp_pos _),
    ← Real.exp_sub] at h4
  refine (measureReal_mono h3).trans (h4.trans (le_of_eq (congrArg Real.exp ?_)))
  field_simp
  ring

/-- **Spaces of diameter at most `1`** (p. 341): the Laplace functional satisfies
`E(l) ≤ e^(l² / 8) ≤ e^(l² / 2)`. -/
theorem page_341_diameter (P : Measure Ω) [IsProbabilityMeasure P] (hd : ∀ x y : Ω, dist x y ≤ 1)
    (l : ℝ) :
    laplaceFunctional P l ≤ ENNReal.ofReal (Real.exp (l ^ 2 / 8)) ∧
      ENNReal.ofReal (Real.exp (l ^ 2 / 8)) ≤ ENNReal.ofReal (Real.exp (l ^ 2 / 2)) := by
  refine ⟨iSup₂_le fun f hf => ?_, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))⟩
  have hosc : ∀ x y, |f x - f y| ≤ 1 := fun x y => by
    have := hf.1.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
    exact this.trans (hd x y)
  have hm : AEMeasurable f P := hf.1.continuous.measurable.aemeasurable
  have h := P.integral_exp_mul_sub_integral_le_of_abs_sub_le hm hosc l
  simp only [hf.2.2, sub_zero] at h
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have hint : Integrable (fun x => Real.exp (l * f x)) P := by
    refine Integrable.of_bound (hm.const_mul l).exp.aestronglyMeasurable
      (Real.exp (|l| * (|f x₀| + 1))) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
    have := abs_sub_abs_le_abs_sub (f x) (f x₀)
    linarith [hosc x x₀]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x => Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq (congrArg Real.exp ?_)))
  ring

/-- **Products of `n` spaces** (p. 341). Let `P` be the product of the probability measures `P_i` on
`n` spaces of diameter at most `1`, and let `f` be a measurable function on the product that has the
Lipschitz constant `1` for the sum of the metrics. Then `P[f ≥ E f + t] ≤ e^(-2 t² / n) ≤ e^(-t² /
(2 n))` for all `t ≥ 0`. -/
theorem page_341_product {n : ℕ} {Ω : Fin n → Type*} [∀ i, PseudoMetricSpace (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (hd : ∀ i, ∀ x y : Ω i, dist x y ≤ 1) {f : (∀ i, Ω i) → ℝ} (hf : Measurable f)
    (hL : ∀ x y, |f x - f y| ≤ ∑ i, dist (x i) (y i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤ Real.exp (-2 * t ^ 2 / n) ∧
      Real.exp (-2 * t ^ 2 / n) ≤ Real.exp (-t ^ 2 / (2 * n)) := by
  constructor
  · have h := (ProbabilityTheory.iIndepFun_pi (μ := P) (X := fun _ x => x)
      fun i => aemeasurable_id).measureReal_sub_integral_ge_le_of_bounded_differences
        (fun i => (measurable_pi_apply i).aemeasurable) f hf (fun _ => 1) (fun i x y hxy => ?_) ht
    · simp only [NNReal.coe_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      refine le_trans (le_of_eq (congrArg _ (Set.ext fun x => ?_))) h
      exact le_sub_iff_add_le'.symm
    · refine (hL x y).trans ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hxy j hj, dist_self]) (by simp)]
      exact hd i _ _
  · refine Real.exp_le_exp.2 ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_div_iff₀ this (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg t) this.le]

end LecturesOnDiscreteGeometry
