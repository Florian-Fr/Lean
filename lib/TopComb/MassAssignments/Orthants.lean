module

public import TopComb.MassAssignments.IntegralContinuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Basic.Real.Sign

/-!
# Integrals over orthants and their sign components

Let `h r`, `r ∈ κ`, be finitely many measurable functions on a measure space `Ω` whose zero sets are
null sets, and let `Φ` be an integrable function. The functions `h r` divide `Ω`, up to a null
set, into the `2 ^ |κ|` sets `{x | ∀ r, 0 < ε r * h r x}` for the signs `ε : κ → ℤˣ`.

* `TopComb.MassAssignments.signIntegral μ h Φ S`: the integral of `∏_{r ∈ S} sign (h r x) * Φ x`;
  this is the component of the family of the `2 ^ |κ|` integrals of `Φ` for the character `S`;
* `TopComb.MassAssignments.two_pow_mul_setIntegral_orthant`: the integral over the set for `ε`,
  times `2 ^ |κ|`, is the sum over `S` of `∏_{r ∈ S} ε r` times these components;
* `TopComb.MassAssignments.setIntegral_orthant_eq`: if the components for `S ≠ ∅` are zero, then
  every one of the `2 ^ |κ|` integrals is equal to `2 ^ (-|κ|)` times the integral of `Φ`;
* `TopComb.MassAssignments.signIntegral_sign_mul`: the behaviour under changes of sign of the `h r`;
* `TopComb.MassAssignments.continuousAt_signIntegral`: continuity in a parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace TopComb.MassAssignments

variable {κ Ω : Type*}

/-- The product of the signs `γ r`, `r ∈ S`, as a real number. -/
def charSign (S : Finset κ) (γ : κ → ℤˣ) : ℝ := ∏ r ∈ S, ((γ r : ℤ) : ℝ)

theorem charSign_eq (S : Finset κ) (γ : κ → ℤˣ) :
    charSign S γ = (((∏ r ∈ S, γ r : ℤˣ) : ℤ) : ℝ) := by
  rw [charSign, Units.coe_prod, Int.cast_prod]

theorem charSign_ne_zero (S : Finset κ) (γ : κ → ℤˣ) : charSign S γ ≠ 0 := by
  rw [charSign_eq]
  exact Int.cast_ne_zero.2 (Units.ne_zero _)

theorem prod_sign_unit_mul (S : Finset κ) (γ : κ → ℤˣ) (t : κ → ℝ) :
    ∏ r ∈ S, Real.sign ((γ r : ℤ) * t r) = charSign S γ * ∏ r ∈ S, Real.sign (t r) := by
  rw [charSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rcases Int.units_eq_one_or (γ r) with h | h <;> simp [h, Real.sign_neg]

/-- The sign function is continuous away from zero. -/
theorem continuousAt_sign {t : ℝ} (ht : t ≠ 0) : ContinuousAt Real.sign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs using (Real.sign_of_neg hs).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs using (Real.sign_of_pos hs).symm

theorem measurable_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem abs_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

theorem abs_prod_sign_le (S : Finset κ) (t : κ → ℝ) : |∏ r ∈ S, Real.sign (t r)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_sign_le _

/-- The indicator function of an orthant as a combination of products of signs. -/
theorem sum_charSign_mul_prod_sign [Fintype κ] {t : κ → ℝ} (ht : ∀ r, t r ≠ 0) (ε : κ → ℤˣ)
    [Decidable (∀ r, 0 < ((ε r : ℤ) : ℝ) * t r)] :
    ∑ S : Finset κ, charSign S ε * ∏ r ∈ S, Real.sign (t r) =
      if ∀ r, 0 < ((ε r : ℤ) : ℝ) * t r then 2 ^ Fintype.card κ else 0 := by
  simp_rw [← prod_sign_unit_mul]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun r _ => by rw [Real.sign_of_pos (h r)], Finset.prod_const,
      Finset.card_univ]
    norm_num
  · push Not at h
    obtain ⟨r, hr⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    have h1 : ((ε r : ℤ) : ℝ) * t r ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (ht r)
    rw [Real.sign_of_neg (lt_of_le_of_ne hr h1), add_neg_cancel]

variable [MeasurableSpace Ω] (μ : Measure Ω)

/-- The component for the character `S` of the integrals of `Φ` over the orthants defined by the
functions `h r`: the integral of `∏_{r ∈ S} sign (h r x) * Φ x`. -/
def signIntegral (h : κ → Ω → ℝ) (Φ : Ω → ℝ) (S : Finset κ) : ℝ :=
  ∫ x, (∏ r ∈ S, Real.sign (h r x)) * Φ x ∂μ

variable {μ}

theorem signIntegral_empty (h : κ → Ω → ℝ) (Φ : Ω → ℝ) :
    signIntegral μ h Φ ∅ = ∫ x, Φ x ∂μ := by
  simp [signIntegral]

/-- **Changes of sign.** The component for `S` changes by the sign `∏_{r ∈ S} γ r` if the functions
`h r` are multiplied by the signs `γ r`. -/
theorem signIntegral_sign_mul (h : κ → Ω → ℝ) (Φ : Ω → ℝ) (S : Finset κ) (γ : κ → ℤˣ) :
    signIntegral μ (fun r x => (γ r : ℤ) * h r x) Φ S = charSign S γ * signIntegral μ h Φ S := by
  simp_rw [signIntegral, prod_sign_unit_mul, mul_assoc]
  exact integral_const_mul _ _

theorem aestronglyMeasurable_prod_sign {h : κ → Ω → ℝ} (hh : ∀ r, AEStronglyMeasurable (h r) μ)
    (S : Finset κ) : AEStronglyMeasurable (fun x => ∏ r ∈ S, Real.sign (h r x)) μ :=
  Finset.aestronglyMeasurable_fun_prod S fun r _ =>
    (measurable_sign.comp_aemeasurable (hh r).aemeasurable).aestronglyMeasurable

/-- **The integrals over the orthants from their components.** -/
theorem two_pow_mul_setIntegral_orthant [Fintype κ] {h : κ → Ω → ℝ}
    (hh : ∀ r, AEStronglyMeasurable (h r) μ) (h0 : ∀ r, ∀ᵐ x ∂μ, h r x ≠ 0) {Φ : Ω → ℝ}
    (hΦ : Integrable Φ μ) (ε : κ → ℤˣ) :
    2 ^ Fintype.card κ * ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x}, Φ x ∂μ =
      ∑ S : Finset κ, charSign S ε * signIntegral μ h Φ S := by
  classical
  have hm : NullMeasurableSet {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x} μ := by
    rw [ofPred_forall]
    exact NullMeasurableSet.iInter fun r => nullMeasurableSet_lt aemeasurable_const
      ((hh r).aemeasurable.const_mul _)
  simp_rw [signIntegral, ← integral_const_mul]
  rw [← integral_finsetSum _ fun S _ => (hΦ.bdd_mul (c := 1)
    (aestronglyMeasurable_prod_sign hh S) (.of_forall fun x => abs_prod_sign_le S _)).const_mul _,
    ← integral_indicator₀ hm]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h0] with x hx
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_charSign_mul_prod_sign hx ε]
  by_cases h1 : ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x
  · rw [indicator_of_mem h1, ite_eq_left h1]
  · rw [indicator_of_notMem h1, ite_eq_right h1, zero_mul]

/-- **Equal integrals.** If the components for the nonempty sets `S` are zero, then every one of the
`2 ^ |κ|` integrals over the orthants is `2 ^ (-|κ|)` times the integral of `Φ`. -/
theorem setIntegral_orthant_eq [Fintype κ] {h : κ → Ω → ℝ}
    (hh : ∀ r, AEStronglyMeasurable (h r) μ) (h0 : ∀ r, ∀ᵐ x ∂μ, h r x ≠ 0) {Φ : Ω → ℝ}
    (hΦ : Integrable Φ μ) (hS : ∀ S : Finset κ, S.Nonempty → signIntegral μ h Φ S = 0)
    (ε : κ → ℤˣ) : ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x}, Φ x ∂μ =
      1 / 2 ^ Fintype.card κ * ∫ x, Φ x ∂μ := by
  have h1 := two_pow_mul_setIntegral_orthant hh h0 hΦ ε
  rw [Finset.sum_eq_single ∅
    (fun S _ h => by rw [hS S (Finset.nonempty_iff_ne_empty.2 h), mul_zero])
    fun h => (h (Finset.mem_univ _)).elim, signIntegral_empty, charSign, Finset.prod_empty,
    one_mul] at h1
  rw [← h1]
  field_simp

/-- **Continuity of the components.** Let `h r t` and `Φ t` depend on a parameter `t` in an
arbitrary topological space. If, for almost every `x`, these functions are continuous at `(t₀, x)`
in both variables, and if the `Φ t` are dominated by an integrable function for `t` near `t₀`, then
the component for `S` is continuous at `t₀`. -/
theorem continuousAt_signIntegral {T : Type*} [TopologicalSpace T] [TopologicalSpace Ω] [T2Space Ω]
    [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {h : κ → T → Ω → ℝ} {Φ : T → Ω → ℝ} {t₀ : T} {bound : Ω → ℝ} (S : Finset κ)
    (hh : ∀ r t, AEStronglyMeasurable (h r t) μ) (h0 : ∀ r, ∀ᵐ x ∂μ, h r t₀ x ≠ 0)
    (hc : ∀ r, ∀ᵐ x ∂μ, ContinuousAt (uncurry (h r)) (t₀, x))
    (hΦ : ∀ t, AEStronglyMeasurable (Φ t) μ) (hΦc : ∀ᵐ x ∂μ, ContinuousAt (uncurry Φ) (t₀, x))
    (hle : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x ∂μ, ‖Φ t x‖ ≤ bound x) (hbound : Integrable bound μ) :
    ContinuousAt (fun t => signIntegral μ (fun r => h r t) (Φ t) S) t₀ := by
  refine continuousAt_integral_of_ae_continuousAt (bound := bound)
    (.of_forall fun t => (aestronglyMeasurable_prod_sign (fun r => hh r t) S).mul (hΦ t))
    (hle.mono fun t ht => ht.mono fun x hx => ?_) hbound ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_prod_sign_le S _)).trans hx
  · have h1 : ∀ᵐ x ∂μ, ∀ r ∈ S, h r t₀ x ≠ 0 ∧ ContinuousAt (uncurry (h r)) (t₀, x) :=
      (ae_ball_iff S.countable_toSet).2 fun r _ => (h0 r).and (hc r)
    filter_upwards [h1, hΦc] with x hx hx'
    refine ContinuousAt.mul (f := fun z : T × Ω => ∏ r ∈ S, Real.sign (h r z.1 z.2)) ?_ hx'
    exact tendsto_finsetProd S fun r hr =>
      (continuousAt_sign (hx r hr).1).tendsto.comp (hx r hr).2

end TopComb.MassAssignments
