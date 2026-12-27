module

public import TopComb.MassPartition.Reductions
public import Mathlib.Basic.Real.Sign

/-!
# Walsh coefficients of a measure with respect to affine hyperplanes

For affine hyperplanes `⟪uᵢ, y⟫ = aᵢ`, `i < k`, and `I ⊆ {0, …, k-1}` let `signProd I u a` be the
product of the signs of `⟪uᵢ, y⟫ − aᵢ` over `i ∈ I`. Its integral with respect to a finite measure
`μ` is the Walsh coefficient of `μ` at `I`.

* `integral_signProd_eq_walsh`: the Walsh coefficient of `μ` is the Walsh transform of the masses of
  the `2^k` orthants.
* `isEquipartitionK_iff_integral_signProd`: hyperplanes that are null for a finite measure are an
  equipartition exactly when all Walsh coefficients at nonempty sets vanish (arXiv:2608.23312,
  Section 2).
* `tendsto_integral_signProd_mul`: integrals of `signProd` against dominated integrands depend
  continuously on the hyperplanes, also when hyperplanes tend to infinity.

From the formalization of arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace TopComb.MassPartition

open TopComb.Products

variable {d k : ℕ}

/-- The product over `i ∈ I` of the signs of `⟪uᵢ, y⟫ − aᵢ`. -/
def signProd (I : Finset (Fin k)) (u : Fin k → E d) (a : Fin k → ℝ) (y : E d) : ℝ :=
  ∏ i ∈ I, Real.sign (inner ℝ (u i) y - a i)

theorem abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

theorem measurable_realSign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem measurable_signProd (I : Finset (Fin k)) (u : Fin k → E d) (a : Fin k → ℝ) :
    Measurable (signProd I u a) :=
  Finset.measurable_fun_prod _ fun i _ =>
    measurable_realSign.comp (by fun_prop : Measurable fun y : E d => inner ℝ (u i) y - a i)

theorem abs_signProd_le_one (I : Finset (Fin k)) (u : Fin k → E d) (a : Fin k → ℝ) (y : E d) :
    |signProd I u a y| ≤ 1 := by
  rw [signProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_sign_le_one _

theorem norm_signProd_le_one (I : Finset (Fin k)) (u : Fin k → E d) (a : Fin k → ℝ) (y : E d) :
    ‖signProd I u a y‖ ≤ 1 := abs_signProd_le_one I u a y

@[simp] theorem signProd_empty (u : Fin k → E d) (a : Fin k → ℝ) (y : E d) :
    signProd ∅ u a y = 1 := by simp [signProd]

theorem sign_mul_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) : Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hc h)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hc h)]

/-- Positive scaling of the hyperplanes does not change the sign products. -/
theorem signProd_smul (I : Finset (Fin k)) (u : Fin k → E d) (a : Fin k → ℝ) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    signProd I (fun i => c i • u i) (fun i => c i * a i) = signProd I u a := by
  funext y
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, ← mul_sub, sign_mul_of_pos (hc i)]

theorem sign_eq_walshSign {b : ZMod 2} {r : ℝ} (h : 0 < walshSign b * r) :
    Real.sign r = walshSign b := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 b with rfl | rfl
  · rw [walshSign_zero, one_mul] at h
    rw [walshSign_zero, Real.sign_of_pos h]
  · rw [walshSign_one, neg_one_mul, neg_pos] at h
    rw [walshSign_one, Real.sign_of_neg h]

/-- On the orthant with label `β` the sign product is the character `I` at `β`. -/
theorem signProd_eq_of_mem {I : Finset (Fin k)} {u : Fin k → E d} {a : Fin k → ℝ}
    {β : Fin k → ZMod 2} {y : E d} (hy : y ∈ affineOrthant u a β) :
    signProd I u a y = walshSign (∑ i ∈ I, β i) := by
  rw [walshSign_sum]
  exact Finset.prod_congr rfl fun i _ => sign_eq_walshSign (hy i)

/-- Off the hyperplanes the sign product is a combination of the indicators of the orthants. -/
theorem signProd_eq_sum_indicator (I : Finset (Fin k)) {u : Fin k → E d} {a : Fin k → ℝ} {y : E d}
    (hy : ∀ i, inner ℝ (u i) y ≠ a i) :
    signProd I u a y =
      ∑ β, (affineOrthant u a β).indicator (fun _ => walshSign (∑ i ∈ I, β i)) y := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_mem_orthant (fun i => hypPoint (u i) (a i)) (y := y)
    fun i => by rw [hypValue_hypPoint]; exact sub_ne_zero.mpr (hy i)
  simp only [← affineOrthant_eq_orthant] at hβ huniq
  rw [Finset.sum_eq_single β, indicator_of_mem hβ, signProd_eq_of_mem hβ]
  · intro γ _ hγ
    exact indicator_of_notMem (fun h => hγ (huniq γ h)) _
  · simp

/-- **Walsh coefficients of a measure.** For a finite measure for which the hyperplanes are null,
the integral of the sign product over `I` is the Walsh transform at `I` of the masses of the
orthants. -/
theorem integral_signProd_eq_walsh {μ : Measure (E d)} [IsFiniteMeasure μ] {u : Fin k → E d}
    {a : Fin k → ℝ} (hμ : ∀ i, μ {y | inner ℝ (u i) y = a i} = 0) (I : Finset (Fin k)) :
    ∫ y, signProd I u a y ∂μ = walsh (fun β => μ.real (affineOrthant u a β)) I := by
  have hae : ∀ᵐ y ∂μ, ∀ i, inner ℝ (u i) y ≠ a i :=
    ae_all_iff.mpr fun i => measure_mono_null (fun y hy => by simpa using hy) (hμ i)
  rw [integral_congr_ae (hae.mono fun y hy => signProd_eq_sum_indicator I hy),
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_indicator_const _ (measurableSet_affineOrthant u a β), smul_eq_mul, mul_comm]
  · exact fun β _ => (integrable_const _).indicator (measurableSet_affineOrthant u a β)

/-- **Equipartitions and Walsh coefficients** (arXiv:2608.23312, Section 2). Affine hyperplanes with
nonzero normals that are null for a finite measure `μ` are an equipartition of `μ` if and only if
the integral of the sign product vanishes for every nonempty set of hyperplanes. -/
theorem isEquipartitionK_iff_integral_signProd {μ : Measure (E d)} [IsFiniteMeasure μ]
    {u : Fin k → E d} {a : Fin k → ℝ} (hu : ∀ i, u i ≠ 0)
    (hμ : ∀ i, μ {y | inner ℝ (u i) y = a i} = 0) :
    IsEquipartitionK μ u a ↔
      ∀ I : Finset (Fin k), I.Nonempty → ∫ y, signProd I u a y ∂μ = 0 := by
  simp_rw [integral_signProd_eq_walsh hμ]
  set y : (Fin k → ZMod 2) → ℝ := fun β => μ.real (affineOrthant u a β) with hy
  have hconst : ∀ (c : ℝ) (I : Finset (Fin k)), I.Nonempty → walsh (fun _ => c) I = 0 := by
    rintro c I ⟨i, hi⟩
    have := walsh_translate (fun _ : Fin k → ZMod 2 => c) i I
    rw [ite_eq_left hi] at this
    linarith
  constructor
  · rintro ⟨-, h⟩ I hI
    rw [← hconst (y 0) I hI]
    congr 1
    funext β
    simp only [hy, measureReal_def, h β 0]
  · intro h
    refine ⟨hu, ?_⟩
    set m : ℝ := (∑ β, y β) / 2 ^ k with hm
    have hz : (fun β => y β - m) = 0 := by
      refine eq_zero_of_walsh ?_ fun I hI => ?_
      · simp [Finset.sum_sub_distrib, hm, mul_div_cancel₀]
      · have hsub : walsh (fun β => y β - m) I = walsh y I - walsh (fun _ => m) I := by
          simp [walsh, mul_sub, Finset.sum_sub_distrib]
        rw [hsub, h I hI, hconst m I hI, sub_zero]
    have hy' : ∀ β, y β = m := fun β => sub_eq_zero.mp (congrFun hz β)
    intro β γ
    exact (measureReal_eq_measureReal_iff).mp ((hy' β).trans (hy' γ).symm)

/-- Lebesgue measure does not charge a hyperplane `⟪u, y⟫ = a`, also when `u = 0` and `a ≠ 0`. -/
theorem ae_inner_ne {u : E d} {a : ℝ} (h : u ≠ 0 ∨ a ≠ 0) :
    ∀ᵐ y ∂(volume : Measure (E d)), inner ℝ u y ≠ a := by
  by_cases hu : u = 0
  · subst hu
    exact ae_of_all _ fun y => by simpa using (h.resolve_left (by simp)).symm
  · exact measure_mono_null (fun y hy => by simpa using hy) (volume_setOf_inner_eq hu a)

theorem tendsto_sign {ι : Type*} {l : Filter ι} {f : ι → ℝ} {r : ℝ} (hf : Tendsto f l (𝓝 r))
    (hr : r ≠ 0) : Tendsto (fun n => Real.sign (f n)) l (𝓝 (Real.sign r)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hr with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with n hn
    rw [Real.sign_of_neg h, Real.sign_of_neg hn]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with n hn
    rw [Real.sign_of_pos h, Real.sign_of_pos hn]

/-- Continuity of Walsh coefficients in the hyperplanes and in the density: if `uₙ → u`, `aₙ → a`,
no hyperplane of the limit is degenerate, and the densities `gₙ → g` have a common integrable
bound, then the integrals of `signProd I uₙ aₙ * gₙ` converge. -/
theorem tendsto_integral_signProd_mul (I : Finset (Fin k)) {un : ℕ → Fin k → E d}
    {an : ℕ → Fin k → ℝ} {u : Fin k → E d} {a : Fin k → ℝ} (hu : Tendsto un atTop (𝓝 u))
    (ha : Tendsto an atTop (𝓝 a)) (hne : ∀ i, u i ≠ 0 ∨ a i ≠ 0) {gn : ℕ → E d → ℝ} {g : E d → ℝ}
    {bound : E d → ℝ} (hgn : ∀ n, AEStronglyMeasurable (gn n) volume)
    (hb : Integrable bound) (hgb : ∀ n y, |gn n y| ≤ bound y)
    (hg : ∀ y, Tendsto (fun n => gn n y) atTop (𝓝 (g y))) :
    Tendsto (fun n => ∫ y, signProd I (un n) (an n) y * gn n y) atTop
      (𝓝 (∫ y, signProd I u a y * g y)) := by
  refine tendsto_integral_of_dominated_convergence bound
    (fun n => (measurable_signProd I _ _).aestronglyMeasurable.mul (hgn n)) hb
    (fun n => ae_of_all _ fun y => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_signProd_le_one _ _ _ _)).trans (hgb n y)
  · filter_upwards [ae_all_iff.mpr fun i => ae_inner_ne (hne i)] with y hy
    refine Tendsto.mul (tendsto_finsetProd _ fun i _ => ?_) (hg y)
    refine tendsto_sign ?_ (sub_ne_zero.mpr (hy i))
    exact (((tendsto_pi_nhds.mp hu i).inner tendsto_const_nhds)).sub (tendsto_pi_nhds.mp ha i)

end TopComb.MassPartition
