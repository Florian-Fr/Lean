module

public import TopComb.MassPartition.FourHyperplanes.Perturbation
public import TopComb.MassPartition.FourHyperplanes.Tensors
public import TopComb.MassPartition.OddEquiparting

/-!
# A mass on `ℝ⁴` without an equipartition by four hyperplanes

There is a smooth, everywhere positive probability density on `ℝ⁴` for which no four affine
hyperplanes divide the space into `16` parts of equal measure
(`exists_smooth_density_not_isEquipartitionK`, Theorem 1 of P. Soberón, *Four hyperplanes do not
always equipartition a mass in ℝ⁴*, arXiv:2608.23312). Together with the bound `Δ(1, 4) ≤ 5` of
`OddEquiparting.lean` this gives `Δ(1, 4) = 5` (`massDelta_one_four`).

The density is a multiple of `(1 + ε exp(-‖x‖²) (A(x, x, x) + B(x, x, x, x))) exp(-‖x‖²/2)` with
small `ε > 0`, where `A` and `B` are a symmetric trilinear and a symmetric four-linear form such
that `A(q₁,q₂,q₃)`, `A(q₀,q₂,q₃)`, `A(q₀,q₁,q₃)`, `A(q₀,q₁,q₂)`, `B(q₀,q₁,q₂,q₃)` are not all zero
for any orthonormal frame `q` (`Tensors.lean`). These five numbers are, up to positive factors, the
integrals of `∏_{i ∈ I} sign ⟪qᵢ, x⟫` against the perturbation for `|I| ≥ 3`, so the perturbation
argument of `Perturbation.lean` applies (`exists_smooth_density_of_forms`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TopComb.MassPartition

variable {d : ℕ}

/-- `A(x, …, x) exp(-‖x‖²)` is bounded. -/
theorem exists_abs_multilinear_diag_mul_exp_le {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) :
    ∃ C : ℝ, ∀ x : E d, |(A fun _ => x) * Real.exp (-‖x‖ ^ 2)| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_pow_le_mul_exp zero_lt_one n
  refine ⟨‖A‖ * C, fun x => ?_⟩
  rw [abs_mul, Real.abs_exp]
  calc |A fun _ => x| * Real.exp (-‖x‖ ^ 2)
      ≤ ‖A‖ * (C * Real.exp (1 * ‖x‖ ^ 2)) * Real.exp (-‖x‖ ^ 2) := by
        gcongr
        exact (abs_multilinear_diag_le A x).trans
          (mul_le_mul_of_nonneg_left (h _ (norm_nonneg x)) (norm_nonneg A))
    _ = ‖A‖ * C := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, one_mul, add_neg_cancel, Real.exp_zero, mul_one]

theorem contDiff_multilinear_diag {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ) :
    ContDiff ℝ ∞ fun x : E d => A fun _ => x :=
  A.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)

/-- For a symmetric form the coefficient of `integral_signProd_mul_multilinear` is `n!` times a
value of the form. -/
theorem sum_perm_eq_of_symmetric {n : ℕ} {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E d) ℝ}
    (hA : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → E d), A (fun i => v (σ i)) = A v)
    (v : Fin n → E d) :
    ∑ σ : Equiv.Perm (Fin n), A (fun i => v (σ i)) = (n.factorial : ℝ) * A v := by
  simp [hA, Fintype.card_perm]

/-- The weight of the perturbation times the Gaussian weight. -/
theorem forms_mul_exp_eq (P Q : ℝ) (r : ℝ) :
    Real.exp (-r ^ 2) * (P + Q) * Real.exp (-(1 / 2) * r ^ 2) =
      P * Real.exp (-(3 / 2) * r ^ 2) + Q * Real.exp (-(3 / 2) * r ^ 2) := by
  have : Real.exp (-(3 / 2) * r ^ 2) = Real.exp (-r ^ 2) * Real.exp (-(1 / 2) * r ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-- The integrals of the sign products against the perturbation given by a symmetric trilinear form
`A` and a symmetric four-linear form `B` are not all zero if the five values of `A` and `B` on the
orthonormal frame are not all zero. -/
theorem exists_integral_signProd_forms_ne_zero
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E 4) ℝ}
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E 4) ℝ}
    (hA : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → E 4), A (fun i => v (σ i)) = A v)
    (hB : ∀ (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E 4), B (fun i => v (σ i)) = B v)
    (q : OrthonormalBasis (Fin 4) ℝ (E 4))
    (h : ¬(A ![q 1, q 2, q 3] = 0 ∧ A ![q 0, q 2, q 3] = 0 ∧ A ![q 0, q 1, q 3] = 0 ∧
      A ![q 0, q 1, q 2] = 0 ∧ B ![q 0, q 1, q 2, q 3] = 0)) :
    ∃ I : Finset (Fin 4), 3 ≤ I.card ∧
      ∫ x, signProd I q 0 x * (Real.exp (-‖x‖ ^ 2) * ((A fun _ => x) + B fun _ => x) *
        Real.exp (-(1 / 2) * ‖x‖ ^ 2)) ≠ 0 := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hsplit : ∀ I : Finset (Fin 4),
      ∫ x, signProd I q 0 x * (Real.exp (-‖x‖ ^ 2) * ((A fun _ => x) + B fun _ => x) *
        Real.exp (-(1 / 2) * ‖x‖ ^ 2)) =
      (∫ x, signProd I q 0 x * ((A fun _ => x) * Real.exp (-(3 / 2) * ‖x‖ ^ 2))) +
        ∫ x, signProd I q 0 x * ((B fun _ => x) * Real.exp (-(3 / 2) * ‖x‖ ^ 2)) := fun I => by
    rw [← integral_add (integrable_signProd_mul_multilinear _ _ _ h32)
      (integrable_signProd_mul_multilinear _ _ _ h32)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      beta_reduce
      rw [forms_mul_exp_eq, mul_add])
  -- triples of hyperplanes
  have htriple : ∀ f : Fin 3 → Fin 4, Function.Injective f → A (fun l => q (f l)) ≠ 0 →
      ∃ I : Finset (Fin 4), 3 ≤ I.card ∧
        ∫ x, signProd I q 0 x * (Real.exp (-‖x‖ ^ 2) * ((A fun _ => x) + B fun _ => x) *
          Real.exp (-(1 / 2) * ‖x‖ ^ 2)) ≠ 0 := by
    intro f hf hne
    have hcard : (Finset.univ.image f).card = 3 := by
      rw [Finset.card_image_of_injective _ hf]; simp
    refine ⟨Finset.univ.image f, hcard.ge, ?_⟩
    rw [hsplit, integral_signProd_mul_multilinear_eq_zero_of_odd _
      (by rw [hcard]; decide) B, add_zero,
      integral_signProd_mul_multilinear q hf A h32, sum_perm_eq_of_symmetric hA fun l => q (f l)]
    exact mul_ne_zero (integral_prod_abs_inner_mul_exp_pos q f h32).ne'
      (mul_ne_zero (by positivity) hne)
  have hvec3 : ∀ i j k : Fin 4, (fun l => q (![i, j, k] l)) = ![q i, q j, q k] := fun i j k => by
    funext l; fin_cases l <;> rfl
  have hvec4 : (fun l => q (id l)) = ![q 0, q 1, q 2, q 3] := by
    funext l; fin_cases l <;> rfl
  by_contra! hcon
  refine h ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    obtain ⟨I, hI, hne⟩ := htriple ![1, 2, 3] (by decide) (by rwa [hvec3])
    exact hne (hcon I hI)
  · by_contra h0
    obtain ⟨I, hI, hne⟩ := htriple ![0, 2, 3] (by decide) (by rwa [hvec3])
    exact hne (hcon I hI)
  · by_contra h0
    obtain ⟨I, hI, hne⟩ := htriple ![0, 1, 3] (by decide) (by rwa [hvec3])
    exact hne (hcon I hI)
  · by_contra h0
    obtain ⟨I, hI, hne⟩ := htriple ![0, 1, 2] (by decide) (by rwa [hvec3])
    exact hne (hcon I hI)
  · -- all four hyperplanes
    by_contra h0
    have hcard : (Finset.univ.image (id : Fin 4 → Fin 4)).card = 4 := by simp
    have h1 := hcon (Finset.univ.image id) (by rw [hcard]; norm_num)
    rw [hsplit, integral_signProd_mul_multilinear_eq_zero_of_lt q (by rw [hcard]; norm_num) A h32,
      zero_add, integral_signProd_mul_multilinear q Function.injective_id B h32,
      sum_perm_eq_of_symmetric hB fun l => q (id l), hvec4] at h1
    exact mul_ne_zero (integral_prod_abs_inner_mul_exp_pos q id h32).ne'
      (mul_ne_zero (by positivity) h0) h1

/-- A positive multiple of a density has the same equipartitions. -/
theorem IsEquipartitionK.of_const_mul_density {k : ℕ} {g : E d → ℝ} {c : ℝ} (hc : 0 < c)
    {u : Fin k → E d} {a : Fin k → ℝ}
    (h : IsEquipartitionK (volume.withDensity fun x => ENNReal.ofReal (c * g x)) u a) :
    IsEquipartitionK (volume.withDensity fun x => ENNReal.ofReal (g x)) u a := by
  have hmul : (volume.withDensity fun x : E d => ENNReal.ofReal (c * g x)) =
      ENNReal.ofReal c • volume.withDensity fun x => ENNReal.ofReal (g x) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc.le]
  refine ⟨h.1, fun β γ => ?_⟩
  have h1 := h.2 β γ
  rw [hmul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h1
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h1

/-- **From forms to densities** (the reduction of Theorem 1 to Theorem 2 in arXiv:2608.23312,
Section 2). Let `A` be a symmetric trilinear form and `B` a symmetric four-linear form on `ℝ⁴` such
that `A(q₁,q₂,q₃)`, `A(q₀,q₂,q₃)`, `A(q₀,q₁,q₃)`, `A(q₀,q₁,q₂)` and `B(q₀,q₁,q₂,q₃)` are not all
zero for any orthonormal frame. Then there is a smooth, everywhere positive probability density on
`ℝ⁴` without an equipartition by four affine hyperplanes. -/
theorem exists_smooth_density_of_forms
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E 4) ℝ}
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E 4) ℝ}
    (hA : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → E 4), A (fun i => v (σ i)) = A v)
    (hB : ∀ (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E 4), B (fun i => v (σ i)) = B v)
    (h : ∀ q : Fin 4 → E 4, Orthonormal ℝ q →
      ¬(A ![q 1, q 2, q 3] = 0 ∧ A ![q 0, q 2, q 3] = 0 ∧ A ![q 0, q 1, q 3] = 0 ∧
        A ![q 0, q 1, q 2] = 0 ∧ B ![q 0, q 1, q 2, q 3] = 0)) :
    ∃ f : E 4 → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧ Integrable f ∧ ∫ x, f x = 1 ∧
      ∀ (u : Fin 4 → E 4) (a : Fin 4 → ℝ),
        ¬ IsEquipartitionK (volume.withDensity fun x => ENNReal.ofReal (f x)) u a := by
  let p : E 4 → ℝ := fun x => Real.exp (-‖x‖ ^ 2) * ((A fun _ => x) + B fun _ => x)
  have hp : ContDiff ℝ ∞ p := (contDiff_norm_sq ℝ).neg.exp.mul
    ((contDiff_multilinear_diag A).add (contDiff_multilinear_diag B))
  obtain ⟨C₁, hC₁⟩ := exists_abs_multilinear_diag_mul_exp_le A
  obtain ⟨C₂, hC₂⟩ := exists_abs_multilinear_diag_mul_exp_le B
  have hbound : ∀ x, |p x| ≤ C₁ + C₂ := fun x => by
    have : p x = (A fun _ => x) * Real.exp (-‖x‖ ^ 2) + (B fun _ => x) * Real.exp (-‖x‖ ^ 2) := by
      simp only [p]; ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))
  have hev := eventually_not_isEquipartitionK_perturbation hp.continuous.measurable hbound
    fun q => exists_integral_signProd_forms_ne_zero hA hB q (h q q.orthonormal)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (C₁ + C₂) < 1 := by
    have h1 : Tendsto (fun ε : ℝ => ε * (C₁ + C₂)) (𝓝 0) (𝓝 (0 * (C₁ + C₂))) :=
      (continuous_mul_const _).tendsto 0
    rw [zero_mul] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const zero_lt_one
  obtain ⟨ε, hε, hε1, hε0⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε0
  let g : E 4 → ℝ := fun x => (1 + ε * p x) * Real.exp (-(1 / 2) * ‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add (contDiff_const.mul hp)).mul
    (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have hg0 : ∀ x, 0 < g x := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hbound x)).1 hε0.le
    exact mul_pos (by linarith) (Real.exp_pos _)
  have hgi : Integrable g := by
    refine integrable_mul_exp_of_abs_le (C := 1 + ε * (C₁ + C₂))
      (measurable_const.add (measurable_const.mul hp.continuous.measurable)) fun x => ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos hε0]
    linarith [mul_le_mul_of_nonneg_left (hbound x) hε0.le]
  have hint : 0 < ∫ x, g x := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hg.continuous hgi
    (fun x => (hg0 x).le) (hg0 0).ne'
  refine ⟨fun x => (∫ y, g y)⁻¹ * g x, contDiff_const.mul hg,
    fun x => mul_pos (inv_pos.mpr hint) (hg0 x), hgi.const_mul _, ?_, fun u a hua => ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hint.ne']
  · exact hε u a (hua.of_const_mul_density (inv_pos.mpr hint))

/-- **Four hyperplanes do not always equipartition a mass in `ℝ⁴`.** There is a smooth, everywhere
positive probability density `f` on `ℝ⁴` such that no four affine hyperplanes divide the measure
with density `f` into `16` parts of equal measure. Theorem 1 of arXiv:2608.23312. -/
theorem exists_smooth_density_not_isEquipartitionK :
    ∃ f : E 4 → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧ Integrable f ∧ ∫ x, f x = 1 ∧
      ∀ (u : Fin 4 → E 4) (a : Fin 4 → ℝ),
        ¬ IsEquipartitionK (volume.withDensity fun x => ENNReal.ofReal (f x)) u a := by
  obtain ⟨A, B, hA, hB, h⟩ := FourHyperplanes.exists_symmetric_tensors_no_common_zero
  exact exists_smooth_density_of_forms hA hB h

/-- Not every mass on `ℝ⁴` has an equipartition by four affine hyperplanes: `Δ(1, 4) > 4`
(Theorem 1 of arXiv:2608.23312). -/
theorem not_massEquipartPropK_one_four_four : ¬ MassEquipartPropK 1 4 4 := by
  obtain ⟨f, -, -, hfi, -, hf⟩ := exists_smooth_density_not_isEquipartitionK
  intro h
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  obtain ⟨u, a, hua⟩ := h (fun _ => volume.withDensity fun x => ENNReal.ofReal (f x)) fun _ =>
    isMass_of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  exact hf u a (hua 0)

/-- `Δ(1, 4) = 5`: every mass on `ℝ⁵` has an equipartition by four affine hyperplanes, and `5` is
the least dimension with this property. The lower bound is Theorem 1 of arXiv:2608.23312, the upper
bound is Corollary 1.7 of arXiv:1509.02959. -/
theorem massDelta_one_four : massDelta 1 4 = 5 := by
  refine le_antisymm massDelta_one_four_le ?_
  by_contra! hlt
  exact not_massEquipartPropK_one_four_four
    ((massEquipartPropK_iff_massDelta_le (by norm_num)).mpr (by omega))

/-- The value `Δ(1, 4) = 5` differs from the lower bound `⌈15/4⌉ = 4` of Avis and Ramos
(arXiv:2608.23312, Section 1). -/
theorem ramosBound_lt_massDelta_one_four : ramosBound 1 4 < massDelta 1 4 := by
  rw [ramosBound_one_four, massDelta_one_four]
  norm_num

end TopComb.MassPartition
