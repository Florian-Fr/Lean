module

public import TopComb.MassPartition.HemisphereIntegrals
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Functions concentrated near the vectors of an orthonormal basis

Let `e₀, …, e_m` be an orthonormal basis of a Euclidean vector space `V`, and let `ψ₁, …, ψ_m` be
functions on the unit sphere such that `ψᵢ x = 0` if `⟨x, eᵢ⟩ ≤ √((m - 1) / m)`. These functions
satisfy both conditions of the theorem on differences of integrals over opposite hemispheres
(`HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane`,
`HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors`): condition (a) for the hyperplane
orthogonal to `e₀`, and condition (b) for the vectors
`v_I = (∑_{i ∈ I} eᵢ - ∑_{i ∉ I} eᵢ) / √m`. For unit vectors `x`, `u` and `e` with
`⟨x, e⟩ > √((m - 1) / m)` and `⟨u, e⟩ ≥ 1 / √m` the inequality of Cauchy and Schwarz for the
components orthogonal to `e` gives `⟨x, u⟩ > 0`.

* `HemisphereIntegrals.inner_pos_of_one_lt_sq_add_sq`: the inequality.
* `HemisphereIntegrals.hyperplane_condition_of_concentrated`: condition (a).
* `HemisphereIntegrals.signVectors_condition_of_concentrated`: condition (b).
* `HemisphereIntegrals.exists_concentrated`: continuous functions of this kind with integral `1`
  exist.

This is Example 5 of M. C. Crabb, *A Borsuk–Ulam theorem for well separated maps*,
arXiv:2401.02209.
-/

noncomputable section

open Metric Module Set MeasureTheory
open scoped RealInnerProductSpace

namespace TopComb.HemisphereIntegrals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Unit vectors `x` and `u` with positive components `a` and `b` in the direction of a unit
vector `e` have a positive inner product if `a² + b² > 1`. -/
theorem inner_pos_of_one_lt_sq_add_sq {x u e : V} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (ha : 0 < ⟪x, e⟫) (hb : 0 < ⟪u, e⟫) (hab : 1 < ⟪x, e⟫ ^ 2 + ⟪u, e⟫ ^ 2) : 0 < ⟪x, u⟫ := by
  have hsub {y z : V} : ⟪y - ⟪y, e⟫ • e, z - ⟪z, e⟫ • e⟫ = ⟪y, z⟫ - ⟪y, e⟫ * ⟪z, e⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, real_inner_comm e z]
    ring
  have hcs := real_inner_mul_inner_self_le (x - ⟪x, e⟫ • e) (u - ⟪u, e⟫ • e)
  rw [hsub, hsub, hsub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hu] at hcs
  have h : (⟪x, u⟫ - ⟪x, e⟫ * ⟪u, e⟫) ^ 2 < (⟪x, e⟫ * ⟪u, e⟫) ^ 2 := by nlinarith
  linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq h (mul_pos ha hb).le)).1]

/-- The inequality with the constants `√((m - 1) / m)` and `1 / √m`. -/
theorem inner_pos_of_sqrt_lt {m : ℕ} (hm : 0 < m) {x u e : V} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (he : ‖e‖ = 1) (ha : √((m - 1) / m) < ⟪x, e⟫) (hb : 1 / √m ≤ ⟪u, e⟫) : 0 < ⟪x, u⟫ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) ≤ (m - 1) / m := div_nonneg (sub_nonneg.2 (by exact_mod_cast hm)) hm'.le
  have hb0 : 0 < 1 / √(m : ℝ) := by positivity
  refine inner_pos_of_one_lt_sq_add_sq hx hu he ((Real.sqrt_nonneg _).trans_lt ha)
    (hb0.trans_le hb) ?_
  have h1 : (m - 1) / m < ⟪x, e⟫ ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt ha)).1 ha
  have h2 : (1 / √(m : ℝ)) ^ 2 ≤ ⟪u, e⟫ ^ 2 := pow_le_pow_left₀ hb0.le hb 2
  rw [div_pow, Real.sq_sqrt hm'.le, one_pow] at h2
  have h3 : ((m : ℝ) - 1) / m + 1 / m = 1 := by field_simp; ring
  linarith

variable {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) ℝ V) {ψ : Fin m → sphere (0 : V) 1 → ℝ}

/-- **Condition (a)** for functions concentrated near `e₁, …, e_m`, with the hyperplane orthogonal
to `e₀` (Example 5(a) of arXiv:2401.02209). -/
theorem hyperplane_condition_of_concentrated
    (hψ : ∀ i, ∀ x : sphere (0 : V) 1, ⟪(x : V), e i.succ⟫ ≤ √((m - 1) / m) → ψ i x = 0)
    (L : Submodule ℝ V) (hL : L ≤ (ℝ ∙ e 0)ᗮ) (hL1 : finrank ℝ L = 1) :
    ∃ i, ∃ u ∈ L, ‖u‖ = 1 ∧ ∀ x, ψ i x ≠ 0 → 0 < ⟪(x : V), u⟫ := by
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ L, u ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hL1
    exact zero_ne_one hL1
  wlog hu1 : ‖u‖ = 1 generalizing u
  · exact this (‖u‖⁻¹ • u) (L.smul_mem _ hu) (by simpa using hu0)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)])
  have h0 : ⟪u, e 0⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hL hu)
  have hsum : ∑ i : Fin m, ⟪u, e i.succ⟫ ^ 2 = 1 := by
    have h := e.sum_sq_norm_inner_left u
    simpa [Fin.sum_univ_succ, h0, hu1] using h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hsum
    · exact hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨i, hi⟩ : ∃ i : Fin m, 1 / (m : ℝ) ≤ ⟪u, e i.succ⟫ ^ 2 := by
    by_contra! hcon
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun i _ => hcon i
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hm'.ne'] at this
    exact lt_irrefl _ this
  have hi' : 1 / √(m : ℝ) ≤ |⟪u, e i.succ⟫| := by
    rw [one_div, ← Real.sqrt_inv, ← one_div, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  have key {w : V} (hw1 : ‖w‖ = 1) (hw : 1 / √(m : ℝ) ≤ ⟪w, e i.succ⟫) (x : sphere (0 : V) 1)
      (hx : ψ i x ≠ 0) : 0 < ⟪(x : V), w⟫ :=
    inner_pos_of_sqrt_lt hm (by simp) hw1 (e.norm_eq_one _)
      (not_le.1 fun hle => hx (hψ i x hle)) hw
  rcases le_total 0 ⟪u, e i.succ⟫ with h | h
  · rw [abs_of_nonneg h] at hi'
    exact ⟨i, u, hu, hu1, key hu1 hi'⟩
  · rw [abs_of_nonpos h] at hi'
    exact ⟨i, -u, L.neg_mem hu, by rwa [norm_neg], key (by rwa [norm_neg]) (by simpa using hi')⟩

/-- **Condition (b)** for functions concentrated near `e₁, …, e_m`, with the unit vectors
`v_I = (∑_{i ∈ I} eᵢ - ∑_{i ∉ I} eᵢ) / √m` (Example 5(b) of arXiv:2401.02209). -/
theorem signVectors_condition_of_concentrated (hm : 0 < m)
    (hψ : ∀ i, ∀ x : sphere (0 : V) 1, ⟪(x : V), e i.succ⟫ ≤ √((m - 1) / m) → ψ i x = 0) :
    ∃ w : Finset (Fin m) → sphere (0 : V) 1,
      (∀ I, (w I : V) = (1 / √m : ℝ) • (∑ i ∈ I, e i.succ - ∑ i ∈ Iᶜ, e i.succ)) ∧
      (∀ I, w Iᶜ = -w I) ∧ ∀ I, ∀ i ∈ I, ∀ x, ψ i x ≠ 0 → 0 < ⟪(x : V), w I⟫ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let y : Finset (Fin m) → V := fun I =>
    (1 / √m : ℝ) • (∑ i ∈ I, e i.succ - ∑ i ∈ Iᶜ, e i.succ)
  have hy (I : Finset (Fin m)) :
      y I = (1 / √m : ℝ) • ∑ i, (if i ∈ I then (1 : ℝ) else -1) • e i.succ := by
    have h1 : ∑ i ∈ I, (if i ∈ I then (1 : ℝ) else -1) • e i.succ = ∑ i ∈ I, e i.succ :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 : ∑ i ∈ Iᶜ, (if i ∈ I then (1 : ℝ) else -1) • e i.succ = -∑ i ∈ Iᶜ, e i.succ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
    rw [← Finset.sum_add_sum_compl I, h1, h2, ← sub_eq_add_neg]
  have hon : Orthonormal ℝ fun i : Fin m => e i.succ :=
    e.orthonormal.comp _ (Fin.succ_injective m)
  have hinner (I : Finset (Fin m)) (i : Fin m) :
      ⟪y I, e i.succ⟫ = (1 / √m : ℝ) * if i ∈ I then (1 : ℝ) else -1 := by
    rw [hy, real_inner_smul_left, hon.inner_left_fintype]
    simp
  have hnorm (I : Finset (Fin m)) : ‖y I‖ = 1 := by
    have h1 : ‖∑ i, (if i ∈ I then (1 : ℝ) else -1) • e i.succ‖ ^ 2 = m := by
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum]
      have h2 (i : Fin m) : (if i ∈ I then (1 : ℝ) else -1) * (if i ∈ I then 1 else -1) = 1 := by
        split_ifs <;> norm_num
      simp only [conj_trivial, h2]
      simp
    have h2 : ‖y I‖ ^ 2 = 1 := by
      rw [hy, norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hm'.le]
      field_simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  refine ⟨fun I => ⟨y I, by simpa using hnorm I⟩, fun I => rfl, fun I => Subtype.ext ?_,
    fun I i hi x hx => ?_⟩
  · change y Iᶜ = -y I
    simp only [y, compl_compl]
    rw [← smul_neg, neg_sub]
  · refine inner_pos_of_sqrt_lt hm (by simp) (hnorm I) (e.norm_eq_one i.succ)
      (not_le.1 fun hle => hx (hψ i x hle)) ?_
    rw [hinner, ite_eq_left hi, mul_one]

/-- Continuous functions with integral `1` that are concentrated near `e₁, …, e_m` exist. -/
theorem exists_concentrated [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] :
    ∃ ψ : Fin m → sphere (0 : V) 1 → ℝ, (∀ i, Continuous (ψ i)) ∧
      (∀ i, ∫ x, ψ i x ∂(volume : Measure V).toSphere = 1) ∧
      ∀ i, ∀ x : sphere (0 : V) 1, ⟪(x : V), e i.succ⟫ ≤ √((m - 1) / m) → ψ i x = 0 := by
  let g : Fin m → sphere (0 : V) 1 → ℝ := fun i x => max (⟪(x : V), e i.succ⟫ - √((m - 1) / m)) 0
  have hg (i) : Continuous (g i) := by fun_prop
  have hpos (i) : 0 < ∫ x, g i x ∂(volume : Measure V).toSphere := by
    refine (hg i).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun x => le_max_right _ _)
      (x := ⟨e i.succ, by simp⟩) ?_
    have hm' : (0 : ℝ) < m := by exact_mod_cast i.pos
    have h1 : √(((m : ℝ) - 1) / m) < 1 := by
      rw [Real.sqrt_lt' one_pos, div_lt_iff₀ hm']
      linarith
    have h2 : g i ⟨e i.succ, by simp⟩ = max (1 - √((m - 1) / m)) 0 := by
      simp [g]
    rw [h2]
    exact (lt_max_of_lt_left (sub_pos.2 h1)).ne'
  refine ⟨fun i x => (∫ x, g i x ∂(volume : Measure V).toSphere)⁻¹ * g i x,
    fun i => continuous_const.mul (hg i), fun i => ?_, fun i x hx => ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ (hpos i).ne']
  · simp only [g, max_eq_right (sub_nonpos.2 hx), mul_zero]

end TopComb.HemisphereIntegrals
