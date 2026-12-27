module

public import TopComb.MeasureConcentration.EuclideanNeighbourhoods
public import TopComb.MeasureConcentration.Gaussian
public import TopComb.MeasureConcentration.SphericalCaps
public import TopComb.MeasureConcentration.HammingDistance
public import TopComb.MeasureConcentration.Permutations

/-!
# Chapter 14: Isoperimetric inequalities and more on concentration

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2, pp. 333–336.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb

open scoped Nat RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **Proposition 14.2.1** (p. 333). Let `A ⊆ ℝ^d` be a nonempty compact set and let `B` be a ball
of the same volume. Then `vol(A_t) ≥ vol(B_t)` for the closed `t`-neighbourhoods, `t ≥ 0`. -/
theorem proposition_14_2_1 {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    (hne : A.Nonempty) {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r)
    (h : volume.real (closedBall c r) = volume.real A) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (cthickening t (closedBall c r)) ≤ volume.real (cthickening t A) := by
  rw [cthickening_closedBall ht hr, add_comm]
  refine ENNReal.toReal_mono hA.cthickening.measure_lt_top.ne
    (volume_closedBall_add_le_volume_cthickening hne hr ht (c := c) (le_of_eq ?_) c)
  exact (measureReal_eq_measureReal_iff measure_closedBall_lt_top.ne hA.measure_lt_top.ne).1 h

private theorem coord (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by simp

private theorem finrank_n : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- **The measure of a cap** (p. 334). For `0 ≤ θ ≤ π / 2` the cap of the points `x ∈ S^(n-1)` with
`x_i ≥ sin θ` has measure at most `(cos θ)^(n-1) / 2`. -/
theorem page_334_cap (i : Fin n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | Real.sin θ ≤ (x : EuclideanSpace ℝ (Fin n)) i} ≤ Real.cos θ ^ (n - 1) / 2 := by
  have h := uniformSphereMeasure_le_inner (v := EuclideanSpace.single i (1 : ℝ)) (by simp)
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])) (Real.sin_le_one θ)
  rw [finrank_n, ← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)] at h
  simpa only [coord] using h

/-- **Concentration for a hemisphere** (p. 334). For the hemisphere `C = {x ∈ S^(n-1) : x_i ≤ 0}`,
`n ≥ 2`, and all `t ≥ 0` the bound of Theorem 14.1.1 holds with the printed exponent:
`1 - P[C_t] ≤ 2 e^(-t² n / 2)`. -/
theorem page_334_hemisphere (hn : 2 ≤ n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        (cthickening t {x | (x : EuclideanSpace ℝ (Fin n)) i ≤ 0}) ≤
      2 * Real.exp (-t ^ 2 * n / 2) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have h := uniformSphereMeasure_compl_cthickening_hemisphere_le
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_n]) (v := EuclideanSpace.single i (1 : ℝ))
    (by simp) ht
  have h1 := h.1.trans h.2
  rw [measureReal_compl isClosed_cthickening.measurableSet, probReal_univ, finrank_n] at h1
  simpa only [coord] using h1

/-- **Theorem 14.2.2, concentration of the Gaussian measure** (p. 334), with the exponent that
the inequality of Prékopa and Leindler gives. If `A ⊆ ℝ^n` is measurable and `γ(A) ≥ 1/2`, then
`γ(A_t) ≥ 1 - 2 e^(-t² / 4)` for all `t ≥ 0`. More generally
`γ(A_t) ≥ 1 - 2^(θ / (1 - θ)) e^(-θ t² / 2)` for `0 < θ < 1`. -/
theorem theorem_14_2_2 {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 4) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 1 - 2 ^ (θ / (1 - θ)) * Real.exp (-θ * t ^ 2 / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t A) := by
  have h1 := measureReal_compl (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (isClosed_cthickening (δ := t) (E := A)).measurableSet
  rw [probReal_univ] at h1
  refine ⟨?_, fun θ hθ => ?_⟩
  · linarith [hasConcentration_stdGaussian.measureReal_compl_cthickening_le hA hA2 ht]
  · linarith [stdGaussian_compl_cthickening_le hA hA2 ht hθ.1 hθ.2]

/-- **Lipschitz functions for the Gaussian measure** (p. 335). If `f : ℝ^n → ℝ` has the Lipschitz
constant `1`, then `γ[|f - E[f]| ≥ t] ≤ 2 e^(-t² / 2)` for all `t ≥ 0`. The dimension does not
appear in the bound. -/
theorem page_335_gaussian_lipschitz {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith 1 f)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x | t ≤ |f x - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin n))|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  simpa using stdGaussian_le_abs_sub_integral hf ht

/-- **The inequality of Prékopa and Leindler and the Gaussian measure** (p. 336). For every
measurable set `A ⊆ ℝ^n` the product of `γ(A)` and the integral of `e^(d(x, A)² / 4)` with respect
to `γ` is at most `1`. -/
theorem page_336_gaussian_integral {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) A *
      ∫⁻ x, ENNReal.ofReal (Real.exp (infDist x A ^ 2 / 4))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 1 :=
  stdGaussian_mul_lintegral_exp_infDist_le hA

/-- **Theorem 14.2.3, measure concentration for the cube** (p. 335). Let `A` contain at least half
of the `2^n` words of length `n` with two letters, and let `A_t` be the set of the words that differ
from some word of `A` in at most `t` places. Then `1 - P[A_t] ≤ e^(-t² / (2n))` for all real
`t ≥ 0`, where `P[A_t] = |A_t| / 2^n`. -/
theorem theorem_14_2_3 {A : Finset (Fin n → Bool)} (hA : 1 / 2 ≤ (A.card : ℝ) / 2 ^ n) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - (({x | ∃ a ∈ A, (hammingDist x a : ℝ) ≤ t} : Finset (Fin n → Bool)).card : ℝ) / 2 ^ n ≤
      Real.exp (-t ^ 2 / (2 * n)) := by
  have hN : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := card_hammingDist_le (A := A) (by
    rw [hN]
    rw [div_le_div_iff₀ two_pos h2, one_mul, mul_comm] at hA
    exact_mod_cast hA) ht
  rw [hN, Fintype.card_fin] at h1
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
    fun x => ∃ a ∈ A, (hammingDist x a : ℝ) ≤ t
  rw [Finset.card_univ, hN] at h3
  simp only [not_exists, not_and, not_le] at h3
  have h4 : (({x | ∃ a ∈ A, (hammingDist x a : ℝ) ≤ t} : Finset (Fin n → Bool)).card : ℝ) +
      ({x | ∀ a ∈ A, t < (hammingDist x a : ℝ)} : Finset (Fin n → Bool)).card = 2 ^ n := by
    exact_mod_cast h3
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2, sub_mul, one_mul]
  push_cast at h1
  linarith

/-- **Concentration for permutations** (p. 335). Let `A` contain at least half of the permutations
of `n` elements, and let `A_t` be the set of the permutations that differ from some member of `A` in
at most `t` places. Then `1 - P[A_t] ≤ e^(-t² / (8n))` for all real `t ≥ 0`. If `t ≥ 3 √n / 2`, then
this bound is at most the printed bound `e^(-(t - 3 √n)² / (8n))`. -/
theorem page_335_permutations {A : Finset (Equiv.Perm (Fin n))}
    (hA : 1 / 2 ≤ (A.card : ℝ) / n !) {t : ℝ} (ht : 0 ≤ t) :
    1 - (({σ | ∃ a ∈ A, (hammingDist σ a : ℝ) ≤ t} : Finset (Equiv.Perm (Fin n))).card : ℝ) / n ! ≤
        Real.exp (-t ^ 2 / (8 * n)) ∧
      (3 * √n / 2 ≤ t →
        Real.exp (-t ^ 2 / (8 * n)) ≤ Real.exp (-(t - 3 * √n) ^ 2 / (8 * n))) := by
  have hN : Fintype.card (Equiv.Perm (Fin n)) = n ! := by simp [Fintype.card_perm]
  have h2 : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  constructor
  · have h1 := card_perm_hammingDist_le (A := A) (by
      rw [div_le_div_iff₀ two_pos h2, one_mul, mul_comm] at hA
      exact_mod_cast hA) ht
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun σ => ∃ a ∈ A, (hammingDist σ a : ℝ) ≤ t
    rw [Finset.card_univ, hN] at h3
    simp only [not_exists, not_and, not_le] at h3
    have h4 : (({σ | ∃ a ∈ A, (hammingDist σ a : ℝ) ≤ t} :
          Finset (Equiv.Perm (Fin n))).card : ℝ) +
        ({σ | ∀ a ∈ A, t < (hammingDist σ a : ℝ)} : Finset (Equiv.Perm (Fin n))).card = n ! := by
      exact_mod_cast h3
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2, sub_mul, one_mul]
    linarith
  · intro h
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

end LecturesOnDiscreteGeometry
