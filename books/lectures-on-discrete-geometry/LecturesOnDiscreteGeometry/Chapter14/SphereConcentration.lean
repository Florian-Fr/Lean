module

public import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
public import TopComb.MeasureConcentration.SphericalCaps

/-!
# Chapter 14: Measure concentration on the sphere

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.1, pp. 330–332.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

private theorem coord (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by simp

private theorem finrank_n : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- **The band around the equator** (p. 330). Let `n ≥ 2` and let `x_i` be a coordinate on the
sphere `S^(n-1)`. There is a number `w` such that the band `-w ≤ x_i ≤ w` contains `90` percent of
the sphere, and every such `w ≥ 0` is of the order `n^(-1/2)`: it lies between `7 / (10 √n)` and
`16 / (5 √n)`. -/
theorem page_330_equator (hn : 2 ≤ n) (i : Fin n) :
    (∃ w ∈ Set.Ioo (0 : ℝ) 1, (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | |(x : EuclideanSpace ℝ (Fin n)) i| ≤ w} = 9 / 10) ∧
    ∀ w : ℝ, 0 ≤ w → (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {x | |(x : EuclideanSpace ℝ (Fin n)) i| ≤ w} = 9 / 10 →
        7 / (10 * √n) ≤ w ∧ w ≤ 16 / (5 * √n) := by
  have hn' : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_n]
  have hv : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  constructor
  · obtain ⟨w, hw, h⟩ := exists_band hn' hv (p := 9 / 10) (by norm_num)
    exact ⟨w, hw, by simpa only [coord] using h⟩
  · intro w hw h
    have h1 := band_width hn' hv hw (by simpa only [coord] using h)
    rwa [finrank_n] at h1

/-- **Lemma 14.1.2** (p. 331). Let `x` and `y` be points of the unit sphere at distance at least
`t ≥ 0`, and let `α, β ∈ [0, 1]`. Then the midpoint of `α x` and `β y` has norm at most
`1 - t² / 8`. -/
theorem lemma_14_1_2 {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (hxy : t ≤ ‖x - y‖) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ‖(1 / 2 : ℝ) • (α • x + β • y)‖ ≤ 1 - t ^ 2 / 8 :=
  norm_midpoint_smul_le hx hy ht hxy hα hβ

/-- The points of a set and those outside its neighbourhood have distance at least `t`. -/
private theorem le_dist_compl {X : Type*} [PseudoMetricSpace X] {A : Set X} {t : ℝ} {a b : X}
    (ha : a ∈ A) (hb : b ∈ (cthickening t A)ᶜ) : t ≤ dist a b := by
  by_contra! h
  exact hb (mem_cthickening_of_dist_le b a t A ha (by rw [dist_comm]; exact h.le))

/-- The measure of the points outside a neighbourhood. -/
private theorem one_sub_cthickening {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (A : Set X) (t : ℝ) :
    1 - P.real (cthickening t A) = P.real (cthickening t A)ᶜ := by
  rw [measureReal_compl isClosed_cthickening.measurableSet, probReal_univ]

/-- **Two sets on the sphere** (p. 332). If the measurable sets `A, B ⊆ S^(n-1)` have distance at
least `t ≥ 0`, then `P[A] P[B] ≤ (1 - t² / 8)^(2n)`. In particular, if `P[A] ≥ α > 0`, then
`1 - P[A_t] ≤ e^(-t² n / 4) / α` for the `t`-neighbourhood `A_t` of `A`. -/
theorem page_332_two_sets (hn : 1 ≤ n) {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    ((∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b) →
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A *
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real B ≤ (1 - t ^ 2 / 8) ^ (2 * n)) ∧
    ∀ α : ℝ, 0 < α → α ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A →
      1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ≤
        Real.exp (-t ^ 2 * n / 4) / α := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun h => ?_, fun α hα hA2 => ?_⟩
  · have h1 := uniformSphereMeasure_mul_le hA hB ht h
    rwa [finrank_n] at h1
  · rw [one_sub_cthickening]
    set C := (cthickening t A)ᶜ with hC
    rcases C.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
    · rw [h0, measureReal_empty]
      positivity
    obtain ⟨a, ha⟩ : A.Nonempty := by
      by_contra! h0
      rw [h0, measureReal_empty] at hA2
      linarith
    have ht2 : t ≤ 2 := by
      refine (le_dist_compl ha hb).trans ?_
      rw [Subtype.dist_eq, dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2]
      norm_num
    have h1 := uniformSphereMeasure_mul_le hA
      (isClosed_cthickening (δ := t) (E := A)).measurableSet.compl ht
      fun a ha b hb => le_dist_compl ha hb
    rw [finrank_n] at h1
    rw [le_div_iff₀ hα, mul_comm]
    exact (mul_le_mul_of_nonneg_right hA2 measureReal_nonneg).trans
      (h1.trans (one_sub_sq_div_pow_le (by nlinarith) n))

/-- **Theorem 14.1.1, measure concentration on the sphere** (p. 331), with the exponent of the proof
on pp. 331–332. Let `A ⊆ S^(n-1)` be a measurable set with `P[A] ≥ 1/2`, and let `A_t` be the set of
the points of the sphere at distance at most `t` from `A`. Then `1 - P[A_t] ≤ 2 (1 - t² / 8)^(2n)`
and `1 - P[A_t] ≤ 2 e^(-t² n / 4)`, for all `n` and all `t ≥ 0`. -/
theorem theorem_14_1_1 {A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real A) {t : ℝ} (ht : 0 ≤ t) :
    1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ≤
        2 * (1 - t ^ 2 / 8) ^ (2 * n) ∧
      1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ≤
        2 * Real.exp (-t ^ 2 * n / 4) := by
  obtain ⟨a, -⟩ : A.Nonempty := by
    by_contra! h0
    norm_num [h0] at hA2
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨a, 0, fun h => by simpa [h] using mem_sphere_zero_iff_norm.1 a.2⟩
  rw [one_sub_cthickening]
  constructor
  · have h1 := uniformSphereMeasure_mul_le hA
      (isClosed_cthickening (δ := t) (E := A)).measurableSet.compl ht
      fun a ha b hb => le_dist_compl ha hb
    rw [finrank_n] at h1
    nlinarith [mul_le_mul_of_nonneg_right hA2 (measureReal_nonneg
      (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (s := (cthickening t A)ᶜ))]
  · have h1 := hasConcentration_uniformSphereMeasure.measureReal_compl_cthickening_le hA hA2 ht
    rwa [finrank_n] at h1

/-- **Theorem 14.1.1, the printed exponent in dimension one** (p. 331). For `n = 1` the sphere
consists of two points. The set `A` of one of them has `P[A] = 1/2` and `1 - P[A_t] = 1/2` for all
`t < 2`, and for `t = 19/10` this is larger than `2 e^(-t² n / 2)`. -/
theorem theorem_14_1_1_dimension_one (a : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real {a} = 1 / 2 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 2,
        1 - (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real (cthickening t {a}) = 1 / 2) ∧
      2 * Real.exp (-(19 / 10) ^ 2 * (1 : ℕ) / 2) < 1 / 2 := by
  have h1 : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real {a} = 1 / 2 := by
    rw [measureReal_def, uniformSphereMeasure_singleton_of_finrank_eq_one (by simp) a]
    simp
  refine ⟨h1, fun t ht => ?_, ?_⟩
  · have h2 : cthickening t {a} = {a} := by
      refine Set.Subset.antisymm (fun b hb => ?_) (self_subset_cthickening _)
      rw [cthickening_singleton _ ht.1, mem_closedBall, Subtype.dist_eq, EuclideanSpace.dist_eq,
        Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq] at hb
      have hc : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (x : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (x : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
        intro x
        have h := mem_sphere_zero_iff_norm.1 x.2
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
          Real.norm_eq_abs] at h
        exact eq_or_eq_neg_of_abs_eq h
      refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      have ht2 := ht.2
      rcases hc a with h | h <;> rcases hc b with h' | h' <;> rw [h, h'] <;> rw [h, h'] at hb <;>
      norm_num at hb <;> linarith
    rw [h2, h1]
    norm_num
  · have h2 : (5 : ℝ) < Real.exp (361 / 200) := by
      have h3 := Real.add_one_le_exp (361 / 2000 : ℝ)
      have h4 := pow_le_pow_left₀ (by norm_num) h3 10
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4
      linarith
    have h3 : Real.exp (-(19 / 10) ^ 2 * (1 : ℕ) / 2) = (Real.exp (361 / 200))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [h3]
    have h4 := inv_strictAnti₀ (by norm_num) h2
    norm_num at h4 ⊢
    linarith

end LecturesOnDiscreteGeometry
