module

public import LecturesOnDiscreteGeometry.Chapter15.ProjectionLengths
public import TopComb.MetricEmbeddings.ProjectionLengthTails

/-!
# Chapter 15: Projections of random unit vectors, the exponent of the text

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, p. 359.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

variable {n k : ℕ}

/-- The length of the projection in terms of orthonormal vectors. -/
private theorem exists_orthonormal (hkn : k ≤ n) :
    ∃ b : Fin k → EuclideanSpace ℝ (Fin n), Orthonormal ℝ b ∧
      projLength hkn = fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ‖rowMap b (x : EuclideanSpace ℝ (Fin n))‖ := by
  refine ⟨fun i => EuclideanSpace.single (Fin.castLE hkn i) 1,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).comp _ (Fin.castLE_injective hkn),
    ?_⟩
  funext x
  rw [projLength, ← Real.sqrt_sq (norm_nonneg (rowMap _ _)), norm_sq_rowMap]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [EuclideanSpace.inner_single_left]
  simp

/-- For `n = 1` the length of the projection is constant. -/
private theorem projLength_one (hk1 : k ≤ 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    projLength hk1 x = √(k / (1 : ℕ)) := by
  have h1 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
  rw [projLength]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun i _ => by rw [Subsingleton.elim (Fin.castLE hk1 i) 0, ← h1]]
  simp

/-- **Lemma 15.2.2** (p. 359), with the constants of the text. Let `f(x)` be the length of the
projection of a random point `x` of `S^(n-1)`, `n ≥ 1`, on the first `k` coordinates, and let `m` be
the median of `f`. Then `P[f ≥ m + t] ≤ 2 e^(-t² n / 2)` and `P[f ≤ m - t] ≤ 2 e^(-t² n / 2)` for
all `t ≥ 0`. If `k ≥ 10 ln n`, then `m ≥ √(k / n) / 2`; this holds for all `n ≥ 1` and not only for
sufficiently large `n`. -/
theorem lemma_15_2_2_printed (hn : 1 ≤ n) (hkn : k ≤ n) {m : ℝ}
    (hm : m = med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (projLength hkn)) :
    (∀ t : ℝ, 0 ≤ t →
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | m + t ≤ projLength hkn x} ≤
          2 * Real.exp (-t ^ 2 * n / 2) ∧
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | projLength hkn x ≤ m - t} ≤
          2 * Real.exp (-t ^ 2 * n / 2)) ∧
      (10 * Real.log n ≤ k → 1 / 2 * √(k / n) ≤ m) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) with hP
  obtain ⟨b, hb, hbf⟩ := exists_orthonormal hkn
  have hf : Measurable (projLength hkn) := by rw [hbf]; fun_prop
  have half : 1 / 2 ≤ P.real {x | projLength hkn x ≤ m} ∧
      1 / 2 ≤ P.real {x | m ≤ projLength hkn x} := by
    obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
    rw [← hm] at h1 h2
    have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := m)))
    have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := m)) hf)
    rw [probReal_univ] at h3 h4
    have h5 : {x | projLength hkn x < m}ᶜ = {x | m ≤ projLength hkn x} := by ext x; simp
    have h6 : {x | m < projLength hkn x}ᶜ = {x | projLength hkn x ≤ m} := by ext x; simp
    rw [h5] at h3
    rw [h6] at h4
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := half
  rcases le_or_gt 2 n with hn2 | hn2
  · have hn' : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
    simp only [hbf] at h1 h2 ⊢
    refine ⟨fun t ht => ?_, fun hk => ?_⟩
    · have h3 := uniformSphereMeasure_add_le_norm_rowMap_exp hn' hb h1 ht
      have h4 := uniformSphereMeasure_norm_rowMap_le_sub_exp hn' hb h2 ht
      rw [finrank_euclideanSpace_fin] at h3 h4
      exact ⟨h3, h4⟩
    · have h5 := sqrt_div_le_two_mul_of_ten_mul_log_le hb hn' (by simpa using hk) h1
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h5
      linarith
  · obtain rfl : n = 1 := by omega
    have hne : ∀ s : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1), 1 / 2 ≤ P.real s →
        s.Nonempty := fun s hs => by
      by_contra! h0
      norm_num [h0] at hs
    obtain ⟨x, hx⟩ := hne _ h1
    obtain ⟨y, hy⟩ := hne _ h2
    have hc : m = √(k / (1 : ℕ)) :=
      le_antisymm ((show m ≤ _ from hy).trans_eq (projLength_one hkn y))
        ((projLength_one hkn x).symm.trans_le hx)
    refine ⟨fun t ht => ?_, fun _ => by rw [← hc]; linarith [hc ▸ Real.sqrt_nonneg _]⟩
    simp only [projLength_one hkn, ← hc]
    rcases ht.eq_or_lt with rfl | ht0
    · have h3 : (1 : ℝ) ≤ 2 * Real.exp (-0 ^ 2 * (1 : ℕ) / 2) := by norm_num
      exact ⟨measureReal_le_one.trans h3, measureReal_le_one.trans h3⟩
    · have h3 : ¬m + t ≤ m := by linarith
      have h4 : ¬m ≤ m - t := by linarith
      simp only [h3, h4, Set.ofPred_false, measureReal_empty]
      exact ⟨by positivity, by positivity⟩

end LecturesOnDiscreteGeometry
