module

public import LecturesOnDiscreteGeometry.Chapter14.Medians
public import TopComb.MetricEmbeddings.RandomSubspaces

/-!
# Chapter 15: Projections of random unit vectors

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, pp. 358–360.
-/

@[expose] public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability TopComb.MetricEmbeddings

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n k : ℕ}

/-- The function of Lemma 15.2.2 (p. 359): the length `√(x_1² + … + x_k²)` of the projection of a
point `x` of the sphere `S^(n-1)` on the first `k` coordinates, `k ≤ n`. -/
noncomputable def projLength (hkn : k ≤ n) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  √(∑ i : Fin k, (x : EuclideanSpace ℝ (Fin n)) (Fin.castLE hkn i) ^ 2)

/-- The first `k` vectors of the standard basis. -/
private noncomputable def firstVectors (hkn : k ≤ n) (i : Fin k) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (Fin.castLE hkn i) 1

private theorem orthonormal_firstVectors (hkn : k ≤ n) : Orthonormal ℝ (firstVectors hkn) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).comp _ (Fin.castLE_injective hkn)

private theorem projLength_eq (hkn : k ≤ n) :
    projLength hkn = fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ‖rowMap (firstVectors hkn) (x : EuclideanSpace ℝ (Fin n))‖ := by
  funext x
  rw [projLength, ← Real.sqrt_sq (norm_nonneg (rowMap _ _)), norm_sq_rowMap]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [firstVectors, EuclideanSpace.inner_single_left]
  simp

/-- The median of the length of the projection satisfies the two inequalities of Lemma 14.3.1. -/
private theorem half_le_projLength (hn : 1 ≤ n) (hkn : k ≤ n) {m : ℝ}
    (hm : m = med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (projLength hkn)) :
    1 / 2 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | ‖rowMap (firstVectors hkn) (x : EuclideanSpace ℝ (Fin n))‖ ≤ m} ∧
      1 / 2 ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
        {x | m ≤ ‖rowMap (firstVectors hkn) (x : EuclideanSpace ℝ (Fin n))‖} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hf : Measurable (projLength hkn) := by rw [projLength_eq]; fun_prop
  obtain ⟨h1, h2⟩ := lemma_14_3_1 P hf
  rw [← hm] at h1 h2
  have h3 := measureReal_compl (μ := P) (measurableSet_lt hf (measurable_const (a := m)))
  have h4 := measureReal_compl (μ := P) (measurableSet_lt (measurable_const (a := m)) hf)
  rw [probReal_univ] at h3 h4
  have h5 : {x | projLength hkn x < m}ᶜ = {x | m ≤ projLength hkn x} := by ext x; simp
  have h6 : {x | m < projLength hkn x}ᶜ = {x | projLength hkn x ≤ m} := by ext x; simp
  rw [h5] at h3
  rw [h6] at h4
  simp only [projLength_eq] at h3 h4 h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 15.2.2** (p. 359), with the exponent that follows from the proof of 14.1.1. Let `f(x)`
be the length of the projection of a random point `x` of `S^(n-1)`, `n ≥ 1`, on the first `k`
coordinates, and let `m` be the median of `f`. Then `P[f ≥ m + t] ≤ 2 e^(-t² n / 4)` and
`P[f ≤ m - t] ≤ 2 e^(-t² n / 4)` for all `t ≥ 0`. If `k ≥ 10 ln n` and `n` is sufficiently large,
namely `n ≥ e^40`, then `m ≥ √(k / n) / 2`. The same bound holds for all `n ≥ 3` if
`k ≥ 20 ln n`. -/
theorem lemma_15_2_2 (hn : 1 ≤ n) (hkn : k ≤ n) {m : ℝ}
    (hm : m = med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (projLength hkn)) :
    (∀ t : ℝ, 0 ≤ t →
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | m + t ≤ projLength hkn x} ≤
          2 * Real.exp (-t ^ 2 * n / 4) ∧
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real {x | projLength hkn x ≤ m - t} ≤
          2 * Real.exp (-t ^ 2 * n / 4)) ∧
      (Real.exp 40 ≤ n → 10 * Real.log n ≤ k → 1 / 2 * √(k / n) ≤ m) ∧
      (3 ≤ n → 20 * Real.log n ≤ k → 1 / 2 * √(k / n) ≤ m) := by
  obtain ⟨h1, h2⟩ := half_le_projLength hn hkn hm
  have hb := orthonormal_firstVectors hkn
  refine ⟨fun t ht => ?_, fun hn40 hk => ?_, fun hn3 hk => ?_⟩
  · have h3 := uniformSphereMeasure_add_le_norm_rowMap hb h1 ht
    have h4 := uniformSphereMeasure_norm_rowMap_le_sub hb h2 ht
    rw [finrank_euclideanSpace_fin] at h3 h4
    rw [projLength_eq]
    exact ⟨h3, h4⟩
  · have h3 : (40 : ℝ) ≤ Real.log n :=
      (Real.le_log_iff_exp_le (by exact_mod_cast hn)).2 hn40
    have h4 : 400 ≤ k := by
      have : (400 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have h5 := sqrt_div_le_two_mul_of_card hb (by rwa [Fintype.card_fin]) h1 h2
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h5
    linarith
  · have h5 := sqrt_div_le_two_mul_of_log_le hb (by simpa using hn3) (by simpa using hk) h1
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h5
    linarith

/-- **The order of the median** (p. 360). For all `k ≤ n`, `n ≥ 1`, the median `m` of the length of
the projection on the first `k` coordinates is `√(k / n) + O(1 / √n)`: the difference is at most
`10 / √n`. -/
theorem page_360_median (hn : 1 ≤ n) (hkn : k ≤ n) :
    |med (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) (projLength hkn) - √(k / n)| ≤
      10 / √n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := half_le_projLength hn hkn rfl
  have h3 := abs_sub_sqrt_div_le (orthonormal_firstVectors hkn) h1 h2
  rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at h3

/-! ### Random subspaces -/

/-- **A fixed vector and a random subspace** (p. 359). Let `L` be a subspace of `ℝⁿ`, for example
the span of the first `k` coordinate vectors, and let `x` be a unit vector. For a random orthogonal
matrix `g`, distributed by the invariant probability measure of the orthogonal group, the length of
the projection of `x` on the random subspace `g L` has the same distribution as the length of the
projection of a random unit vector on `L`. -/
theorem page_359_random_subspace (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map (fun g =>
      ‖(L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection x‖) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ‖L.starProjection (y : EuclideanSpace ℝ (Fin n))‖ :=
  (hasLaw_norm_starProjection_map _ L hx).map_eq

/-- **The Johnson–Lindenstrauss lemma by a random projection** (pp. 359–360). Let `n ≥ 3` points of
`ℝⁿ` be given, let `0 < ε ≤ 1`, and let `L` be a subspace of dimension `k ≥ 20 ln n`. For a random
orthogonal matrix `g` the orthogonal projection on `g L` is a `(1 + ε)`-embedding of the points with
the exception of an event of probability at most `2 n² e^(-ε² k / 144)`. So for `k ≤ n` with
`k > 432 ε⁻² ln n` the projection on some subspace of dimension `k` is such an embedding. -/
theorem page_359_random_projection (x : Fin n → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) :
    (∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), 3 ≤ n → 20 * Real.log n ≤ finrank ℝ L →
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).real
        {g | ¬IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i =>
          (L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection (x i)} ≤
          2 * n ^ 2 * Real.exp (-(ε ^ 2 * finrank ℝ L / 144))) ∧
    ∀ k ≤ n, 432 * ε⁻¹ ^ 2 * Real.log n < k →
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
        IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i => L.starProjection (x i) := by
  constructor
  · intro L hn hk
    have h := measureReal_not_isDEmbeddingOf_starProjection_le
      (TauCeti.haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) L hn hk h0 h1 x
    rwa [Fintype.card_fin] at h
  · intro k hkn hk
    refine exists_submodule_isDEmbeddingOf x (Fintype.card_fin n).ge hkn h0 h1 ?_
    rw [Fintype.card_fin]
    calc 432 * Real.log n = ε ^ 2 * (432 * ε⁻¹ ^ 2 * Real.log n) := by field_simp
      _ < ε ^ 2 * k := by gcongr

end LecturesOnDiscreteGeometry
