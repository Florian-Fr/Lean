module

public import TopComb.MetricEmbeddings.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.SubGaussian

/-!
# Chapter 15: The Johnson–Lindenstrauss lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, pp. 358–361.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory Real TauCeti.Probability
  TopComb.MetricEmbeddings
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

/-- **Theorem 15.2.1** (p. 358), the lemma of Johnson and Lindenstrauss. Let `x_1, …, x_n` be points
of a Euclidean space of any dimension and let `0 < ε ≤ 1`. For every `k ≥ 41 ε⁻² ln n` some linear
map to `ℓ_2^k` is a `(1 + ε)`-embedding of these points. In particular, there is such an embedding
for some `k ≤ 43 ε⁻² ln n`. -/
theorem theorem_15_2_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (∀ k : ℕ, 41 * ε⁻¹ ^ 2 * log n ≤ k → ∃ T : E →L[ℝ] EuclideanSpace ℝ (Fin k),
      IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i => T (x i)) ∧
    ∃ k : ℕ, k ≤ 43 * ε⁻¹ ^ 2 * log n ∧ ∃ T : E →L[ℝ] EuclideanSpace ℝ (Fin k),
      IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i => T (x i) := by
  have key : ∀ k : ℕ, 41 * ε⁻¹ ^ 2 * log n ≤ k → ∃ T : E →L[ℝ] EuclideanSpace ℝ (Fin k),
      IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i => T (x i) := fun k hk => by
    refine exists_continuousLinearMap_isDEmbeddingOf x h0 h1 ?_
    rw [Fintype.card_fin, Fintype.card_fin]
    calc 41 * log n = ε ^ 2 * (41 * ε⁻¹ ^ 2 * log n) := by field_simp
      _ ≤ ε ^ 2 * k := by gcongr
  refine ⟨key, ⌈41 * ε⁻¹ ^ 2 * log n⌉₊, ?_, key _ (Nat.le_ceil _)⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : log (n : ℝ) = 0 := by interval_cases n <;> simp
    simp [this]
  · have h2 : log 2 ≤ log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
    have h3 := Real.log_two_gt_d9
    have h4 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ h0).2 h1)
    have h5 : 1 / 2 ≤ log (n : ℝ) := by linarith
    have h6 : (1 : ℝ) * (1 / 2) ≤ ε⁻¹ ^ 2 * log n := mul_le_mul h4 h5 (by norm_num) (by positivity)
    have h7 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 41 * ε⁻¹ ^ 2 * log n)).le
    linarith

/-- **The constant in the dimension** (p. 361). For small `ε` the dimension `8 (1 + o(1)) ε⁻² ln n`
is enough: if `k > 8 ε⁻² ln n / (1 - 2 ε)`, `0 < ε < 1/2`, then some linear map to `ℓ_2^k` is a
`(1 + ε)`-embedding of `n` given points of a Euclidean space. -/
theorem page_361_constant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (x : Fin n → E) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {k : ℕ}
    (hk : 8 * ε⁻¹ ^ 2 * log n / (1 - 2 * ε) < k) :
    ∃ T : E →L[ℝ] EuclideanSpace ℝ (Fin k),
      IsDEmbeddingOf (1 + ε) (fun i j => dist (x i) (x j)) fun i => T (x i) := by
  refine exists_continuousLinearMap_isDEmbeddingOf_of_lt x h0 ?_
  have h2 : 0 < 1 - 2 * ε := by linarith
  rw [div_lt_iff₀ h2] at hk
  rw [Fintype.card_fin, Fintype.card_fin]
  calc 8 * log n = ε ^ 2 * (8 * ε⁻¹ ^ 2 * log n) := by field_simp
    _ < ε ^ 2 * (k * (1 - 2 * ε)) := by gcongr
    _ = _ := by ring

/-! ### Random matrices -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d k : ℕ}

/-- **Independent random unit vectors** (p. 360). Let `θ_1, …, θ_k` be independent random unit
vectors in `ℝ^d` with the uniform distribution on the sphere, and let `0 < ε ≤ 1`. With the
exception of an event of probability at most `n² e^(-99 ε² k / 2000)` the linear map
`x ↦ (⟨θ_1, x⟩, …, ⟨θ_k, x⟩)` is a `(1 + ε)`-embedding of `n` given points of `ℝ^d`. -/
theorem page_360_unit_vectors [NeZero d]
    {θ : Fin k → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hind : iIndepFun θ P)
    (hθ : ∀ i, HasLaw (θ i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun a b => dist (x a) (x b)) fun a =>
      (WithLp.toLp 2 fun i => ⟪(θ i ω : EuclideanSpace ℝ (Fin d)), x a⟫ :
        EuclideanSpace ℝ (Fin k))} ≤ n ^ 2 * exp (-(99 / 2000 * ε ^ 2 * k)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero (NeZero.ne d))
  have h := measureReal_not_isDEmbeddingOf_uniformSphere_le hind hθ h0 h1 x
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- The rows of a matrix give the product of the matrix with a vector. -/
private theorem rowMap_toLp (X : Fin k × Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    rowMap (fun i => (WithLp.toLp 2 fun j => X (i, j) : EuclideanSpace ℝ (Fin d))) y =
      WithLp.toLp 2 ((Matrix.of fun i j => X (i, j)).mulVec y.ofLp) := by
  ext i
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- The estimate for a matrix with normalized rows. -/
private theorem matrix_aux {X : Fin k × Fin d → Ω → ℝ}
    (hX : HasNormalizedRows P fun i ω =>
      (WithLp.toLp 2 fun j => X (i, j) ω : EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun a b => dist (x a) (x b)) fun a =>
      (WithLp.toLp 2 ((Matrix.of fun i j => X (i, j) ω).mulVec (x a).ofLp) :
        EuclideanSpace ℝ (Fin k))} ≤ n ^ 2 * exp (-(99 / 2000 * ε ^ 2 * k)) := by
  have h := hX.measureReal_not_isDEmbeddingOf_le h0 h1 x
  rw [Fintype.card_fin, Fintype.card_fin] at h
  refine le_of_eq_of_le ?_ h
  simp only [fun ω a => rowMap_toLp (fun p => X p ω) (x a)]

/-- **Independent normal entries** (p. 361). Let `X` be a random matrix of `k` rows and `d` columns
whose entries are independent with the distribution `N(0, 1)`, and let `0 < ε ≤ 1`. With the
exception of an event of probability at most `n² e^(-99 ε² k / 2000)` the linear map `x ↦ X x` is a
`(1 + ε)`-embedding of `n` given points of `ℝ^d` into `ℓ_2^k`. -/
theorem page_361_normal_entries {X : Fin k × Fin d → Ω → ℝ} (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hlaw : ∀ p, HasLaw (X p) (gaussianReal 0 1) P)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun a b => dist (x a) (x b)) fun a =>
      (WithLp.toLp 2 ((Matrix.of fun i j => X (i, j) ω).mulVec (x a).ofLp) :
        EuclideanSpace ℝ (Fin k))} ≤ n ^ 2 * exp (-(99 / 2000 * ε ^ 2 * k)) := by
  refine matrix_aux (hasNormalizedRows_of_entries hX hind (fun p => (hlaw p).hasSubgaussianMGF)
    fun p => ?_) x h0 h1
  have h := (hlaw p).variance_eq
  rwa [variance_id_gaussianReal, variance_of_integral_eq_zero (hlaw p).aemeasurable
    (by rw [(hlaw p).integral_eq, integral_id_gaussianReal])] at h

/-- A variable with the values `1` and `-1`, each with probability `1/2`. -/
private theorem hasLaw_rademacher {Y : Ω → ℝ} (hY : Measurable Y) (h1 : P {ω | Y ω = 1} = 1 / 2)
    (h2 : P {ω | Y ω = -1} = 1 / 2) : HasLaw Y rademacherMeasure P := by
  classical
  refine ⟨hY.aemeasurable, (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm⟩
  have h1' : P.map Y {1} = 1 / 2 := by
    rw [Measure.map_apply hY (measurableSet_singleton _)]; exact h1
  have h2' : P.map Y {-1} = 1 / 2 := by
    rw [Measure.map_apply hY (measurableSet_singleton _)]; exact h2
  refine Measure.le_iff.2 fun A hA => ?_
  have h3 : rademacherMeasure A = (if (-1 : ℝ) ∈ A then 1 / 2 else 0) +
      if (1 : ℝ) ∈ A then 1 / 2 else 0 := by
    rw [rademacherMeasure_eq]
    simp [Measure.dirac_apply' _ hA, Set.indicator_apply, ENNReal.smul_def]
  rw [h3]
  by_cases h4 : (-1 : ℝ) ∈ A <;> by_cases h5 : (1 : ℝ) ∈ A <;>
    simp only [h4, h5, ite_true, ite_false, add_zero, zero_add, zero_le]
  · nth_rw 1 [← h2']
    rw [← h1', ← measure_union (by norm_num) (measurableSet_singleton _)]
    exact measure_mono (by simp [Set.insert_subset_iff, h4, h5])
  · rw [← h2']
    exact measure_mono (by simpa using h4)
  · rw [← h1']
    exact measure_mono (by simpa using h5)

/-- **Independent signs** (p. 361). Let `X` be a random matrix of `k` rows and `d` columns whose
entries are independent and equal to `1` or `-1` with probability `1/2` each, and let `0 < ε ≤ 1`.
With the exception of an event of probability at most `n² e^(-99 ε² k / 2000)` the linear map
`x ↦ X x` is a `(1 + ε)`-embedding of `n` given points of `ℝ^d` into `ℓ_2^k`. -/
theorem page_361_random_signs {X : Fin k × Fin d → Ω → ℝ} (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P)
    (hlaw : ∀ p, P {ω | X p ω = 1} = 1 / 2 ∧ P {ω | X p ω = -1} = 1 / 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun a b => dist (x a) (x b)) fun a =>
      (WithLp.toLp 2 ((Matrix.of fun i j => X (i, j) ω).mulVec (x a).ofLp) :
        EuclideanSpace ℝ (Fin k))} ≤ n ^ 2 * exp (-(99 / 2000 * ε ^ 2 * k)) := by
  refine matrix_aux (hasNormalizedRows_of_rademacher hX hind fun p => ?_) x h0 h1
  exact hasLaw_rademacher (hX p) (hlaw p).1 (hlaw p).2

end LecturesOnDiscreteGeometry
