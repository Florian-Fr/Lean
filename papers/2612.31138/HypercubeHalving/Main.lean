module

public import HypercubeHalving.CubeFunctions

/-!
# Hypercubes that halve mass assignments

* `theorem_1`: Theorem 1 of arXiv:2612.31138. For `1 ≤ k ≤ d`, `d + 1` mass assignments on the
  `k`-dimensional subspaces of `ℝ^d` and a subspace `L'` of dimension `k - 1` there are a
  `k`-dimensional subspace `L ⊇ L'` and a hypercube of `L`, possibly degenerate, that contains half
  of each of the `d + 1` masses on `L`.
* `theorem_1_halfspace`: the set is a hypercube with edges of positive length or a closed
  half-space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open TopComb TopComb.MassPartition
open scoped RealInnerProductSpace

namespace HypercubeHalving

variable {m k d : ℕ}

/-! ### Images under the isometry of a frame -/

theorem onSubspace_image (μ : MassAssignment k d) (v : Stiefel k d) {A : Set (E k)}
    (hA : IsClosed A) :
    μ.onSubspace (LinearMap.range (frameMap v).toLinearMap) (frameMap v '' A) =
      (μ v : Measure (E k)) A := by
  have hc : IsClosed (frameMap v '' A) :=
    (frameMap v).isometry.isClosedEmbedding.isClosedMap _ hA
  rw [μ.onSubspace_range, Measure.map_apply (frameMap v).continuous.measurable hc.measurableSet,
    preimage_image_eq _ (frameMap v).injective]

theorem onSubspace_self (μ : MassAssignment k d) (v : Stiefel k d) :
    μ.onSubspace (LinearMap.range (frameMap v).toLinearMap)
      (LinearMap.range (frameMap v).toLinearMap : Set (E d)) = (μ v : Measure (E k)) univ := by
  rw [← onSubspace_image μ v isClosed_univ, image_univ]
  rfl

/-- The image of the cube with centre `c` and edges of length `2 r` is a hypercube. -/
theorem isHypercube_image (v : Stiefel k d) (c : E k) {r : ℝ} (hr : 0 < r) :
    IsHypercube (LinearMap.range (frameMap v).toLinearMap)
      (frameMap v '' {x | ∀ i, |x i - c i| ≤ r}) := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).map (frameMap v).equivRange
  refine ⟨k, b, (frameMap v).equivRange c, r, hr, ?_⟩
  have key (x : E k) (i : Fin k) :
      ⟪(b i : E d), frameMap v x - ((frameMap v).equivRange c : E d)⟫ = x i - c i := by
    have h1 : (b i : E d) = frameMap v (EuclideanSpace.single i 1) := by simp [b]
    have h2 : ((frameMap v).equivRange c : E d) = frameMap v c := rfl
    rw [h1, h2, ← map_sub, (frameMap v).inner_map_map]
    simp
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun i => by rw [key]; exact hx i⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, fun i => by rw [← key]; exact hx i, rfl⟩

/-- The image of the half-space `{x | a ≤ t x_i}`, `t ≠ 0`, is a closed half-space. -/
theorem isClosedHalfspace_image (v : Stiefel k d) (i : Fin k) {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    IsClosedHalfspace (LinearMap.range (frameMap v).toLinearMap)
      (frameMap v '' {x | a ≤ t * x i}) := by
  have key (x : E k) : ⟪frameMap v (EuclideanSpace.single i t), frameMap v x⟫ = t * x i := by
    rw [(frameMap v).inner_map_map]
    simp [mul_comm]
  refine ⟨frameMap v (EuclideanSpace.single i t), a, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, (frameMap v).norm_map]
    simpa using ht
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, by rw [key]; exact hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, by rw [mem_ofPred_eq, ← key]; exact hx, rfl⟩

/-- To halve the masses on the span of `v` it is enough to halve them in the coordinates of `v`. -/
theorem onSubspace_image_eq_half (μ : MassAssignment k d) (v : Stiefel k d) {A : Set (E k)}
    (hA : IsClosed A)
    (h : (μ v : Measure (E k)).real A = (μ v : Measure (E k)).real univ / 2) :
    μ.onSubspace (LinearMap.range (frameMap v).toLinearMap) (frameMap v '' A) =
      μ.onSubspace (LinearMap.range (frameMap v).toLinearMap)
        (LinearMap.range (frameMap v).toLinearMap : Set (E d)) / 2 := by
  rw [onSubspace_image _ _ hA, onSubspace_self]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).1 ?_
  rw [ENNReal.toReal_div]
  exact h

theorem measureReal_eq_half_of_univ {μ : Measure (E k)} [IsFiniteMeasure μ]
    (h : μ.real univ = 0) (A : Set (E k)) : μ.real A = μ.real univ / 2 := by
  rw [h, zero_div]
  exact le_antisymm ((measureReal_mono (subset_univ _)).trans h.le) measureReal_nonneg

theorem finrank_range_frameMap (v : Stiefel k d) :
    finrank ℝ (LinearMap.range (frameMap v).toLinearMap) = k := by
  rw [LinearMap.finrank_range_of_inj (frameMap v).injective]; simp

/-- **Theorem 1 of arXiv:2612.31138, hypercubes and half-spaces.** In the situation of `theorem_1`
the set `K` can be taken to be a hypercube of `L` with edges of positive length or a closed
half-space of `L`. -/
theorem theorem_1_halfspace (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1) → MassAssignment k d)
    (L' : Submodule ℝ (E d)) (hL' : finrank ℝ L' = k - 1) :
    ∃ (L : Submodule ℝ (E d)) (K : Set (E d)), finrank ℝ L = k ∧ L' ≤ L ∧
      (IsHypercube L K ∨ IsClosedHalfspace L K) ∧
      ∀ i, (μ i).onSubspace L K = (μ i).onSubspace L L / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨v, s, t, hL, hst, h⟩ := exists_halving_gauge hkd cubeNorm_neg cubeNorm_flip
    continuousOn_cubeFun μ (fun i v s t b hst => null_cubeFun ((μ i).null v) hst b) L'
    (by simpa using hL')
  have hcube (c : E (m + 1)) (r : ℝ) : IsClosed {x : E (m + 1) | ∀ i, |x i - c i| ≤ r} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  -- it is enough to find a cube or a half-space in the coordinates of `v`
  suffices H : ∃ A : Set (E (m + 1)), IsClosed A ∧
      (IsHypercube (LinearMap.range (frameMap v).toLinearMap) (frameMap v '' A) ∨
        IsClosedHalfspace (LinearMap.range (frameMap v).toLinearMap) (frameMap v '' A)) ∧
      ∀ i, (μ i v : Measure (E (m + 1))).real A = (μ i v : Measure (E (m + 1))).real univ / 2 by
    obtain ⟨A, hA, hshape, hhalf⟩ := H
    exact ⟨_, _, finrank_range_frameMap v, hL, hshape,
      fun i => onSubspace_image_eq_half _ _ hA (hhalf i)⟩
  rcases h with ⟨-, ht, a, ha⟩ | h
  · exact ⟨_, isClosed_le continuous_const (by fun_prop),
      Or.inr (isClosedHalfspace_image v 0 ht a), ha⟩
  -- if all masses are zero, then every cube is suitable
  suffices H : (∀ i, (μ i v : Measure (E (m + 1))).real univ = 0) ∨ ∃ (c : E (m + 1)) (r : ℝ),
      0 < r ∧ ∀ i, (μ i v : Measure (E (m + 1))).real {x | ∀ i, |x i - c i| ≤ r} =
        (μ i v : Measure (E (m + 1))).real univ / 2 by
    rcases H with h | ⟨c, r, hr, h⟩
    · exact ⟨_, hcube 0 1, Or.inl (isHypercube_image v 0 one_pos),
        fun i => measureReal_eq_half_of_univ (h i) _⟩
    · exact ⟨_, hcube c r, Or.inl (isHypercube_image v c hr), h⟩
  rcases h with ⟨hs, ρ, hρ⟩ | h
  swap
  · exact Or.inl h
  by_cases h0 : 0 < ρ
  · refine Or.inr ⟨EuclideanSpace.single 0 (t / s), ρ / |s|, div_pos h0 (abs_pos.2 hs),
      fun i => ?_⟩
    rw [← setOf_cubeNorm_le hs h0]
    exact hρ i
  · -- the cube is a point or empty, and the masses are zero
    refine Or.inl fun i => ?_
    have h1 : (μ i v : Measure (E (m + 1))) {x | cubeNorm (shifted s t x) ≤ ρ} = 0 := by
      refine measure_mono_null (fun x hx => ?_) ((μ i).null v (EuclideanSpace.single 0 1)
        (by simp) (t / s))
      have hx : cubeNorm (shifted s t x) ≤ 0 := le_trans hx (not_lt.1 h0)
      have h2 : s * x 0 - t = 0 := by
        have := (abs_apply_le_cubeNorm (shifted s t x) 0).trans hx
        simpa [shifted_apply] using abs_nonpos_iff.1 this
      have h3 : x 0 = t / s := by rw [eq_div_iff hs]; linarith
      simpa [EuclideanSpace.inner_single_right] using h3
    have h2 := hρ i
    rw [Measure.real, h1, ENNReal.toReal_zero] at h2
    linarith

/-- **Theorem 1 of arXiv:2612.31138** (E. Mighdoll, P. Soberón). Let `1 ≤ k ≤ d`, let
`μ₁, …, μ_{d+1}` be mass assignments on the `k`-dimensional subspaces of `ℝ^d`, and let `L'` be a
`(k - 1)`-dimensional subspace of `ℝ^d`. Then there are a `k`-dimensional subspace `L` of `ℝ^d` with
`L' ⊆ L` and a hypercube `K ⊆ L`, possibly degenerate, with `μ_i^L (K) = μ_i^L (L) / 2` for
`i = 1, …, d + 1`. -/
theorem theorem_1 (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1) → MassAssignment k d)
    (L' : Submodule ℝ (E d)) (hL' : finrank ℝ L' = k - 1) :
    ∃ (L : Submodule ℝ (E d)) (K : Set (E d)), finrank ℝ L = k ∧ L' ≤ L ∧
      (IsHypercube L K ∨ IsDegenerateHypercube L K) ∧
      ∀ i, (μ i).onSubspace L K = (μ i).onSubspace L L / 2 := by
  obtain ⟨L, K, h1, h2, h3, h4⟩ := theorem_1_halfspace hk hkd μ L' hL'
  exact ⟨L, K, h1, h2, h3.imp_right IsClosedHalfspace.isDegenerateHypercube, h4⟩

end HypercubeHalving
