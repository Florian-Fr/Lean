module

public import HypercubeHalving.Main
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Balls that halve mass assignments

Section 4 of arXiv:2612.31138 remarks that the proof of Theorem 1 applies to other sets that are
symmetric with respect to `k` pairwise orthogonal hyperplanes, in particular to balls. This is the
theorem of D. Lessure and P. Soberón on spheres, with a prescribed subspace `L'` of dimension
`k - 1` (`remark_balls`). The mass assignments are absolutely continuous, so that spheres are null
sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Module
open TopComb TopComb.MassPartition

namespace HypercubeHalving

variable {m k d : ℕ}

theorem norm_shifted_sq (s t : ℝ) (x : E (m + 1)) :
    ‖shifted s t x‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 - 2 * s * t * x 0 + t ^ 2 := by
  have h1 : ‖(EuclideanSpace.single 0 t : E (m + 1))‖ ^ 2 = t ^ 2 := by simp
  have h2 : inner ℝ (s • x) (EuclideanSpace.single 0 t : E (m + 1)) = s * t * x 0 := by
    rw [inner_smul_left, EuclideanSpace.inner_single_right]
    simp [mul_assoc]
  rw [shifted, @norm_sub_sq ℝ, h1, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    RCLike.re_to_real]
  ring

/-- For `s ≠ 0` and `t ≠ 0` the function is a quotient whose denominator has no zeros. -/
theorem ballFun_eq {s t : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (x : E (m + 1)) :
    gaugeFun norm s t x = (s * ‖x‖ ^ 2 - 2 * t * x 0) / (‖shifted s t x‖ + |t|) := by
  have hpos : 0 < ‖shifted s t x‖ + |t| := by positivity
  rw [gaugeFun, ite_eq_right hs, div_eq_div_iff hs hpos.ne']
  linear_combination norm_shifted_sq s t x - sq_abs t

/-- The functions for the Euclidean norm are continuous in all variables, also at `s = 0`. -/
theorem continuousOn_ballFun :
    ContinuousOn (fun p : ℝ × ℝ × E (m + 1) => gaugeFun norm p.1 p.2.1 p.2.2)
      {p | p.1 ^ 2 + p.2.1 ^ 2 = 1} := by
  rintro ⟨s₀, t₀, x₀⟩ h₀
  have h₀ : s₀ ^ 2 + t₀ ^ 2 = 1 := h₀
  by_cases hs : s₀ = 0
  swap
  · exact (continuousAt_gaugeFun continuous_norm hs x₀).continuousWithinAt
  subst hs
  have hone {t : ℝ} (h : (0 : ℝ) ^ 2 + t ^ 2 = 1) : |t| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith
  have ht : t₀ ≠ 0 := fun h => by simpa [h] using hone h₀
  have hzero {t : ℝ} (h : |t| = 1) (x : E (m + 1)) :
      gaugeFun norm 0 t x = (0 * ‖x‖ ^ 2 - 2 * t * x 0) / (‖shifted 0 t x‖ + |t|) := by
    have : ‖shifted 0 t x‖ = 1 := by simp [shifted, h]
    rw [this, h]
    simp [gaugeFun]
    ring
  have hc : ContinuousAt (fun p : ℝ × ℝ × E (m + 1) =>
      (p.1 * ‖p.2.2‖ ^ 2 - 2 * p.2.1 * p.2.2 0) / (‖shifted p.1 p.2.1 p.2.2‖ + |p.2.1|))
      (0, t₀, x₀) := by
    refine ContinuousAt.div ?_ ?_ (by positivity)
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ × E (m + 1) =>
        p.1 * ‖p.2.2‖ ^ 2 - 2 * p.2.1 * p.2.2 0).continuousAt
    · exact (continuous_shifted.norm.add continuous_snd.fst.abs).continuousAt
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (hzero (hone h₀) x₀)
  have h1 : ∀ᶠ p : ℝ × ℝ × E (m + 1) in 𝓝 (0, t₀, x₀), p.2.1 ≠ 0 :=
    (continuous_snd.fst.tendsto _).eventually (isOpen_ne.mem_nhds ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p hp1 hp2
  by_cases hs : p.1 = 0
  · have hp2 : p.1 ^ 2 + p.2.1 ^ 2 = 1 := hp2
    rw [hs] at hp2
    simpa only [hs] using hzero (hone hp2) p.2.2
  · exact ballFun_eq hp1 hs p.2.2

/-- For `s ≠ 0` the norm of `s x - t e₀` is `|s|` times the distance from `x` to `(t / s) e₀`. -/
theorem norm_shifted {s : ℝ} (hs : s ≠ 0) (t : ℝ) (x : E (m + 1)) :
    ‖shifted s t x‖ = |s| * ‖x - EuclideanSpace.single 0 (t / s)‖ := by
  have h : shifted s t x = s • (x - EuclideanSpace.single 0 (t / s)) := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [shifted_apply, mul_sub]; field_simp
    · simp [shifted_apply, hi]
  rw [h, norm_smul, Real.norm_eq_abs]

/-- The level sets are null sets for absolutely continuous masses. -/
theorem null_ballFun {μ : Measure (E (m + 1))} (hμ : NullHyperplanes μ) (hac : μ ≪ volume)
    {s t : ℝ} (hst : s ^ 2 + t ^ 2 = 1) (b : ℝ) : μ {x | gaugeFun norm s t x = b} = 0 := by
  by_cases hs : s = 0
  · subst hs
    have ht : t ≠ 0 := fun h => by simp [h] at hst
    refine measure_mono_null (fun x hx => ?_) (hμ (EuclideanSpace.single 0 1) (by simp) (-b / t))
    have hx : -(t * x 0) = b := by simpa [gaugeFun] using hx
    have : x 0 = -b / t := by rw [eq_div_iff ht]; linarith
    simpa [EuclideanSpace.inner_single_right] using this
  · refine measure_mono_null (fun x hx => ?_) (hac (Measure.addHaar_sphere volume
      (EuclideanSpace.single 0 (t / s) : E (m + 1)) ((|t| + b * s) / |s|)))
    have hx : (‖shifted s t x‖ - |t|) / s = b := by simpa [gaugeFun, hs] using hx
    rw [div_eq_iff hs, norm_shifted hs] at hx
    rw [mem_sphere_iff_norm, eq_div_iff (abs_ne_zero.2 hs)]
    linarith

/-- **Balls** (Section 4 of arXiv:2612.31138; the theorem of D. Lessure and P. Soberón). Let
`1 ≤ k ≤ d`, let `μ₁, …, μ_{d+1}` be absolutely continuous mass assignments on the `k`-dimensional
subspaces of `ℝ^d`, and let `L'` be a subspace of dimension `k - 1`. Then there are a
`k`-dimensional subspace `L ⊇ L'` and a closed ball of `L` of positive radius or a closed half-space
of `L` that contains half of each of the masses on `L`. -/
theorem remark_balls (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1) → MassAssignment k d)
    (hac : ∀ i v, (μ i v : Measure (E k)) ≪ volume) (L' : Submodule ℝ (E d))
    (hL' : finrank ℝ L' = k - 1) :
    ∃ (L : Submodule ℝ (E d)) (K : Set (E d)), finrank ℝ L = k ∧ L' ≤ L ∧
      ((∃ c ∈ L, ∃ r > 0, K = {x | x ∈ L ∧ ‖x - c‖ ≤ r}) ∨ IsClosedHalfspace L K) ∧
      ∀ i, (μ i).onSubspace L K = (μ i).onSubspace L L / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨v, s, t, hL, hst, h⟩ := exists_halving_gauge hkd norm_neg
    (fun i y => (flip i).norm_map y) continuousOn_ballFun μ
    (fun i v s t b hst => null_ballFun ((μ i).null v) (hac i v) hst b) L' (by simpa using hL')
  have hball (c : E (m + 1)) {r : ℝ} (hr : 0 < r) :
      ∃ c' ∈ LinearMap.range (frameMap v).toLinearMap, ∃ r' > 0,
        frameMap v '' {x | ‖x - c‖ ≤ r} =
          {x | x ∈ LinearMap.range (frameMap v).toLinearMap ∧ ‖x - c'‖ ≤ r'} := by
    refine ⟨frameMap v c, ⟨c, rfl⟩, r, hr, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, by rw [← map_sub, (frameMap v).norm_map]; exact hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_ofPred_eq, ← (frameMap v).norm_map, map_sub]
      exact hx
  have hclosed (c : E (m + 1)) (r : ℝ) : IsClosed {x : E (m + 1) | ‖x - c‖ ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  rcases h with ⟨-, ht, a, ha⟩ | ⟨hs, ρ, hρ⟩ | h
  · exact ⟨_, _, finrank_range_frameMap v, hL, Or.inr (isClosedHalfspace_image v 0 ht a),
      fun i => onSubspace_image_eq_half _ _ (isClosed_le continuous_const (by fun_prop)) (ha i)⟩
  · have hset : {x : E (m + 1) | ‖shifted s t x‖ ≤ ρ} =
        {x | ‖x - EuclideanSpace.single 0 (t / s)‖ ≤ ρ / |s|} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, norm_shifted hs, le_div_iff₀ (abs_pos.2 hs), mul_comm]
    by_cases h0 : 0 < ρ
    · refine ⟨_, frameMap v '' {x | ‖x - EuclideanSpace.single 0 (t / s)‖ ≤ ρ / |s|},
        finrank_range_frameMap v, hL,
        Or.inl (hball (EuclideanSpace.single 0 (t / s)) (div_pos h0 (abs_pos.2 hs))),
        fun i => onSubspace_image_eq_half _ _ (hclosed _ _) ?_⟩
      rw [← hset]
      exact hρ i
    · refine ⟨_, frameMap v '' {x | ‖x - 0‖ ≤ 1}, finrank_range_frameMap v, hL,
        Or.inl (hball 0 one_pos),
        fun i => onSubspace_image_eq_half _ _ (hclosed _ _) (measureReal_eq_half_of_univ ?_ _)⟩
      have h1 : (μ i v : Measure (E (m + 1))) {x | ‖shifted s t x‖ ≤ ρ} = 0 := by
        refine measure_mono_null (fun x hx => ?_) ((μ i).null v (EuclideanSpace.single 0 1)
          (by simp) (t / s))
        have hx : |s| * ‖x - EuclideanSpace.single 0 (t / s)‖ ≤ 0 := by
          rw [← norm_shifted hs]; exact le_trans hx (not_lt.1 h0)
        have h2 : ‖x - EuclideanSpace.single 0 (t / s)‖ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hx (abs_pos.2 hs)) (norm_nonneg _)
        rw [norm_eq_zero, sub_eq_zero] at h2
        simp [h2]
      have h2 := hρ i
      rw [Measure.real, h1, ENNReal.toReal_zero] at h2
      linarith
  · exact ⟨_, frameMap v '' {x | ‖x - 0‖ ≤ 1}, finrank_range_frameMap v, hL,
        Or.inl (hball 0 one_pos),
      fun i => onSubspace_image_eq_half _ _ (hclosed _ _) (measureReal_eq_half_of_univ (h i) _)⟩

end HypercubeHalving
