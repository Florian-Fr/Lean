module

public import ZeroMeanRoots.ConvexCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Babenko's theorem for Chebyshev spaces

Let `W ⊆ C(S¹)` be a `(2d + 1)`-dimensional space of continuous functions that contains the
constants and in which every nonconstant function takes each value at most `2d` times. Then there
is a closed interval of `S¹` of length `d/(d+1)` on which every function of `W` with mean zero
has a zero. The functions of `W` with mean zero form a `2d`-dimensional space; a basis gives a
closed curve `γ : S¹ → ℝ^{2d}` that is convex of order `2d`, and `0` lies in the convex hull of `γ`
since no function of `W` with mean zero is positive. Carathéodory's theorem for convex curves
(`theorem_2_8`) then gives `d + 1` points of the curve with `0` in their convex hull, and these
points lie in a closed interval of length `d/(d+1)`. The mean is taken with respect to any
probability measure on `S¹`, the normalized arc length (`volume`) among them.
-/

noncomputable section

namespace ZeroMeanRoots

open Set MeasureTheory

/-- The mean `∫ f dμ` of a continuous function, as a linear map. -/
def meanₗ (μ : Measure S1) [IsFiniteMeasure μ] : C(S1, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t, f t ∂μ
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c _ := integral_smul c _

theorem meanₗ_apply (μ : Measure S1) [IsFiniteMeasure μ] (f : C(S1, ℝ)) :
    meanₗ μ f = ∫ t, f t ∂μ := rfl

/-- A continuous function bounded below by `m` has mean at least `m`. -/
theorem le_integral_of_le (μ : Measure S1) [IsProbabilityMeasure μ] (f : C(S1, ℝ)) {m : ℝ}
    (h : ∀ t, m ≤ f t) : m ≤ ∫ t, f t ∂μ := by
  calc m = ∫ _, m ∂μ := by simp
    _ ≤ ∫ t, f t ∂μ := integral_mono (integrable_const m)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

/-- **Babenko's theorem for Chebyshev spaces** (Theorem 1.1 of arXiv:2503.19729v1). Let
`W ⊆ C(S¹)` have dimension `2d + 1`, contain the constants, and let every nonconstant function of
`W` take each value at most `2d` times. Then there is a closed interval of `S¹` of length
`d/(d+1)` on which every function of `W` with mean zero (for a probability measure `μ`) has a
zero. -/
theorem babenko_chebyshev {d : ℕ} (μ : Measure S1) [IsProbabilityMeasure μ]
    (W : Submodule ℝ C(S1, ℝ)) (hW : Module.finrank ℝ W = 2 * d + 1)
    (hconst : ∀ c : ℝ, ContinuousMap.const S1 c ∈ W)
    (hcheb : ∀ f ∈ W, (∃ s t, f s ≠ f t) →
      ∀ b : ℝ, {t | f t = b}.Finite ∧ {t | f t = b}.ncard ≤ 2 * d) :
    ∃ a₀ : ℝ, ∀ f ∈ W, ∫ t, f t ∂μ = 0 → ∃ t ∈ arc a₀ (d / (d + 1)), f t = 0 := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  set I : W →ₗ[ℝ] ℝ := (meanₗ μ).domRestrict W
  have hI1 : I ⟨ContinuousMap.const S1 1, hconst 1⟩ = 1 := by
    simp [I, meanₗ_apply]
  have hrange : Module.finrank ℝ (LinearMap.range I) = 1 := by
    have : LinearMap.range I = ⊤ := by
      refine eq_top_iff.2 fun c _ => ⟨c • ⟨ContinuousMap.const S1 1, hconst 1⟩, ?_⟩
      rw [map_smul, hI1, smul_eq_mul, mul_one]
    rw [this, finrank_top, Module.finrank_self]
  have hK : Module.finrank ℝ (LinearMap.ker I) = 2 * d := by
    have := LinearMap.finrank_range_add_finrank_ker I
    omega
  set W₀ : Submodule ℝ C(S1, ℝ) := (LinearMap.ker I).map W.subtype
  have hW₀ : Module.finrank ℝ W₀ = 2 * d :=
    (Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq.symm.trans hK
  have hW₀mem : ∀ f, f ∈ W₀ ↔ f ∈ W ∧ ∫ t, f t ∂μ = 0 := by
    intro f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, hg⟩
    · rintro ⟨hf, hmean⟩
      exact ⟨⟨f, hf⟩, hmean, rfl⟩
  let φ : V (2 * d) ≃ₗ[ℝ] W₀ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hW₀, finrank_euclideanSpace_fin])
  let F : V (2 * d) → C(S1, ℝ) := fun a => (φ a : C(S1, ℝ))
  have hFW : ∀ a, F a ∈ W := fun a => ((hW₀mem _).1 (φ a).2).1
  have hFmean : ∀ a, ∫ t, F a t ∂μ = 0 := fun a => ((hW₀mem _).1 (φ a).2).2
  have hFlin : ∀ a : V (2 * d), F a = ∑ i, a i • F (EuclideanSpace.single i 1) := by
    intro a
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).sum_repr a]
    simp [F, map_sum, map_smul]
  let γ : C(S1, V (2 * d)) :=
    ⟨fun t => WithLp.toLp 2 fun i => F (EuclideanSpace.single i 1) t,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (F _).continuous)⟩
  have hγ : ∀ a t, inner ℝ a (γ t) = F a t := by
    intro a t
    rw [hFlin a]
    simp [γ, PiLp.inner_apply, ContinuousMap.coe_sum, mul_comm]
  have hF0 : ∀ a, F a = 0 → a = 0 := by
    intro a ha
    have : φ a = 0 := Subtype.ext ha
    simpa using this
  have hconv : IsConvexCurve (2 * d + 1) γ := by
    intro a ha b
    simp only [hγ]
    refine (hcheb (F a) (hFW a) ?_ b).imp_right fun h => h.trans (Nat.le_succ _)
    by_contra hc
    push Not at hc
    have hconst' : F a = ContinuousMap.const S1 (F a 0) := ContinuousMap.ext fun t => hc t 0
    have : F a 0 = 0 := by
      have := hFmean a
      rw [hconst'] at this
      simpa using this
    exact ha (hF0 a (by rw [hconst', this]; rfl))
  have h0 : (0 : V (2 * d)) ∈ convexHull ℝ (range γ) := by
    by_contra h0
    have hC := isCompact_convexHull_V (isCompact_range γ.continuous)
    obtain ⟨f, u, hfu, hu⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hC.isClosed h0
    rw [map_zero] at hu
    set a := -(InnerProductSpace.toDual ℝ (V (2 * d))).symm f
    have hpos : ∀ t, -u ≤ F a t := by
      intro t
      rw [← hγ]
      have := hfu _ (subset_convexHull ℝ _ (mem_range_self t))
      simp only [a, inner_neg_left, InnerProductSpace.toDual_symm_apply]
      linarith
    have := le_integral_of_le μ (F a) hpos
    rw [hFmean] at this
    linarith
  obtain ⟨x, hx⟩ := theorem_2_8 γ hconv h0
  obtain ⟨a₀, ha₀⟩ := exists_arc_of_zero_mem_convexHull γ hx
  refine ⟨a₀, fun f hf hmean => ?_⟩
  set a := φ.symm ⟨f, (hW₀mem f).2 ⟨hf, hmean⟩⟩
  have hfa : F a = f := by simp [F, a]
  obtain ⟨t, ht, h⟩ := ha₀ a
  exact ⟨t, ht, by rw [hγ, hfa] at h; exact h⟩

/-- `babenko_chebyshev` for the normalized arc length on `S¹`. -/
theorem babenko_chebyshev_volume {d : ℕ} (W : Submodule ℝ C(S1, ℝ))
    (hW : Module.finrank ℝ W = 2 * d + 1) (hconst : ∀ c : ℝ, ContinuousMap.const S1 c ∈ W)
    (hcheb : ∀ f ∈ W, (∃ s t, f s ≠ f t) →
      ∀ b : ℝ, {t | f t = b}.Finite ∧ {t | f t = b}.ncard ≤ 2 * d) :
    ∃ a₀ : ℝ, ∀ f ∈ W, ∫ t, f t = 0 → ∃ t ∈ arc a₀ (d / (d + 1)), f t = 0 :=
  haveI : IsProbabilityMeasure (volume : Measure S1) := ⟨by simp [AddCircle.measure_univ]⟩
  babenko_chebyshev volume W hW hconst hcheb

end ZeroMeanRoots
