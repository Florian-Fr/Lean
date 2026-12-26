module

public import TopComb.MetricCurves.FinslerLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chapter 2, Section 4: semi-continuity and topology of Finsler lengths

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.4.2, pp. 40–41.

The length of a piecewise continuously differentiable path `γ` in an open subset `Ω` of a
finite-dimensional normed space is the integral of `f(γ(t), γ'(t))`. The function `f` is continuous
on `Ω × E`, with `f(x, k v) = |k| f(x, v)`, and positive for `v ≠ 0`
(`TopComb.MetricCurves.IsFinsler`). The length structure is `IsFinsler.lengthStructure`.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures TopComb.MetricCurves
open scoped Topology ENNReal

namespace MetricGeometry

/-- A function `f(v)` on the plane with `f(1, 0) = f(0, 1) = 1/10` and `f(1, 1) = 1`. -/
noncomputable def exampleFinsler (v : ℝ × ℝ) : ℝ :=
  (|v.1| + |v.2|) / 10 + 4 / 5 * min |v.1| |v.2|

/-- **Example 2.4.4** (p. 40), the function: `f` is continuous, `f(k v) = |k| f(v)`, `f(v) > 0` for
`v ≠ 0`, `f(1, 0) = f(0, 1) = 1/10` and `f(1, 1) = 1`. -/
theorem example_2_4_4_function : IsFinsler (fun _ : ℝ × ℝ => exampleFinsler) univ ∧
    exampleFinsler (1, 0) = 1 / 10 ∧ exampleFinsler (0, 1) = 1 / 10 ∧
      exampleFinsler (1, 1) = 1 := by
  refine ⟨⟨?_, fun _ k v => ?_, fun _ _ v hv => ?_⟩, ?_, ?_, ?_⟩
  · unfold exampleFinsler
    fun_prop
  · simp only [exampleFinsler, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    rw [← mul_min_of_nonneg _ _ (abs_nonneg k)]
    ring
  · have h1 : 0 < |v.1| + |v.2| := by
      by_contra h
      have h1 := abs_nonneg v.1
      have h2 := abs_nonneg v.2
      exact hv (Prod.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith)))
    have h2 : 0 ≤ min |v.1| |v.2| := le_min (abs_nonneg _) (abs_nonneg _)
    unfold exampleFinsler
    linarith
  · norm_num [exampleFinsler]
  · norm_num [exampleFinsler]
  · norm_num [exampleFinsler]

/-- **Example 2.4.4** (p. 40): let `f(v)` be a function on the plane with `f(k v) = |k| f(v)`,
`f(1, 0) = f(0, 1) = 1/10` and `f(1, 1) = 1`. There are broken lines from `(0, 0)` to `(1, 1)` with
sides parallel to the axes that converge uniformly to the segment. Each has length `1/5`, the
segment has length `1`, and the length is not lower semi-continuous. -/
theorem example_2_4_4 {f : ℝ × ℝ → ℝ} (hhom : ∀ (k : ℝ) v, f (k • v) = |k| * f v)
    (h1 : f (1, 0) = 1 / 10) (h2 : f (0, 1) = 1 / 10) (h3 : f (1, 1) = 1) :
    (∃ σ : ℕ → ℝ → ℝ × ℝ, (∀ n, IsPiecewiseC1 (σ n) 0 1 ∧ σ n 0 = 0 ∧ σ n 1 = (1, 1) ∧
        ∫⁻ t in Ioc 0 1, ENNReal.ofReal (f (deriv (σ n) t)) = ENNReal.ofReal (1 / 5)) ∧
      TendstoUniformlyOn σ (fun t => t • ((1, 1) : ℝ × ℝ)) atTop (Icc 0 1)) ∧
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (f (deriv (fun t : ℝ => t • ((1, 1) : ℝ × ℝ)) t)) = 1 ∧
    ∀ L : LengthStructure (ℝ × ℝ), (∀ γ a b, L.Adm γ a b ↔ IsPiecewiseC1 γ a b) →
      (∀ γ a b, L.len γ a b = ∫⁻ t in Ioc a b, ENNReal.ofReal (f (deriv γ t))) →
        ¬ L.IsLowerSemicontinuous := by
  have hF (k : ℝ) (v : ℝ × ℝ) : ENNReal.ofReal (f (k • v)) = ‖k‖ₑ * ENNReal.ofReal (f v) := by
    rw [hhom, ENNReal.ofReal_mul (abs_nonneg k), Real.eNorm_eq_ofReal_abs]
  have hsum : ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) := by simp
  have h5 : ENNReal.ofReal (f (1, 0)) + ENNReal.ofReal (f (0, 1)) = ENNReal.ofReal (1 / 5) := by
    rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hstairs := exists_stairs (F := fun v => ENNReal.ofReal (f v)) hF (1, 0) (0, 1)
  rw [hsum, h5] at hstairs
  have hd (t : ℝ) : deriv (fun t : ℝ => t • ((1, 1) : ℝ × ℝ)) t = (1, 1) := by
    have := ((hasDerivAt_id t).smul_const ((1, 1) : ℝ × ℝ)).deriv
    rwa [one_smul] at this
  have hlen : ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (f (deriv (fun t : ℝ => t • ((1, 1) : ℝ × ℝ)) t)) = 1 := by
    simp only [hd, h3]
    simp
  refine ⟨hstairs, hlen, fun L hadm hL hs => ?_⟩
  obtain ⟨σ, hσ, hlim⟩ := hstairs
  have h6 := hs 0 1 _ σ ((hadm _ _ _).2 (.of zero_le_one (by fun_prop)))
    (fun n => (hadm _ _ _).2 (hσ n).1) fun t ht => hlim.tendsto_at ht
  simp only [hL, hlen, (hσ _).2.2.2, liminf_const] at h6
  rw [ENNReal.one_le_ofReal] at h6
  norm_num at h6

/-- **Exercise 2.4.5** (p. 40): the Finsler length structure of a function `f(x, v)` on an open set
`Ω` is lower semi-continuous if and only if `f(x, v + w) ≤ f(x, v) + f(x, w)`. -/
theorem exercise_2_4_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : IsFinsler f Ω) :
    hf.lengthStructure.IsLowerSemicontinuous ↔
      ∀ x ∈ Ω, ∀ v w, f x (v + w) ≤ f x v + f x w :=
  hf.isLowerSemicontinuous_iff hΩ

/-- **Exercise 2.4.5** (p. 40), the case `f(x, v) = F(v)`: the length structure on a nonempty open
set is lower semi-continuous if and only if `F(v + w) ≤ F(v) + F(w)`. -/
theorem exercise_2_4_5_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hF : IsFinsler (fun _ => F) Ω) :
    hF.lengthStructure.IsLowerSemicontinuous ↔ ∀ v w, F (v + w) ≤ F v + F w := by
  rw [exercise_2_4_5 hΩ hF]
  exact ⟨fun h => h _ hne.some_mem, fun h _ _ => h⟩

/-- **Exercise 2.4.6** (p. 41): the topology of the distance `d` of a Finsler length structure on an
open set `Ω` is the Euclidean topology: a set is open for `d` if and only if it is open in `Ω`. -/
theorem exercise_2_4_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : IsFinsler f Ω) (U : Set Ω) :
    IsOpen (hf.lengthStructure.toSpace '' U) ↔ IsOpen U :=
  (hf.homeomorph hΩ).isOpen_image

/-- **Exercise 2.4.6** (p. 41), in terms of sequences: `d(x n, x) → 0` if and only if `x n → x`. -/
theorem exercise_2_4_6_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : IsFinsler f Ω)
    (x : ℕ → Ω) (y : Ω) :
    Tendsto (fun n => hf.lengthStructure.pathEDist (x n) y) atTop (𝓝 0) ↔
      Tendsto x atTop (𝓝 y) := by
  rw [(hf.homeomorph hΩ).isInducing.tendsto_nhds_iff, tendsto_iff_edist_tendsto_0]
  rfl

end MetricGeometry
