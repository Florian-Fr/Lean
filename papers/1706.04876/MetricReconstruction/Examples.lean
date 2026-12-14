module

public import TopComb.MetricThickening.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The examples of Remarks 3.8 and 5.1 of arXiv:1706.04876

`X = {(0, 0)} ∪ {(1/n, 0) | n ∈ ℕ} ∪ {(1/n, 1) | n ∈ ℕ} ⊆ ℝ²` (`exampleSet`, and as a type
`ExampleSpace`, with `n ≥ 1`) and
the continuous function `f : X → ℝ` with `f(x, 0) = 0` and `f(1/n, 1) = n²` (`exampleFun`). For
the maximal simplicial complexes on `X` and on `ℝ`, the laws
`μ_n = ((n − 1)/n) δ_{(1/n, 0)} + (1/n) δ_{(1/n, 1)}` (`exampleSeq`) converge to `δ_{(0, 0)}`, but
their images under the induced map of thickenings are not a Cauchy sequence (`remark_3_8`), and
the induced real values `f(μ_n) = n` do not converge (`remark_5_1`). The sequence is indexed by
`k = n − 1 ∈ ℕ`.
-/

noncomputable section

open TopComb Set Filter Topology

namespace MetricReconstruction

/-- The set `X = {(0, 0)} ∪ {(1/n, 0)} ∪ {(1/n, 1)}` (`n ≥ 1`, written `n = k + 1`) of Remarks 3.8
and 5.1 of arXiv:1706.04876. -/
def exampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p = 0 ∨ ∃ k : ℕ, p = !₂[1 / ((k : ℝ) + 1), 0] ∨ p = !₂[1 / ((k : ℝ) + 1), 1]}

/-- The metric space `X ⊆ ℝ²` of Remarks 3.8 and 5.1 of arXiv:1706.04876. -/
abbrev ExampleSpace : Type := exampleSet

/-- The point `(0, 0)` of `X`. -/
def exampleOrigin : ExampleSpace := ⟨0, Or.inl rfl⟩

/-- The point `(1/n, 0)` of `X`, `n = k + 1`. -/
def exampleLow (k : ℕ) : ExampleSpace := ⟨!₂[1 / ((k : ℝ) + 1), 0], Or.inr ⟨k, Or.inl rfl⟩⟩

/-- The point `(1/n, 1)` of `X`, `n = k + 1`. -/
def exampleHigh (k : ℕ) : ExampleSpace := ⟨!₂[1 / ((k : ℝ) + 1), 1], Or.inr ⟨k, Or.inr rfl⟩⟩

/-- The function `f(x, y) = y / x²` on `X` (with `0 / 0 = 0`): it vanishes on the points `(x, 0)`
and takes the value `n²` at `(1/n, 1)`, as in Remarks 3.8 and 5.1 of arXiv:1706.04876. -/
def exampleFun (p : ExampleSpace) : ℝ :=
  (p : EuclideanSpace ℝ (Fin 2)) 1 / ((p : EuclideanSpace ℝ (Fin 2)) 0) ^ 2

@[simp] theorem exampleFun_origin : exampleFun exampleOrigin = 0 := by
  simp [exampleFun, exampleOrigin]

@[simp] theorem exampleFun_low (k : ℕ) : exampleFun (exampleLow k) = 0 := by
  simp [exampleFun, exampleLow]

@[simp] theorem exampleFun_high (k : ℕ) : exampleFun (exampleHigh k) = ((k : ℝ) + 1) ^ 2 := by
  simp [exampleFun, exampleHigh]

theorem norm_low (k : ℕ) : ‖(exampleLow k : EuclideanSpace ℝ (Fin 2))‖ = 1 / ((k : ℝ) + 1) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  simp [exampleLow, Real.sqrt_sq_eq_abs, abs_of_pos hk]

theorem norm_high_le (k : ℕ) : ‖(exampleHigh k : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (Nat.cast_add_one_pos k)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  simp only [exampleHigh, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, one_pow]
  nlinarith

/-- The function `f` of Remarks 3.8 and 5.1 is continuous on `X`. -/
theorem continuous_exampleFun : Continuous exampleFun := by
  refine continuous_iff_continuousAt.mpr fun ⟨p, hp⟩ => ?_
  rcases hp with rfl | ⟨k, rfl | rfl⟩
  · -- Near `(0, 0)` every point of `X` lies on the `x`-axis, where `f` vanishes.
    have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 exampleOrigin] exampleFun := by
      filter_upwards [Metric.ball_mem_nhds exampleOrigin one_pos] with q hq
      obtain ⟨q, hq'⟩ := q
      have hnorm : ‖q‖ < 1 := by
        simpa [exampleOrigin, Subtype.dist_eq, dist_zero_right] using hq
      rcases hq' with rfl | ⟨j, rfl | rfl⟩
      · simp [exampleFun]
      · simp [exampleFun]
      · have h1 := PiLp.norm_apply_le (!₂[1 / ((j : ℝ) + 1), (1 : ℝ)]) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, norm_one] at h1
        linarith
    exact continuousAt_const.congr hev
  all_goals
    refine ContinuousAt.comp (g := fun p : EuclideanSpace ℝ (Fin 2) => p 1 / (p 0) ^ 2) ?_
      continuous_subtype_val.continuousAt
    refine ((PiLp.continuous_apply 2 _ 1).continuousAt).div
      (((PiLp.continuous_apply 2 _ 0).continuousAt).pow 2) ?_
    simp [(Nat.cast_add_one_pos k).ne']

/-- The maximal simplicial complex `VR(X; ∞)` on `X`. -/
abbrev exampleComplex : AbstractSimplicialComplex ExampleSpace := ⊤

/-- The weight `1/n` of `μ_n`, `n = k + 1`. -/
def exampleWeight (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 1), by positivity, by
    rw [div_le_one (Nat.cast_add_one_pos k)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩

/-- The laws `μ_n = ((n − 1)/n) δ_{(1/n, 0)} + (1/n) δ_{(1/n, 1)}` of `VR^m(X; ∞)`, `n = k + 1`. -/
def exampleSeq (k : ℕ) : ComplexThickening exampleComplex :=
  ⟨FiniteProbability.mix (exampleWeight k) (FiniteProbability.dirac (exampleLow k))
    (FiniteProbability.dirac (exampleHigh k)), FiniteProbability.support_nonempty _⟩

/-- The Dirac mass `δ_{(0, 0)}` in `VR^m(X; ∞)`. -/
def exampleLimit : ComplexThickening exampleComplex :=
  ComplexThickening.dirac (K := exampleComplex) (x := exampleOrigin) (Finset.singleton_nonempty _)

theorem linearExt_exampleSeq (f : ExampleSpace → ℝ) (k : ℕ) :
    FiniteProbability.linearExt f (exampleSeq k).1 =
      (1 - 1 / ((k : ℝ) + 1)) * f (exampleLow k) + 1 / ((k : ℝ) + 1) * f (exampleHigh k) := by
  simp [exampleSeq, FiniteProbability.linearExt_mix, exampleWeight]

/-- `μ_n → δ_{(0, 0)}` in `VR^m(X; ∞)`: `d(μ_n, δ_{(0,0)}) ≤ 3/n`. -/
theorem tendsto_exampleSeq : Tendsto exampleSeq atTop (𝓝 exampleLimit) := by
  have h3 : Tendsto (fun k : ℕ => 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
    rwa [mul_zero] at h
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h3)
  change dist (exampleSeq k).1 (FiniteProbability.dirac exampleOrigin) ≤ 3 * (1 / ((k : ℝ) + 1))
  rw [FiniteProbability.dist_dirac_right, linearExt_exampleSeq]
  have hlow : dist (exampleLow k) exampleOrigin = 1 / ((k : ℝ) + 1) := by
    rw [Subtype.dist_eq, exampleOrigin, dist_zero_right, norm_low]
  have hhigh : dist (exampleHigh k) exampleOrigin ≤ 2 := by
    rw [Subtype.dist_eq, exampleOrigin, dist_zero_right]
    exact norm_high_le k
  have hw0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hw1 : 1 / ((k : ℝ) + 1) ≤ 1 := (exampleWeight k).2.2
  rw [hlow]
  nlinarith [mul_le_mul_of_nonneg_left hhigh hw0]

/-- The image of each simplex of `VR(X; ∞)` under `f` is a simplex of `VR(ℝ; ∞)`. -/
theorem image_mem_top :
    ∀ σ ∈ exampleComplex, σ.image exampleFun ∈ (⊤ : AbstractSimplicialComplex ℝ) :=
  fun _ hσ => Finset.Nonempty.image hσ _

/-- The values `f(μ_n) = n`. -/
theorem linearExt_exampleFun_exampleSeq (k : ℕ) :
    FiniteProbability.linearExt exampleFun (exampleSeq k).1 = (k : ℝ) + 1 := by
  rw [linearExt_exampleSeq, exampleFun_low, exampleFun_high]
  field_simp
  ring

/-- **Remark 3.8** of arXiv:1706.04876: `f : X → ℝ` is continuous and `μ_n → δ_{(0,0)}` in
`VR^m(X; ∞)`, but the images `f̃(μ_n) = ((n − 1)/n) δ_0 + (1/n) δ_{n²}` under the induced map
`f̃ : VR^m(X; ∞) → VR^m(ℝ; ∞)` do not form a Cauchy sequence; so `f̃` is not continuous. -/
theorem remark_3_8 :
    Continuous exampleFun ∧ Tendsto exampleSeq atTop (𝓝 exampleLimit) ∧
      ¬ CauchySeq fun k => ComplexThickening.map exampleFun image_mem_top (exampleSeq k) := by
  refine ⟨continuous_exampleFun, tendsto_exampleSeq, fun hc => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hc 1 one_pos
  have hlt := hN (N + 1) (Nat.le_succ N)
  have hle := FiniteProbability.linearExt_sub_le_dist (f := id) LipschitzWith.id
    (FiniteProbability.map exampleFun (exampleSeq (N + 1)).1)
    (FiniteProbability.map exampleFun (exampleSeq N).1)
  rw [FiniteProbability.linearExt_map, FiniteProbability.linearExt_map] at hle
  simp only [Function.id_comp, linearExt_exampleFun_exampleSeq] at hle
  change dist (FiniteProbability.map exampleFun (exampleSeq (N + 1)).1)
    (FiniteProbability.map exampleFun (exampleSeq N).1) < 1 at hlt
  push_cast at hle
  linarith

/-- **Remark 5.1** of arXiv:1706.04876: `f : X → ℝ` is continuous and `μ_n → δ_{(0,0)}` in
`VR^m(X; ∞)`, but the induced values `f(μ_n) = n` do not converge; so the induced map
`VR^m(X; ∞) → ℝ` is not continuous. -/
theorem remark_5_1 :
    Continuous exampleFun ∧ Tendsto exampleSeq atTop (𝓝 exampleLimit) ∧
      ¬ ∃ y : ℝ, Tendsto (fun k => FiniteProbability.linearExt exampleFun (exampleSeq k).1)
        atTop (𝓝 y) := by
  refine ⟨continuous_exampleFun, tendsto_exampleSeq, fun ⟨y, hy⟩ => ?_⟩
  simp only [linearExt_exampleFun_exampleSeq] at hy
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) y hy

end MetricReconstruction
