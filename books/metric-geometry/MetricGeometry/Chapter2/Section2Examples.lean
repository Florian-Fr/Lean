module

public import TopComb.LengthStructures.Overview
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Chapter 2, Section 2: first examples of length structures

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.2, pp. 30–33.

The length of a path in a metric space is `eVariationOn γ (Icc a b)`. Piecewise smooth paths are
piecewise continuously differentiable paths, `TopComb.LengthStructures.IsPiecewiseC1`. A length that
is an integral is written as an integral with values in `[0, ∞]`.
-/

@[expose] public section

open Set Filter MeasureTheory TauCeti TopComb.LengthStructures
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Example 2.2.1** (p. 30), driving in Manhattan: in the Euclidean plane the paths that consist
of finitely many continuous pieces, each in a line parallel to a coordinate axis, with the Euclidean
length, form a length structure. Its distance is `|x₁ - y₁| + |x₂ - y₂|`. -/
theorem example_2_2_1 : ∃ L : LengthStructure (EuclideanSpace ℝ (Fin 2)), L.IsCompatible ∧
    (∀ γ a b, L.Adm γ a b ↔ (a ≤ b ∧ ContinuousOn γ (Icc a b)) ∧
      Piecewise (fun (γ : ℝ → EuclideanSpace ℝ (Fin 2)) a b =>
        ∃ (i : Fin 2) (c : ℝ), ∀ t ∈ Icc a b, γ t i = c) γ a b) ∧
    (∀ γ a b, L.len γ a b = eVariationOn γ (Icc a b)) ∧
      ∀ x y, L.pathEDist x y = ENNReal.ofReal (|x 0 - y 0| + |x 1 - y 1|) :=
  ⟨axisParallel, isCompatible_axisParallel, fun _ _ _ => axisParallel_adm_iff,
    fun _ _ _ => axisParallel_len, pathEDist_axisParallel⟩

/-- **Example 2.2.2** (p. 30), the metric on an island: for a convex region `A` the infimum of the
Euclidean lengths of the piecewise smooth paths in `A` is the Euclidean distance. The statement
holds for convex subsets of all normed spaces. -/
theorem example_2_2_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (hA : Convex ℝ A) (x y : A) :
    ⨅ (γ : ℝ → A) (a : ℝ) (b : ℝ)
      (_ : ContinuousOn γ (Icc a b) ∧ IsPiecewiseC1 (fun t => (γ t : E)) a b) (_ : γ a = x)
      (_ : γ b = y), eVariationOn γ (Icc a b) = edist x y := by
  rw [← LengthStructure.pathEDist_comap_conformal_one_of_convex hA x y]
  refine iInf_congr fun γ => iInf_congr fun a => iInf_congr fun b => iInf_congr fun h => ?_
  rw [LengthStructure.comap_len]
  exact iInf_congr fun _ => iInf_congr fun _ => (LengthStructure.conformal_one_len h.2).symm

/-- **Example 2.2.2** (p. 31), the rational numbers: for the length structure that is the
restriction of the length structure of `ℝ` to `ℚ`, a point is accessible only from itself. -/
theorem example_2_2_2_rat (x y : ℚ) :
    ((ofMetric ℝ).comap ((↑) : ℚ → ℝ)).Accessible x y ↔ x = y :=
  have : TotallyDisconnectedSpace ℚ := ⟨(to_countable univ).isTotallyDisconnected⟩
  LengthStructure.accessible_iff_eq

section Induced

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (L : LengthStructure Y)

/-- **Example 2.2.3** (p. 31), the induced length structure: for a map `f : X → Y` to a space with a
length structure, a continuous path in `X` is admissible if its composition with `f` is admissible,
and its length is the length of the composition. -/
theorem example_2_2_3 {γ : ℝ → X} {a b : ℝ} :
    ((L.comap f).Adm γ a b ↔ ContinuousOn γ (Icc a b) ∧ L.Adm (f ∘ γ) a b) ∧
      (L.comap f).len γ a b = L.len (f ∘ γ) a b :=
  ⟨LengthStructure.comap_adm_iff, LengthStructure.comap_len⟩

/-- **Example 2.2.3** (p. 31), the fourth condition of Section 2.1.1: the induced length structure
satisfies it if `X` has the topology induced by `f`, for instance if `X` is a subspace of `Y`. -/
theorem example_2_2_3_isCompatible (hL : L.IsCompatible) (hf : Topology.IsInducing f) :
    (L.comap f).IsCompatible :=
  hL.comap hf

/-- **Example 2.2.3** (p. 31): in general the induced length need not satisfy the fourth condition
of Section 2.1.1; an example is a constant map on `ℝ`. -/
theorem example_2_2_3_not_isCompatible :
    ¬((ofMetric ℝ).comap fun _ : ℝ => (0 : ℝ)).IsCompatible := by
  intro h
  obtain ⟨ε, hε, h⟩ := h 0 (Iio 1) (Iio_mem_nhds one_pos)
  have h1 := h id 0 1 ⟨continuousOn_id, zero_le_one, continuousOn_const⟩ rfl
    (fun h : (1 : ℝ) < 1 => lt_irrefl _ h)
  refine hε.ne' (nonpos_iff_eq_zero.1 (h1.trans_eq ?_))
  exact (ofMetric ℝ).len_const 0 zero_le_one

end Induced

/-- **Example 2.2.4** (p. 32), conformal length: for a positive continuous function `f` on the
Euclidean plane, or on any normed space, the piecewise smooth paths with the length
`∫ f(γ(t)) |γ'(t)| dt` form a length structure. -/
theorem example_2_2_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    ∃ L : LengthStructure E, L.IsCompatible ∧ (∀ γ a b, L.Adm γ a b ↔ IsPiecewiseC1 γ a b) ∧
      ∀ γ a b, L.len γ a b = ∫⁻ t in Ioc a b, ENNReal.ofReal (f (γ t)) * ‖deriv γ t‖ₑ :=
  ⟨_, LengthStructure.isCompatible_conformal_of_continuous hf hpos,
    fun _ _ _ => LengthStructure.conformal_adm_iff, fun _ _ _ => LengthStructure.conformal_len⟩

/-- **Example 2.2.5** (p. 32), Finslerian length: let `f` be a continuous function on `E × E`, for a
finite-dimensional normed space `E`, with `f(x, k v) = |k| f(x, v)` and `f(x, v) > 0` for `v ≠ 0`.
The piecewise smooth paths with the length `∫ f(γ(t), γ'(t)) dt` form a length structure. In
particular this holds if the functions `f(x, ·)` are norms that depend continuously on `x`. -/
theorem example_2_2_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E → ℝ} (hf : Continuous fun p : E × E => f p.1 p.2)
    (hhom : ∀ x (k : ℝ) v, f x (k • v) = |k| * f x v) (hpos : ∀ x v, v ≠ 0 → 0 < f x v) :
    ∃ L : LengthStructure E, L.IsCompatible ∧ (∀ γ a b, L.Adm γ a b ↔ IsPiecewiseC1 γ a b) ∧
      ∀ γ a b, L.len γ a b = ∫⁻ t in Ioc a b, ENNReal.ofReal (f (γ t) (deriv γ t)) := by
  have h (x : E) (k : ℝ) (v : E) :
      ENNReal.ofReal (f x (k • v)) = ‖k‖ₑ * ENNReal.ofReal (f x v) := by
    rw [hhom, ENNReal.ofReal_mul (abs_nonneg k), Real.eNorm_eq_ofReal_abs]
  exact ⟨LengthStructure.finsler (fun x v => ENNReal.ofReal (f x v)) h,
    LengthStructure.isCompatible_finsler
      (LengthStructure.exists_mul_enorm_le_of_continuous hf hhom hpos),
    fun _ _ _ => LengthStructure.finsler_adm_iff, fun _ _ _ => LengthStructure.finsler_len⟩

end MetricGeometry
