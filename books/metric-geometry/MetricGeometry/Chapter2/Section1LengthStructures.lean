module

public import TopComb.LengthStructures.Overview

/-!
# Chapter 2, Section 1: length structures

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.1, pp. 26–30.

A length structure on a topological space `X` is `TopComb.LengthStructures.LengthStructure X`. A
path is a map `γ : ℝ → X` that is read on an interval `[a, b]`; `L.Adm γ a b` says that it is
admissible, and `L.len γ a b` is its length. The constant paths are admissible and have length `0`.
The fourth condition on the length (p. 27) is the property `L.IsCompatible`, which is a hypothesis
of the results that use it.

The associated distance `d_L` is `L.pathEDist`, with values in `[0, ∞]`, and `L.Space` is the set
`X` with this distance; the identity from `X` to `L.Space` is `L.toSpace`. The distance is `∞` if
there is no admissible path. Length spaces are `TauCeti.IsLengthSpace`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures
open scoped Topology ENNReal

namespace MetricGeometry

section LengthStructure

variable {X : Type*} [TopologicalSpace X] (L : LengthStructure X)

/-- **Remark 2.1.1** (p. 27): the class of admissible paths and the length are invariant under all
affine changes of the parameter `φ(t) = α t + β` from `[c, d]` onto `[a, b]`, including those that
reverse the direction. -/
theorem remark_2_1_1 {γ : ℝ → X} {a b c d α β : ℝ} (h : L.Adm γ a b) (hα : α ≠ 0) (hcd : c ≤ d)
    (hφ : (fun t => α * t + β) '' Icc c d = Icc a b) :
    L.Adm (fun t => γ (α * t + β)) c d ∧ L.len (fun t => γ (α * t + β)) c d = L.len γ a b :=
  LengthStructure.adm_comp_and_len_comp h hα hcd hφ

/-- **Exercise 2.1.2** (p. 28): the distance `d_L` of a length structure on a Hausdorff space is a
metric with values in `[0, ∞]`. -/
theorem exercise_2_1_2 [T2Space X] (hL : L.IsCompatible) :
    (∀ x y, L.pathEDist x y = 0 ↔ x = y) ∧ (∀ x y, L.pathEDist x y = L.pathEDist y x) ∧
      ∀ x y z, L.pathEDist x z ≤ L.pathEDist x y + L.pathEDist y z :=
  ⟨fun x _ => ⟨hL.eq_of_pathEDist_eq_zero, fun h => h ▸ L.pathEDist_self x⟩, L.pathEDist_comm,
    L.pathEDist_triangle⟩

/-- **Exercise 2.1.3** (p. 28). 1. Accessibility by admissible paths of finite length is an
equivalence relation. 2. Its classes are the sets of points at finite distance `d_L`. 3. They are
the connected components of `(X, d_L)`, and also its path components. -/
theorem exercise_2_1_3 : Equivalence L.Accessible ∧
    (∀ x y, L.Accessible x y ↔ L.pathEDist x y ≠ ∞) ∧
    (∀ x y, L.Accessible x y ↔ L.toSpace y ∈ connectedComponent (L.toSpace x)) ∧
      ∀ x y, L.Accessible x y ↔ L.toSpace y ∈ pathComponent (L.toSpace x) := by
  refine ⟨L.equivalence_accessible, fun _ _ => LengthStructure.accessible_iff, fun x y => ?_,
    fun x y => ?_⟩
  · rw [connectedComponent_eq_finiteComponent, mem_finiteComponent, LengthStructure.edist_toSpace,
      LengthStructure.accessible_iff]
  · rw [pathComponent_eq_finiteComponent, mem_finiteComponent, LengthStructure.edist_toSpace,
      LengthStructure.accessible_iff]

/-- **Exercise 2.1.4** (p. 28): an admissible path of finite length is continuous with respect to
the distance `d_L`. -/
theorem exercise_2_1_4 {γ : ℝ → X} {a b : ℝ} (h : L.Adm γ a b) (hfin : L.len γ a b ≠ ∞) :
    ContinuousOn (L.toSpace ∘ γ) (Icc a b) :=
  LengthStructure.continuousOn_toSpace h hfin

/-- **Exercise 2.1.5** (p. 28): a set that is open in `X` is open in `(X, d_L)`. -/
theorem exercise_2_1_5 (hL : L.IsCompatible) {U : Set X} (hU : IsOpen U) :
    IsOpen (L.toSpace.symm ⁻¹' U) :=
  hU.preimage hL.continuous

end LengthStructure

variable {X : Type*} [EMetricSpace X]

/-- **Definition 2.1.6** (p. 29): a metric space, possibly with infinite distances, is a length
space if and only if its metric is the distance function of a length structure for some Hausdorff
topology on `X`. -/
theorem definition_2_1_6 : IsLengthSpace X ↔
    ∃ (τ : TopologicalSpace X) (L : @LengthStructure X τ), @T2Space X τ ∧ L.IsCompatible ∧
      ∀ x y : X, edist x y = L.pathEDist x y :=
  ⟨fun _ => ⟨inferInstance, ofMetric X, inferInstance, isCompatible_ofMetric,
      fun x y => (pathEDist_ofMetric_eq_edist x y).symm⟩,
    fun ⟨τ, L, _, _, h⟩ => isLengthSpace_iff_exists_lengthStructure.2 ⟨τ, L, h⟩⟩

/-- **Exercise 2.1.9** (p. 30): a length space is locally path connected. -/
theorem exercise_2_1_9 [IsLengthSpace X] (x : X) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, V ∈ 𝓝 x ∧ IsPathConnected V := by
  obtain ⟨r, hr, h⟩ := EMetric.mem_nhds_iff.1 hU
  exact ⟨Metric.eball x r, h, Metric.eball_mem_nhds x hr, isPathConnected_eball x hr⟩

/-- **Definition 2.1.10** (p. 30): a metric is strictly intrinsic, that is, points at finite
distance are joined by a curve whose length is their distance, if and only if it is the distance
function of a complete length structure `L` for some Hausdorff topology on `X`. Complete means that
any two points at finite distance are joined by an admissible path whose length is their distance
`d_L` (`LengthStructure.IsComplete`). -/
theorem definition_2_1_10 : IsStrictlyIntrinsic X ↔
    ∃ (τ : TopologicalSpace X) (L : @LengthStructure X τ), @T2Space X τ ∧ L.IsCompatible ∧
      L.IsComplete ∧ ∀ x y : X, edist x y = L.pathEDist x y :=
  ⟨fun _ => ⟨inferInstance, ofMetric X, inferInstance, isCompatible_ofMetric, isComplete_ofMetric,
      fun x y => (pathEDist_ofMetric_eq_edist x y).symm⟩,
    fun ⟨τ, L, _, _, hL, h⟩ => isStrictlyIntrinsic_iff_exists_lengthStructure.2 ⟨τ, L, hL, h⟩⟩

end MetricGeometry
