module

public import TopComb.MetricCoverings.Overview

/-!
# Chapter 3, Section 4: local isometries of complete spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.4.3, pp. 84–85.

Geodesics are parametrized by arc length: `IsLocalGeodesicOn γ s`, and `IsShortestOn γ s` for
shortest paths.
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures TopComb.LengthSpaces TopComb.MetricCoverings
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Section 3.4.3** (p. 84): a local isometry need not be a covering map. An example is the
restriction to an open segment of the identity of the line. -/
theorem text_3_4_3 : IsLocalIsometry ((↑) : Ioo (0 : ℝ) 1 → ℝ) ∧
    ¬ IsCoveringMap ((↑) : Ioo (0 : ℝ) 1 → ℝ) :=
  ⟨isLocalIsometry_subtypeVal isOpen_Ioo, not_isCoveringMap_subtypeVal_Ioo⟩

/-- **Lemma 3.4.17** (p. 84), geodesics: let `f` be a local isometry of a complete space `X`, `γ` a
geodesic on `[0, a]` in `Y`, and `f x₀ = γ 0`. There is a geodesic `γ'` in `X` with `γ' 0 = x₀` and
`f (γ' t) = γ t`, and it is unique. -/
theorem lemma_3_4_17 {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y] {f : X → Y}
    (hf : IsLocalIsometry f) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ → Y} (hγ : IsLocalGeodesicOn γ (Icc 0 a))
    {x₀ : X} (hx : f x₀ = γ 0) :
    ∃ γ' : ℝ → X, (IsLocalGeodesicOn γ' (Icc 0 a) ∧ γ' 0 = x₀ ∧ ∀ t ∈ Icc 0 a, f (γ' t) = γ t) ∧
      ∀ δ : ℝ → X, IsLocalGeodesicOn δ (Icc 0 a) → δ 0 = x₀ → (∀ t ∈ Icc 0 a, f (δ t) = γ t) →
        EqOn δ γ' (Icc 0 a) := by
  obtain ⟨γ', h1, h2⟩ := exists_unique_lift_of_isLocalGeodesicOn hf ha hγ hx
  exact ⟨γ', h1, fun δ h3 => h2 δ h3.continuousOn⟩

/-- **Lemma 3.4.17** (p. 84), shortest paths: if `X` is a complete length space and `γ` is a
shortest path, then the lift is a shortest path. -/
theorem lemma_3_4_17_shortest {X Y : Type*} [MetricSpace X] [CompleteSpace X] [IsLengthSpace X]
    [MetricSpace Y] {f : X → Y} (hf : IsLocalIsometry f) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ → Y}
    (hγ : IsShortestOn γ (Icc 0 a)) {x₀ : X} (hx : f x₀ = γ 0) :
    ∃ γ' : ℝ → X, (IsShortestOn γ' (Icc 0 a) ∧ γ' 0 = x₀ ∧ ∀ t ∈ Icc 0 a, f (γ' t) = γ t) ∧
      ∀ δ : ℝ → X, IsShortestOn δ (Icc 0 a) → δ 0 = x₀ → (∀ t ∈ Icc 0 a, f (δ t) = γ t) →
        EqOn δ γ' (Icc 0 a) := by
  obtain ⟨γ', ⟨h1, h0, h⟩, h2⟩ :=
    exists_unique_lift_of_isLocalGeodesicOn hf ha hγ.isLocalGeodesicOn hx
  refine ⟨γ', ⟨isShortestOn_of_comp hf ordConnected_Icc h1.continuousOn fun u hu v hv => ?_, h0, h⟩,
    fun δ h3 => h2 δ h3.isLocalGeodesicOn.continuousOn⟩
  rw [h hu, h hv]
  exact hγ u hu v hv

/-- **Lemma 3.4.17** (p. 84), curves of finite length: they have lifts as well. -/
theorem lemma_3_4_17_curves {X Y : Type*} [EMetricSpace X] [CompleteSpace X] [IsLengthSpace X]
    [EMetricSpace Y] {f : X → Y} (hf : IsLocalIsometry f) {x₀ : X} {y : Y} {γ : ℝ → Y}
    (hγ : IsCurveJoining γ (f x₀) y) (hfin : eVariationOn γ (Icc 0 1) ≠ ∞) :
    ∃ γ' : ℝ → X, ContinuousOn γ' (Icc 0 1) ∧ γ' 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, f (γ' t) = γ t := by
  obtain ⟨γ', x', h, -, h2⟩ := hasCurveLifting_of_completeSpace hf x₀ y γ hγ hfin
  exact ⟨γ', h.continuousOn, h.source, h2⟩

/-- **Theorem 3.4.18** (p. 84): let `f : X → Y` be a local isometry of a complete locally compact
length space `X` to a length space `Y`. Suppose that each point of `Y` has a neighbourhood `U` such
that every geodesic contained in `U` is the only shortest path between its end points. Then `f` is a
covering map. -/
theorem theorem_3_4_18 {X Y : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    [IsLengthSpace X] [MetricSpace Y] [IsLengthSpace Y] {f : X → Y} (hf : IsLocalIsometry f)
    (h : ∀ q : Y, ∃ U ∈ 𝓝 q, ∀ a ≥ 0, ∀ c : ℝ → Y, IsLocalGeodesicOn c (Icc 0 a) →
      MapsTo c (Icc 0 a) U → IsShortestOn c (Icc 0 a) ∧ ∀ c' : ℝ → Y, IsShortestOn c' (Icc 0 a) →
        c' 0 = c 0 → c' a = c a → EqOn c' c (Icc 0 a)) : IsCoveringMap f :=
  isCoveringMap_of_isShortestOn hf h

/-- **Theorem 3.4.18** (p. 84), general form: it is enough that `X` is a complete space with
shortest paths, and that each point `q` of `Y` has a radius `r > 0` such that two geodesics from `q`
of length less than `r` with the same end point are equal. -/
theorem theorem_3_4_18_radial {X Y : Type*} [MetricSpace X] [CompleteSpace X] [IsGeodesicSpace X]
    [MetricSpace Y] [IsLengthSpace Y] {f : X → Y} (hf : IsLocalIsometry f)
    (h : ∀ q : Y, ∃ r > 0, ∀ a ∈ Ico 0 r, ∀ b ∈ Ico 0 r, ∀ c₁ c₂ : ℝ → Y,
      IsLocalGeodesicOn c₁ (Icc 0 a) → IsLocalGeodesicOn c₂ (Icc 0 b) → c₁ 0 = q → c₂ 0 = q →
        c₁ a = c₂ b → a = b ∧ EqOn c₁ c₂ (Icc 0 a)) : IsCoveringMap f :=
  isCoveringMap_of_unique_radial_geodesics hf h

end MetricGeometry
