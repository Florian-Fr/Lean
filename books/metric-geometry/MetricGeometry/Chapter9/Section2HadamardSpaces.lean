module

public import TopComb.NonpositiveCurvatureGroups.Overview

/-!
# Chapter 9, Section 2: Hadamard spaces and uniqueness of geodesics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 324–331: 9.2.1, 9.2.2 and
9.2.8–9.2.11.

The spaces are length spaces with finite distances. The local condition of curvature at most `k` is
`CurvatureLE k X`, and the condition "in the large" is `IsCATSpace k X`; for `k = 0` it is
equivalent to `IsCATZeroSpace X`. Geodesics have constant speed (`IsConstSpeedGeodesicOn`). They are
given as paths `γ` on `[0, 1]`, with the extension `γ.extend` to the real line; only the values on
`[0, 1]` matter.
-/

@[expose] public section

open Set TauCeti Path.Homotopic TopComb TopComb.LengthSpaces TopComb.HadamardSpaces
open TopComb.MetricCoverings TopComb.NonpositiveCurvatureGroups

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- **Definition 9.2.1** (p. 324): a Hadamard space is a complete simply connected length space of
nonpositive curvature. The Hadamard spaces are the complete nonempty CAT(0) spaces. -/
theorem definition_9_2_1 [IsLengthSpace X] [CompleteSpace X] :
    SimplyConnectedSpace X ∧ CurvatureLE 0 X ↔ Nonempty X ∧ IsCATZeroSpace X := by
  constructor
  · rintro ⟨_, _⟩
    exact ⟨inferInstance, isCATSpace_zero_iff.1 (isCATSpace_of_simplyConnectedSpace le_rfl)⟩
  · rintro ⟨⟨x⟩, h⟩
    have := contractibleSpace_of_catZero x
    have := isCATSpace_zero_iff.2 h
    exact ⟨inferInstance, inferInstance⟩

/-- **After Definition 9.2.1** (p. 325): the universal covering of a complete length space of
nonpositive curvature is a Hadamard space. -/
theorem definition_9_2_1_universalCover [IsLengthSpace X] [CompleteSpace X] [CurvatureLE 0 X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    CompleteSpace (UniversalCover x₀) ∧ SimplyConnectedSpace (UniversalCover x₀) ∧
      CurvatureLE 0 (UniversalCover x₀) :=
  ⟨inferInstance, inferInstance, curvatureLE_universalCover x₀ 0⟩

/-- **Theorem 9.2.2** (p. 325), the theorem of Cartan and Hadamard: every two points of a Hadamard
space are connected by a unique geodesic. -/
theorem theorem_9_2_2 [IsLengthSpace X] [CompleteSpace X] [SimplyConnectedSpace X] [CurvatureLE 0 X]
    (p q : X) : ∃! γ : Path p q, ∃ c, IsConstSpeedGeodesicOn c γ.extend (Icc 0 1) := by
  obtain ⟨γ, ⟨-, h1⟩, h2⟩ := existsUnique_isConstSpeedGeodesicOn (κ := 0) le_rfl
    (.mk (PathConnectedSpace.somePath p q))
  exact ⟨γ, h1, fun δ hδ => h2 δ ⟨Subsingleton.elim _ _, hδ⟩⟩

/-- **Theorem 9.2.2** (p. 325), second part: every geodesic segment in a Hadamard space is a
shortest path. -/
theorem theorem_9_2_2_shortest [IsLengthSpace X] [CompleteSpace X] [SimplyConnectedSpace X]
    [CurvatureLE 0 X] {γ : ℝ → X} {d : ℝ} (hd : 0 ≤ d) (hγ : IsLocalGeodesicOn γ (Icc 0 d)) :
    IsShortestOn γ (Icc 0 d) :=
  isShortestOn_of_simplyConnectedSpace (κ := 0) le_rfl hd hγ

/-- **Corollary 9.2.8** (p. 329): let `X` be a complete length space of nonpositive curvature. Every
element of the fundamental group of `X` at `p` contains exactly one geodesic loop. -/
theorem corollary_9_2_8 [IsLengthSpace X] [CompleteSpace X] [CurvatureLE 0 X] {p : X}
    (g : FundamentalGroup X p) : ∃! γ : Path p p,
      FundamentalGroup.fromPath (.mk γ) = g ∧ ∃ c, IsConstSpeedGeodesicOn c γ.extend (Icc 0 1) := by
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := existsUnique_isConstSpeedGeodesicOn (κ := 0) le_rfl g.toPath
  exact ⟨γ, ⟨congrArg FundamentalGroup.fromPath h1, h2⟩, fun δ hδ =>
    h3 δ ⟨congrArg FundamentalGroup.toPath hδ.1, hδ.2⟩⟩

/-- **Corollary 9.2.8** (p. 329), addition: the geodesic loop is a shortest loop of its class. -/
theorem corollary_9_2_8_shortest [IsLengthSpace X] [CompleteSpace X] [CurvatureLE 0 X] {p : X}
    {γ δ : Path p p} {c : ℝ} (hγ : IsConstSpeedGeodesicOn c γ.extend (Icc 0 1))
    (h : γ.Homotopic δ) : eVariationOn γ univ ≤ eVariationOn δ univ :=
  eVariationOn_le_of_isConstSpeedGeodesicOn (κ := 0) le_rfl hγ h

/-- **Theorem 9.2.9** (p. 329): a Hadamard space of curvature at most `k` has curvature at most `k`
in the large. Here `k ≤ 0`; for `k > 0` the space has curvature at most `0`. -/
theorem theorem_9_2_9 [IsLengthSpace X] [CompleteSpace X] [SimplyConnectedSpace X] {k : ℝ}
    (hk : k ≤ 0) [CurvatureLE k X] : IsCATSpace k X :=
  isCATSpace_of_simplyConnectedSpace hk

/-- **Remark 9.2.10** (p. 330): the conclusion of Theorem 9.2.9 holds for a space of curvature at
most `k` in which every two points `x` and `y` are connected by a unique shortest path `G x y` that
depends continuously on the endpoints. This is true for every real `k`. -/
theorem remark_9_2_10 {k : ℝ} [CurvatureLE k X] (G : X → X → ℝ → X)
    (hG : ∀ x y, IsGeodesicSegment (G x y) x y)
    (huniq : ∀ x y, ∀ γ, IsGeodesicSegment γ x y → EqOn γ (G x y) (Icc 0 1))
    (hcont : ContinuousOn (fun q : (X × X) × ℝ => G q.1.1 q.1.2 q.2) (univ ×ˢ Icc 0 1)) :
    IsCATSpace k X := by
  have : IsGeodesicSpace X := ⟨fun x y => ⟨G x y, hG x y⟩⟩
  refine isCATSpace_of_continuousOn (fun x y m m' _ hm hm' e => ?_) G (fun x y _ => hG x y)
    fun p => ?_
  · obtain ⟨μ, hμ, s, hs, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    obtain ⟨ν, hν, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm'
    rw [hμ.dist_source_apply hs, hν.dist_source_apply ht] at e
    rw [huniq x y μ hμ hs, ← huniq x y ν hν hs]
    rcases eq_or_ne (dist x y) 0 with h0 | h0
    · exact dist_eq_zero.1 (by rw [hν.dist_eq s hs t ht, h0, mul_zero])
    · rw [mul_right_cancel₀ h0 e]
  · exact hcont.comp (f := fun q : X × ℝ => ((p, q.1), q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩

/-- **Remark 9.2.11** (p. 331): a complete nonempty space of nonpositive curvature in the large is
simply connected, and so it is a Hadamard space. -/
theorem remark_9_2_11 [CompleteSpace X] [Nonempty X] [IsCATSpace 0 X] :
    SimplyConnectedSpace X ∧ CurvatureLE 0 X := by
  have := isCATSpace_zero_iff.1 ‹IsCATSpace 0 X›
  have := contractibleSpace_of_catZero (Classical.arbitrary X)
  exact ⟨inferInstance, inferInstance⟩

end MetricGeometry
