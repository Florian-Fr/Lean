module

public import TopComb.NormalBalls.Overview

/-!
# Chapter 9, Section 1: extendibility of geodesics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.1.7, pp. 317–318:
Definition 9.1.24, Proposition 9.1.25, Exercise 9.1.27, Proposition 9.1.28, Definition 9.1.29 and
Corollary 9.1.30.

A geodesic is a curve `γ` that is locally a shortest path, parametrized by arc length on an interval
`s` (`IsLocalGeodesicOn γ s`). A curve is a function on `ℝ`; only its values on `s` matter.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.NormalBalls
open scoped Topology Manifold

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {a : ℝ}

/-- **Definition 9.1.24** (p. 317): a geodesic on `[0, a]` is extendible beyond `γ a` if it is the
restriction of a geodesic on `[0, b]`, `b > a`. -/
theorem definition_9_1_24 : IsExtendibleBeyond γ a ↔
    ∃ b > a, ∃ σ : ℝ → X, IsLocalGeodesicOn σ (Icc 0 b) ∧ EqOn σ γ (Icc 0 a) := Iff.rfl

/-- **Proposition 9.1.25** (p. 317): if a geodesic `γ` on `[0, a]` in a space of curvature bounded
above is not extendible beyond `γ a`, then the punctured balls around `γ a` of all sufficiently
small radii are contractible. -/
theorem proposition_9_1_25 [CurvatureBoundedAbove X] (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (hext : ¬IsExtendibleBeyond γ a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContractibleSpace (ball (γ a) ε \ {γ a} : Set X) :=
  eventually_contractibleSpace_ball_diff ha hγ hext

/-- **Exercise 9.1.27** (p. 317), part 1: the boundary points of a surface `S` are the points `p`
that have arbitrarily small neighbourhoods `V` such that `V \ {p}` is contractible. The surface is
given by charts in the closed half-plane; no smoothness and no embedding in `ℝ³` is needed. -/
theorem exercise_9_1_27_1 {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {p : S} : (𝓡∂ 2).IsBoundaryPoint p ↔
      ∀ W ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ W ∧ ContractibleSpace (V \ {p} : Set S) :=
  isBoundaryPoint_iff_exists_contractibleSpace_diff

/-- **Exercise 9.1.27** (p. 317), part 2: Proposition 9.1.25 fails without the upper curvature
bound. There is a complete geodesic space homeomorphic to the plane, a cone of total angle `π`, with
a geodesic that is not extendible beyond its end `p`, and no punctured ball around `p` is
contractible. -/
theorem exercise_9_1_27_2 : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧
    IsGeodesicSpace X ∧ Nonempty (X ≃ₜ ℂ) ∧ ∃ γ : ℝ → X, IsLocalGeodesicOn γ (Icc 0 1) ∧
      ¬IsExtendibleBeyond γ 1 ∧ ∀ ε > 0, ¬ContractibleSpace (ball (γ 1) ε \ {γ 1} : Set X) := by
  obtain ⟨γ, h1, h2⟩ := HalfCone.exists_isShortestOn_vertex
  refine ⟨HalfCone, inferInstance, inferInstance, inferInstance, ⟨HalfCone.homeomorph.symm⟩, γ,
    h1.isLocalGeodesicOn, HalfCone.not_isExtendibleBeyond one_pos h2, fun ε hε => ?_⟩
  rw [h2]
  exact HalfCone.not_contractibleSpace_ball_diff hε

/-- **Proposition 9.1.28** (p. 317): let `X` be a complete space of curvature bounded above in which
every geodesic is extendible beyond its end. Then every geodesic on an interval `s` is the
restriction of a geodesic on `ℝ`. -/
theorem proposition_9_1_28 [CompleteSpace X] [CurvatureBoundedAbove X]
    (hX : ∀ (γ : ℝ → X) (a : ℝ), 0 < a → IsLocalGeodesicOn γ (Icc 0 a) → IsExtendibleBeyond γ a)
    {s : Set ℝ} (hs : s.OrdConnected) (hs' : s.Nontrivial) (hγ : IsLocalGeodesicOn γ s) :
    ∃ σ : ℝ → X, IsLocalGeodesicOn σ univ ∧ EqOn σ γ s :=
  have : IsGeodesicallyComplete X := ⟨fun ha h => hX _ _ ha h⟩
  exists_isLocalGeodesicOn_univ hs hs' hγ

/-- **Definition 9.1.29** (p. 318): a space is geodesically complete if it is complete and all
geodesics are extendible. -/
theorem definition_9_1_29 : IsGeodesicallyComplete X ↔ CompleteSpace X ∧
    ∀ (γ : ℝ → X) (a : ℝ), 0 < a → IsLocalGeodesicOn γ (Icc 0 a) → IsExtendibleBeyond γ a :=
  ⟨fun h => ⟨h.toCompleteSpace, fun _ _ ha hγ => h.isExtendibleBeyond ha hγ⟩, fun h =>
    have := h.1
    ⟨fun ha hγ => h.2 _ _ ha hγ⟩⟩

/-- **Corollary 9.1.30** (p. 318): for every point `p` of a geodesically complete space of curvature
bounded above there is `r > 0` such that every geodesic from `p` extends to a geodesic that is a
shortest path up to the distance `r` from `p`. -/
theorem corollary_9_1_30 [IsGeodesicallyComplete X] [CurvatureBoundedAbove X] (p : X) :
    ∃ r > 0, ∀ (γ : ℝ → X) (a : ℝ), 0 < a → IsLocalGeodesicOn γ (Icc 0 a) → γ 0 = p →
      ∃ σ : ℝ → X, IsLocalGeodesicOn σ univ ∧ EqOn σ γ (Icc 0 a) ∧ IsShortestOn σ (Icc 0 r) ∧
        dist p (σ r) = r :=
  exists_forall_isShortestOn_extension p

end MetricGeometry
