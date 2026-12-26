module

public import TopComb.ConeCurvature.Overview

/-!
# Chapter 9, Section 1: circular cones and the cone over the line

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 311 and 317: 9.1.9, 9.1.26.

The circular cone `x² + y² = c z²`, `z ≥ 0` in `ℝ³` is `TopComb.MetricGluing.cone c`; it is a subset
of `TopComb.MetricGluing.Space3`, the product `ℂ × ℝ` with the Euclidean metric. `IntrinsicSpace K`
is `K` with the length metric induced by the space.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures
  TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricGluing TopComb.NormalBalls
  TopComb.ConeCurvature
open scoped Topology

namespace MetricGeometry

/-- **Example 9.1.9** (p. 311), the first part: a circular cone in `ℝ³` with its origin removed is
flat, and so it is nonpositively curved. -/
theorem example_9_1_9 {c : ℝ} (hc : 0 < c) :
    IsFlat (IntrinsicSpace (cone c \ {0} : Set Space3)) ∧
      ∀ p : IntrinsicSpace (cone c \ {0} : Set Space3), CurvatureLE 0 (finiteComponent p) :=
  ⟨isFlat_circularConeDiff hc, curvatureLE_circularConeDiff hc⟩

/-- **Example 9.1.9** (p. 311), the second part: the circular cone with the origin, with its length
metric, is a complete metric space `Y`, in which the cone without the origin, with its own length
metric, is isometrically embedded as the dense complement of one point `o`. So `Y` is the
completion. There is no neighbourhood of `o` with an upper curvature bound, and `Y` is not a space
of curvature bounded above. -/
theorem example_9_1_9_completion {c : ℝ} (hc : 0 < c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (o : Y) (e : Y ≃ᵢ IntrinsicSpace (cone c))
      (f : IntrinsicSpace (cone c \ {0} : Set Space3) → Y), CompleteSpace Y ∧
      (∀ p, ((toIntrinsicSpace.symm (e (f p)) : cone c) : Space3) =
        (toIntrinsicSpace.symm p : (cone c \ {0} : Set Space3))) ∧
      Isometry f ∧ range f = {o}ᶜ ∧ DenseRange f ∧
      (∀ κ : ℝ, ∀ U ∈ 𝓝 o, ¬ IsCATOn κ U) ∧ ¬ CurvatureBoundedAbove Y := by
  have : Fact (0 < coneLength c) := ⟨coneLength_pos hc⟩
  have hr : range (fun p : IntrinsicSpace (cone c \ {0} : Set Space3) =>
      ((circularConeDiffEquiv hc).symm p : KCone 0 (AddCircle (coneLength c)))) = {apex}ᶜ := by
    change range (Subtype.val ∘ (circularConeDiffEquiv hc).symm) = _
    rw [(circularConeDiffEquiv hc).symm.surjective.range_comp, Subtype.range_coe]
  refine ⟨KCone 0 (AddCircle (coneLength c)), inferInstance, apex, circularConeEquiv hc,
    fun p => ((circularConeDiffEquiv hc).symm p : KCone 0 (AddCircle (coneLength c))),
    inferInstance, fun p => ?_, isometry_subtype_coe.comp (circularConeDiffEquiv hc).symm.isometry,
    hr, ?_, fun κ U hU => not_isCATOn_kCone_addCircle (coneLength_pos hc) (coneLength_lt hc) hU,
    not_curvatureBoundedAbove_kCone_addCircle (coneLength_pos hc) (coneLength_lt hc)⟩
  · obtain ⟨q, rfl⟩ := (circularConeDiffEquiv hc).surjective p
    simp only [IsometryEquiv.symm_apply_apply]
    rfl
  · rw [DenseRange, hr]
    exact dense_compl_apex

/-- **Example 9.1.26** (p. 317): in the Euclidean cone over the line, a complete space of
nonpositive curvature with the vertex `p`,
* the complement of `p` is locally isometric to the plane;
* every punctured ball centred at `p` is contractible;
* `p` is the only point whose small punctured balls are contractible;
* every geodesic that ends at `p` is extendible beyond `p`. -/
theorem example_9_1_26 :
    CompleteSpace (KCone 0 ℝ) ∧ IsCATSpace 0 (KCone 0 ℝ) ∧
    IsLocallyIsometricTo ({apex}ᶜ : Set (KCone 0 ℝ)) ℂ ∧
    (∀ ε > 0, ContractibleSpace (ball (apex : KCone 0 ℝ) ε \ {apex} : Set (KCone 0 ℝ))) ∧
    (∀ q : KCone 0 ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContractibleSpace (ball q ε \ {q} : Set (KCone 0 ℝ))) ↔ q = apex) ∧
    ∀ (γ : ℝ → KCone 0 ℝ) (a : ℝ), 0 < a → IsLocalGeodesicOn γ (Icc 0 a) → γ a = apex →
      IsExtendibleBeyond γ a := by
  have : IsCATSpace 1 ℝ := IsCATSpace.mono_curvature zero_le_one
  refine ⟨inferInstance, isCATSpace_kCone_iff_metricSpace.2 this,
    isLocallyIsometricTo_compl_apex (q := id) (IsometryEquiv.refl ℝ).isLocalIsometry
      Function.surjective_id, fun ε hε => contractibleSpace_ball_diff_apex hε,
    eventually_contractibleSpace_ball_diff_iff,
    fun γ a ha hγ h => isExtendibleBeyond_of_apply_eq_apex exists_pi_le_edist_real ha hγ h⟩

end MetricGeometry
