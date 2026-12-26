module

public import TopComb.MetricCoverings.Overview
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Chapter 3, Section 5: arcwise isometries

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.5, pp. 85–86.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures TopComb.MetricCoverings
open scoped Topology ENNReal

namespace MetricGeometry

/-- **Definition 3.5.1** (p. 85): `f` is an arcwise isometry if `L(γ) = L(f ∘ γ)` for every path
`γ`. -/
theorem definition_3_5_1 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] (f : X → Y) :
    IsArcwiseIsometry f ↔ ∀ (γ : ℝ → X) (a b : ℝ), ContinuousOn γ (Icc a b) →
      eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) := .rfl

/-- **Exercise 3.5.2 (1)** (p. 85): a bijective map of length spaces such that it and its inverse
are arcwise isometries is an isometry. -/
theorem exercise_3_5_2_1 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X]
    [IsLengthSpace Y] {f : X ≃ Y} (hf : IsArcwiseIsometry f) (hf' : IsArcwiseIsometry f.symm) :
    Isometry f := IsArcwiseIsometry.isometry_equiv hf hf'

/-- **Exercise 3.5.2 (1)** (p. 85), other conditions: a bijective arcwise isometry of length spaces
is an isometry if its inverse is continuous, or if `X` is compact. -/
theorem exercise_3_5_2_1_continuous {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [IsLengthSpace X] [IsLengthSpace Y] {f : X ≃ Y} (hf : IsArcwiseIsometry f)
    (h : Continuous f.symm ∨ CompactSpace X) : Isometry f := by
  rcases h with h | h
  · exact hf.isometry_of_continuous_inverse h f.apply_symm_apply f.symm_apply_apply
  · exact IsArcwiseIsometry.isometry_of_compactSpace hf f.bijective

/-- **Exercise 3.5.2 (1)** (p. 85), the condition on the inverse: the projection of the length space
`[0, 1)` to the circle of length `1` is a bijective arcwise isometry, but not an isometry. -/
theorem exercise_3_5_2_1_example :
    IsLengthSpace (Ico (0 : ℝ) 1) ∧
    IsArcwiseIsometry (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) ∧
    Function.Bijective (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) ∧
    ¬ Isometry (fun t : Ico (0 : ℝ) 1 => (t : AddCircle (1 : ℝ))) :=
  have : IsGeodesicSpace (Ico (0 : ℝ) 1) := isGeodesicSpace_of_convex (convex_Ico 0 1)
  ⟨inferInstance, isArcwiseIsometry_Ico_addCircle, bijective_Ico_addCircle,
    not_isometry_Ico_addCircle⟩

/-- **Exercise 3.5.2 (2)** (p. 85): an arcwise isometry of length spaces that is a local
homeomorphism is a local isometry. -/
theorem exercise_3_5_2_2 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X]
    [IsLengthSpace Y] {f : X → Y} (hf : IsArcwiseIsometry f) (h : IsLocalHomeomorph f) :
    IsLocalIsometry f := hf.isLocalIsometry h

/-- **Exercise 3.5.2 (3)** (p. 86): `f` is an arcwise isometry if and only if it is a local arcwise
isometry: every point has a neighbourhood `U` such that `L(γ) = L(f ∘ γ)` for the paths `γ` in
`U`. -/
theorem exercise_3_5_2_3 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] (f : X → Y) :
    IsArcwiseIsometry f ↔ ∀ x, ∃ U ∈ 𝓝 x, ∀ (γ : ℝ → X) (a b : ℝ), ContinuousOn γ (Icc a b) →
      MapsTo γ (Icc a b) U → eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) :=
  ⟨fun h _ => ⟨univ, Filter.univ_mem, fun γ a b hγ _ => h γ a b hγ⟩, isArcwiseIsometry_of_locally⟩

/-- **Section 3.5** (p. 86): a path parametrized by arc length is an arcwise isometry from a segment
into the space. -/
theorem text_3_5_unitSpeed {X : Type*} [EMetricSpace X] {γ : ℝ → X} {a b : ℝ}
    (hγ : HasUnitSpeedOn γ (Icc a b)) : IsArcwiseIsometry fun t : Icc a b => γ t :=
  isArcwiseIsometry_restrict_of_hasUnitSpeedOn ordConnected_Icc hγ

/-- **Section 3.5.1** (p. 86): the curve `t ↦ (cos t, sin t)` on `[0, 1]` is an injective arcwise
isometry to the plane, but it is not an isometry onto its image for the distance of the plane. -/
theorem text_3_5_1 :
    let γ : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun t => !₂[Real.cos t, Real.sin t]
    IsArcwiseIsometry γ ∧ Function.Injective γ ∧ ¬ Isometry γ :=
  ⟨isArcwiseIsometry_circleArc, injective_circleArc, not_isometry_circleArc⟩

/-- **Example 3.5.3** (p. 86): for a compact metric space `X` the map `x ↦ d(x, ·)` to the space of
continuous functions with the distance `sup |f - g|` is an isometry onto its image. -/
theorem example_3_5_3 {X : Type*} [MetricSpace X] [CompactSpace X] :
    Isometry fun x : X => (⟨fun y => dist x y, by fun_prop⟩ : C(X, ℝ)) := by
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · exact (ContinuousMap.dist_le dist_nonneg).2 fun z => by
      rw [Real.dist_eq]
      exact abs_dist_sub_le x y z
  · refine le_trans ?_ (ContinuousMap.dist_apply_le_dist y)
    simp

/-- **Exercise 3.5.4 (i)** (p. 86): `sup |f - g|` is a metric on the continuous functions on a
compact space `X`; it is the distance of the space `C(X, ℝ)` of Mathlib, and it is given by a norm.
-/
theorem exercise_3_5_4_i {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (∀ f g : C(X, ℝ), dist f g = ⨆ x, |f x - g x|) ∧ ∀ f g : C(X, ℝ), dist f g = ‖f - g‖ :=
  ⟨fun _ _ => ContinuousMap.dist_eq_iSup.trans (iSup_congr fun _ => Real.dist_eq _ _), dist_eq_norm⟩

/-- **Exercise 3.5.4 (ii)** (p. 86): `sup_z |d(x, z) - d(y, z)| = d(x, y)`. -/
theorem exercise_3_5_4_ii {X : Type*} [MetricSpace X] [CompactSpace X] (x y : X) :
    ⨆ z, |dist x z - dist y z| = dist x y := by
  have : Nonempty X := ⟨x⟩
  rw [← (example_3_5_3 (X := X)).dist_eq x y, exercise_3_5_4_i.1]
  rfl

/-- **Section 3.5.2** (p. 86), the pleat: let `f t = t` for `t ≤ 0`, `f t = -t` for `t ∈ [0, 1]` and
`f t = t - 2` for `t ≥ 1`. This is a surjective arcwise isometry of the line to itself, and it is
not a local isometry. -/
theorem text_3_5_2 : ∃ f : ℝ → ℝ, (∀ t ≤ 0, f t = t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, f t = -t) ∧
    (∀ t ≥ 1, f t = t - 2) ∧ IsArcwiseIsometry f ∧ Function.Surjective f ∧ ¬ IsLocalIsometry f :=
  ⟨pleat, fun _ => pleat_of_le_zero, fun _ => pleat_of_mem_Icc, fun _ => pleat_of_one_le,
    isArcwiseIsometry_pleat, surjective_pleat, fun h => not_isLocalIsometryAt_pleat (h 0)⟩

end MetricGeometry
