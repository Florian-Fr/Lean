module

public import TopComb.HadamardSpaces.Overview

/-!
# Chapter 9, Section 2: parallel rays and the ideal boundary

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 335–336: 9.2.26–9.2.28.

A line is an isometric embedding of `ℝ`, and a ray is an isometric embedding of `ℝ≥0`. A Hadamard
space is a complete CAT(0) space (`TauCeti.IsCATZeroSpace`). Parallel lines are continued in
`MetricGeometry.Chapter9.Section2FlatStrips`.
-/

@[expose] public section

open Set Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces
open scoped NNReal

namespace MetricGeometry

section Definitions

variable {X : Type*} [MetricSpace X]

/-- **Section 9.2.4** (p. 335), lines: a curve `γ : ℝ → X` is an isometric embedding if and only if
its restriction to every closed interval is a shortest path parametrized by arc length. -/
theorem definition_line {γ : ℝ → X} : Isometry γ ↔ ∀ a b, IsShortestOn γ (Icc a b) := by
  refine ⟨fun h a b u _ v _ => (h.dist_eq u v).trans (Real.dist_eq u v), fun h =>
    Isometry.of_dist_eq fun u v => ?_⟩
  rw [Real.dist_eq]
  exact h (min u v) (max u v) u ⟨min_le_left _ _, le_max_left _ _⟩ v
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Section 9.2.4** (p. 335), rays: a curve `γ : ℝ≥0 → X` is an isometric embedding if and only if
its restriction to every interval `[0, b]` is a shortest path parametrized by arc length. -/
theorem definition_ray {γ : ℝ≥0 → X} :
    Isometry γ ↔ ∀ b, IsShortestOn (fun t => γ t.toNNReal) (Icc 0 b) := by
  refine ⟨fun h b u hu v hv => ?_, fun h => Isometry.of_dist_eq fun u v => ?_⟩
  · rw [h.dist_eq, NNReal.dist_eq, Real.coe_toNNReal u hu.1, Real.coe_toNNReal v hv.1]
  · simpa [NNReal.dist_eq] using h (max u v) u ⟨u.2, le_max_left _ _⟩ v ⟨v.2, le_max_right _ _⟩

/-- **Section 9.2.4** (p. 335): in a CAT(0) space every geodesic parametrized by arc length on `ℝ`
is a line. -/
theorem geodesic_isometry [IsCATZeroSpace X] {γ : ℝ → X} (hγ : IsLocalGeodesicOn γ univ) :
    Isometry γ := Isometry.of_dist_eq fun u v => by
  rw [dist_eq_of_isConstSpeedGeodesicOn ordConnected_univ (isConstSpeedGeodesicOn_one.2 hγ) u
    (mem_univ u) v (mem_univ v), one_mul, Real.dist_eq]

/-- **Definition 9.2.26** (p. 335): two curves with the same parameters, in particular two rays or
two lines, are parallel (`AtBoundedDist`) if and only if their uniform distance is finite. -/
theorem definition_9_2_26 {T : Type*} {γ σ : T → X} :
    AtBoundedDist γ σ ↔ ⨆ t, edist (γ t) (σ t) ≠ ⊤ := atBoundedDist_iff_iSup

/-- **Definition 9.2.26** (p. 335), the remark after it: being parallel is an equivalence relation.
-/
theorem definition_9_2_26_equivalence (T : Type*) :
    Equivalence (AtBoundedDist : (T → X) → (T → X) → Prop) := ⟨.refl, .symm, .trans⟩

/-- **Exercise 9.2.27** (p. 335) for rays: two rays in a metric space are parallel if and only if
their Hausdorff distance is finite. -/
theorem exercise_9_2_27_rays {γ σ : ℝ≥0 → X} (hγ : Isometry γ) (hσ : Isometry σ) :
    AtBoundedDist γ σ ↔ hausdorffEDist (range γ) (range σ) ≠ ⊤ :=
  atBoundedDist_iff_hausdorffEDist hγ hσ

/-- **Exercise 9.2.27** (p. 335) for lines: two lines in a metric space have finite Hausdorff
distance if and only if they are parallel, possibly after reversing one of them. -/
theorem exercise_9_2_27_lines {γ σ : ℝ → X} (hγ : Isometry γ) (hσ : Isometry σ) :
    hausdorffEDist (range γ) (range σ) ≠ ⊤ ↔
      AtBoundedDist γ σ ∨ AtBoundedDist γ fun t => σ (-t) :=
  hausdorffEDist_range_ne_top_iff_of_lines hγ hσ

/-- The change of the orientation in `exercise_9_2_27_lines` is needed: the lines `t ↦ t` and
`t ↦ -t` in `ℝ` have the same image, but their uniform distance is infinite. -/
theorem exercise_9_2_27_orientation :
    range (fun t : ℝ => t) = range (fun t : ℝ => -t) ∧
      ¬ AtBoundedDist (fun t : ℝ => t) fun t => -t :=
  ⟨by rw [neg_surjective.range_eq]; exact range_id, not_atBoundedDist_neg⟩

/-- **The ideal boundary** (p. 335): the points of `X(∞)` are the classes of parallel rays. -/
theorem definition_ideal_boundary {γ σ : ℝ≥0 → X} (hγ : Isometry γ) (hσ : Isometry σ) :
    rayEnd hγ = rayEnd hσ ↔ AtBoundedDist γ σ := rayEnd_eq_iff hγ hσ

end Definitions

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsCATZeroSpace X]

/-- **Proposition 9.2.28** (p. 335): for every point `p` and every ray `γ` in a Hadamard space there
is exactly one ray that starts at `p` and is parallel to `γ`. The space need not be locally compact.
-/
theorem proposition_9_2_28 {γ : ℝ≥0 → X} (hγ : Isometry γ) (p : X) :
    ∃! α : ℝ≥0 → X, Isometry α ∧ α 0 = p ∧ AtBoundedDist γ α := existsUnique_ray hγ p

/-- **The ideal boundary** (p. 336): every point `p` of a Hadamard space `X` and every point `ξ` of
`X(∞)` are connected by exactly one ray. -/
theorem statement_ideal_boundary (p : X) (ξ : IdealBoundary X) :
    ∃! α : {γ : ℝ≥0 → X // Isometry γ}, α.1 0 = p ∧ rayEnd α.2 = ξ := existsUnique_ray_rayEnd p ξ

end MetricGeometry
