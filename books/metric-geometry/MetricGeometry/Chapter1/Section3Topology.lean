module

public import MetricGeometry.Chapter1.Section2Examples
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Chapter 1, Section 3: metrics and topology

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.3, pp. 7–8.

The topology associated with a distance function `d` is described by the predicate `IsOpenFor d` for
subsets; for a metric space it gives the open sets of Mathlib. This allows statements on several
metrics on the same set.
-/

@[expose] public section

open Set Filter
open scoped ENNReal Topology

namespace MetricGeometry

section Balls

variable {X : Type*} [EMetricSpace X]

/-- **Definition 1.3.1** (p. 7): the open ball of radius `r` is formed by the points at distance
less than `r` from `x`, the closed ball by the points at distance at most `r`. -/
theorem definition_1_3_1 (x : X) (r : ℝ≥0∞) :
    Metric.eball x r = {y | edist y x < r} ∧ Metric.closedEBall x r = {y | edist y x ≤ r} :=
  ⟨rfl, rfl⟩

/-- **Exercise 1.3.2** (a) (p. 8): if `|x₁x₂| ≥ r₁ + r₂`, then the balls are disjoint. -/
theorem exercise_1_3_2_a {x₁ x₂ : X} {r₁ r₂ : ℝ≥0∞} (h : r₁ + r₂ ≤ edist x₁ x₂) :
    Disjoint (Metric.eball x₁ r₁) (Metric.eball x₂ r₂) :=
  Metric.eball_disjoint h

/-- **Exercise 1.3.2** (b) (p. 8): if `|x₁x₂| ≤ r₁ - r₂`, then the second ball is contained in the
first. The radius `r₁` is a real number. -/
theorem exercise_1_3_2_b {x₁ x₂ : X} {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≠ ∞) (h : edist x₁ x₂ + r₂ ≤ r₁) :
    Metric.eball x₂ r₂ ⊆ Metric.eball x₁ r₁ := by
  intro y hy
  rw [Metric.mem_eball] at hy ⊢
  have hx : edist x₁ x₂ ≠ ∞ := ne_top_of_le_ne_top hr (le_self_add.trans h)
  calc edist y x₁ ≤ edist y x₂ + edist x₂ x₁ := edist_triangle _ _ _
    _ < r₂ + edist x₁ x₂ := by
      rw [edist_comm x₂ x₁]
      exact ENNReal.add_lt_add_right hx hy
    _ ≤ r₁ := by rwa [add_comm]

/-- **Exercise 1.3.2** (c) (p. 8): the converse statements need not hold. In the space `{0, 1}` of
two points at distance `1` the balls of radius `3/4` about them are disjoint, and `1 < 3/4 + 3/4`;
the ball of radius `5` about `1` is contained in the ball of radius `2` about `0`. -/
theorem exercise_1_3_2_c : ∃ x₁ x₂ : ({0, 1} : Set ℝ),
    (Disjoint (Metric.ball x₁ (3 / 4)) (Metric.ball x₂ (3 / 4)) ∧ dist x₁ x₂ < 3 / 4 + 3 / 4) ∧
      Metric.ball x₂ 5 ⊆ Metric.ball x₁ 2 ∧ ¬dist x₁ x₂ ≤ 2 - 5 := by
  have h01 : dist (⟨0, by simp⟩ : ({0, 1} : Set ℝ)) ⟨1, by simp⟩ = 1 := by
    simp [Subtype.dist_eq]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨?_, by rw [h01]; norm_num⟩, ?_, by rw [h01]; norm_num⟩
  · rw [Set.disjoint_left]
    rintro ⟨y, rfl | hy⟩ h1 h2
    · rw [Metric.mem_ball, h01] at h2
      norm_num at h2
    · obtain rfl : y = 1 := hy
      rw [Metric.mem_ball, dist_comm, h01] at h1
      norm_num at h1
  · rintro ⟨y, rfl | hy⟩ -
    · rw [Metric.mem_ball, dist_self]
      norm_num
    · obtain rfl : y = 1 := hy
      rw [Metric.mem_ball, dist_comm, h01]
      norm_num

end Balls

/-! ### The topology of a metric -/

/-- The set `U` is open for the function `d` (p. 8): for each `x ∈ U` there is an `ε > 0` such that
the ball of radius `ε` about `x` is contained in `U`. -/
def IsOpenFor {X : Type*} (d : X → X → ℝ≥0∞) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ ε > 0, ∀ y, d y x < ε → y ∈ U

/-- For a metric space the sets of `IsOpenFor` are the open sets. -/
theorem isOpenFor_edist_iff {X : Type*} [PseudoEMetricSpace X] {U : Set X} :
    IsOpenFor edist U ↔ IsOpen U :=
  EMetric.isOpen_iff.symm

/-- The topology of a distance that is carried over by a homeomorphism. -/
theorem isOpenFor_comp_iff {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y] (φ : X ≃ₜ Y)
    {U : Set X} : IsOpenFor (fun x y => edist (φ x) (φ y)) U ↔ IsOpen U := by
  rw [← φ.isOpen_image, ← isOpenFor_edist_iff]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, h⟩ := h x hx
    refine ⟨ε, hε, fun y hy => ⟨φ.symm y, h _ ?_, φ.apply_symm_apply y⟩⟩
    simpa only [φ.apply_symm_apply] using hy
  · intro h x hx
    obtain ⟨ε, hε, h⟩ := h (φ x) (mem_image_of_mem _ hx)
    exact ⟨ε, hε, fun y hy => φ.injective.mem_set_image.1 (h _ hy)⟩

/-- **Exercise 1.3.3** (p. 8): on a subset `Y` of a metric space the topology of the restricted
metric is the subspace topology. -/
theorem exercise_1_3_3 {X : Type*} [EMetricSpace X] (Y : Set X) (U : Set Y) :
    IsOpenFor (fun x y : Y => edist (x : X) y) U ↔
      ∃ V : Set X, IsOpen V ∧ U = Subtype.val ⁻¹' V := by
  change IsOpenFor (edist : Y → Y → ℝ≥0∞) U ↔ _
  rw [isOpenFor_edist_iff, isOpen_induced_iff]
  simp only [eq_comm]

/-- **Exercise 1.3.4** (p. 8): the topology of the metric product is the product topology. -/
theorem exercise_1_3_4 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] (U : Set (X × Y)) :
    IsOpenFor (fun p q => (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ)) U ↔ IsOpen U := by
  rw [← isOpenFor_comp_iff (WithLp.homeomorphProd 2 X Y).symm]
  have h (p q : X × Y) : edist ((WithLp.homeomorphProd 2 X Y).symm p)
      ((WithLp.homeomorphProd 2 X Y).symm q) =
        (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ) := by
    change edist (WithLp.toLp 2 p) (WithLp.toLp 2 q) = _
    rw [WithLp.prod_edist_eq_add (by simp)]
    simp
  simp only [h]

/-! ### Sequences -/

/-- **Definition 1.3.5** (p. 8): convergence of sequences in a topological space. -/
theorem definition_1_3_5 {X : Type*} [TopologicalSpace X] {x : ℕ → X} {a : X} :
    Tendsto x atTop (𝓝 a) ↔ ∀ U ∈ 𝓝 a, ∃ n₀, ∀ n ≥ n₀, x n ∈ U := by
  simp only [tendsto_def, mem_atTop_sets, mem_preimage, ge_iff_le]

/-- **Definition 1.3.5** (p. 8): in a metric space `xₙ → a` if and only if `|xₙ a| → 0`. -/
theorem definition_1_3_5_metric {X : Type*} [EMetricSpace X] {x : ℕ → X} {a : X} :
    Tendsto x atTop (𝓝 a) ↔ Tendsto (fun n => edist (x n) a) atTop (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

section Sequences

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Proposition 1.3.6** (1) (p. 8): a sequence has at most one limit. -/
theorem proposition_1_3_6_1 {x : ℕ → X} {a b : X} (ha : Tendsto x atTop (𝓝 a))
    (hb : Tendsto x atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-- **Proposition 1.3.6** (2) (p. 8): the points of the closure of `S` are the limits of sequences
in `S`. -/
theorem proposition_1_3_6_2 {S : Set X} {a : X} :
    a ∈ closure S ↔ ∃ x : ℕ → X, (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 a) :=
  mem_closure_iff_seq_limit

/-- **Proposition 1.3.6** (2) (p. 8): a set is closed if and only if it contains the limits of the
sequences in it. -/
theorem proposition_1_3_6_2_closed {S : Set X} :
    IsClosed S ↔ ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 a) → a ∈ S :=
  isSeqClosed_iff_isClosed.symm.trans
    ⟨fun h _ _ hx ha => h hx ha, fun h _ _ hx ha => h _ _ hx ha⟩

/-- **Proposition 1.3.6** (3) (p. 8): continuity at a point in terms of sequences. -/
theorem proposition_1_3_6_3 {f : X → Y} {a : X} :
    ContinuousAt f a ↔ ∀ x : ℕ → X, Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a)) :=
  tendsto_nhds_iff_seq_tendsto

end Sequences

end MetricGeometry
