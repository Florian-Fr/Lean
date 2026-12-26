module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Data.EReal.Operations

/-!
# Chapter 1, Section 1: metrics and semi-metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.1, pp. 1–2.

A metric in the book may have the value `∞`. This is `EMetricSpace`, with the distance `edist` in
`[0, ∞]`; a finite metric is `MetricSpace`, a semi-metric is `PseudoEMetricSpace`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MetricGeometry

/-- **Definition 1.1.4** (p. 2): semi-metrics. A function `d` with values in `ℝ ∪ {±∞}` is the
distance of a `PseudoEMetricSpace` if and only if it is nonnegative with `d(x, x) = 0`, symmetric,
and satisfies the triangle inequality. -/
theorem definition_1_1_4 {X : Type*} (d : X → X → EReal) :
    (∃ m : PseudoEMetricSpace X, ∀ x y, d x y = (m.edist x y : ℝ≥0∞)) ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x z ≤ d x y + d y z := by
  constructor
  · rintro ⟨m, h⟩
    refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
    · rw [h]
      exact EReal.coe_ennreal_nonneg _
    · rw [h, EReal.coe_ennreal_eq_zero]
      exact edist_self x
    · rw [h, h, EReal.coe_ennreal_eq_coe_ennreal_iff]
      exact edist_comm x y
    · rw [h, h, h, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact edist_triangle x y z
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨{ edist := fun x y => (d x y).toENNReal
              edist_self := fun x => by simp [h1]
              edist_comm := fun x y => by simp [h2 x y]
              edist_triangle := fun x y z => ?_ }, fun x y => (EReal.coe_toENNReal (h0 x y)).symm⟩
    rw [← EReal.toENNReal_add (h0 x y) (h0 y z)]
    exact EReal.toENNReal_le_toENNReal (h3 x y z)

/-- **Definition 1.1.1** (p. 1): metrics. A function `d` with values in `ℝ ∪ {±∞}` is the distance
of an `EMetricSpace` if and only if `d(x, y) > 0` for `x ≠ y` and `d(x, x) = 0`, `d` is symmetric,
and it satisfies the triangle inequality. -/
theorem definition_1_1_1 {X : Type*} (d : X → X → EReal) :
    (∃ m : EMetricSpace X, ∀ x y, d x y = (m.edist x y : ℝ≥0∞)) ↔
      ((∀ x y, x ≠ y → 0 < d x y) ∧ ∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x z ≤ d x y + d y z := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨-, h1, h2, h3⟩ := (definition_1_1_4 d).1 ⟨m.toPseudoEMetricSpace, h⟩
    refine ⟨⟨fun x y hxy => ?_, h1⟩, h2, h3⟩
    rw [h, EReal.coe_ennreal_pos]
    exact edist_pos.2 hxy
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    obtain ⟨m, hm⟩ := (definition_1_1_4 d).2 ⟨fun x y => by
      rcases eq_or_ne x y with rfl | hxy
      · exact (h1 x).ge
      · exact (h0 x y hxy).le, h1, h2, h3⟩
    refine ⟨{ m with eq_of_edist_eq_zero := fun {x y} hxy => ?_ }, hm⟩
    by_contra hne
    have := h0 x y hne
    rw [hm, EReal.coe_ennreal_pos] at this
    exact this.ne' hxy

/-- A function with values in `[0, ∞]` that vanishes exactly for equal points, is symmetric, and
satisfies the triangle inequality is the distance of an `EMetricSpace`. -/
theorem exists_eMetricSpace {X : Type*} (d : X → X → ℝ≥0∞) (h0 : ∀ x y, d x y = 0 ↔ x = y)
    (h1 : ∀ x y, d x y = d y x) (h2 : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ m : EMetricSpace X, ∀ x y, m.edist x y = d x y :=
  ⟨{ edist := d
     edist_self := fun x => (h0 x x).2 rfl
     edist_comm := h1
     edist_triangle := h2
     eq_of_edist_eq_zero := fun {x y} => (h0 x y).1 }, fun _ _ => rfl⟩

/-- A finite metric with values in `ℝ` is the distance of a `MetricSpace`. -/
theorem definition_1_1_1_finite {X : Type*} (d : X → X → ℝ) :
    (∃ m : MetricSpace X, ∀ x y, d x y = m.dist x y) ↔
      ((∀ x y, x ≠ y → 0 < d x y) ∧ ∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x z ≤ d x y + d y z := by
  constructor
  · rintro ⟨m, h⟩
    obtain rfl : d = m.dist := funext₂ h
    exact ⟨⟨fun x y => dist_pos.2, dist_self⟩, dist_comm, dist_triangle⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨{ dist := d
             dist_self := h1
             dist_comm := h2
             dist_triangle := h3
             eq_of_dist_eq_zero := fun {x y} h => not_ne_iff.1 fun hne => (h0 x y hne).ne' h },
      fun _ _ => rfl⟩

/-- **Exercise 1.1.2** (p. 2): the relation `d(x, y) ≠ ∞` is an equivalence relation, and the
restriction of `d` to each class is a finite metric. -/
theorem exercise_1_1_2 (X : Type*) [EMetricSpace X] :
    Equivalence (fun x y : X => edist x y ≠ ∞) ∧
      ∀ x : X, ∃ m : MetricSpace {y : X | edist x y ≠ ∞}, ∀ y z,
        m.toPseudoMetricSpace.edist y z = edist (y : X) (z : X) := by
  have h : Equivalence (fun x y : X => edist x y ≠ ∞) :=
    ⟨fun x => by simp, fun {x y} h => by rwa [edist_comm], fun {x y z} h h' =>
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (edist_triangle x y z)⟩
  exact ⟨h, fun x => ⟨EMetricSpace.toMetricSpace fun y z =>
    h.trans (h.symm y.2) z.2, fun y z => rfl⟩⟩

section Isometries

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Definition 1.1.3** (p. 2): distance-preserving maps are the maps with the property
`Isometry`. -/
theorem definition_1_1_3 {f : X → Y} : Isometry f ↔ ∀ x y, edist (f x) (f y) = edist x y :=
  Iff.rfl

/-- **Definition 1.1.3** (p. 2): two spaces are isometric, `X ≃ᵢ Y`, if and only if there is a
bijective distance-preserving map. -/
theorem definition_1_1_3_isometric :
    Nonempty (X ≃ᵢ Y) ↔ ∃ f : X → Y, Function.Bijective f ∧ ∀ x y, edist (f x) (f y) = edist x y :=
  ⟨fun ⟨e⟩ => ⟨e, e.bijective, e.isometry⟩,
    fun ⟨f, hf, h⟩ => ⟨⟨Equiv.ofBijective f hf, h⟩⟩⟩

end Isometries

/-- **Proposition 1.1.5** (p. 2): for a semi-metric `d` the relation `d(x, y) = 0` is an equivalence
relation, `d(x, y)` depends only on the classes of `x` and `y`, and the resulting function on the
quotient is a metric. -/
theorem proposition_1_1_5 (X : Type*) [PseudoEMetricSpace X] :
    ∃ h : Equivalence (fun x y : X => edist x y = 0),
      (∀ x y x₁ y₁ : X, edist x x₁ = 0 → edist y y₁ = 0 → edist x y = edist x₁ y₁) ∧
        ∃ m : EMetricSpace (Quotient ⟨_, h⟩), ∀ x y : X,
          m.edist (Quotient.mk _ x) (Quotient.mk _ y) = edist x y := by
  have h : Equivalence (fun x y : X => edist x y = 0) :=
    ⟨edist_self, fun {x y} h => by rwa [edist_comm], fun {x y z} h h' =>
      nonpos_iff_eq_zero.1 ((edist_triangle x y z).trans (by rw [h, h', add_zero]))⟩
  have h2 (x y x₁ y₁ : X) (hx : edist x x₁ = 0) (hy : edist y y₁ = 0) :
      edist x y = edist x₁ y₁ :=
    edist_congr hx hy
  refine ⟨h, h2, { edist := Quotient.lift₂ edist fun x y x₁ y₁ hx hy => h2 x y x₁ y₁ hx hy
                   edist_self := ?_, edist_comm := ?_, edist_triangle := ?_,
                   eq_of_edist_eq_zero := ?_ }, fun _ _ => rfl⟩
  · rintro ⟨x⟩
    exact edist_self x
  · rintro ⟨x⟩ ⟨y⟩
    exact edist_comm x y
  · rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact edist_triangle x y z
  · rintro ⟨x⟩ ⟨y⟩ hxy
    exact Quotient.sound hxy

/-- If a map from a space with a semi-metric to a metric space is surjective and preserves the
distances, then it induces an isometry of the quotient by the relation `d(x, y) = 0`. -/
theorem nonempty_isometryEquiv_separationQuotient {X Y : Type*} [PseudoEMetricSpace X]
    [EMetricSpace Y] {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f) :
    Nonempty (SeparationQuotient X ≃ᵢ Y) := by
  refine ⟨⟨Equiv.ofBijective (SeparationQuotient.lift f fun x y h => (h.map hf.continuous).eq)
    ⟨?_, fun y => ?_⟩, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    refine SeparationQuotient.mk_eq_mk.2 (EMetric.inseparable_iff.2 ?_)
    rw [← hf.edist_eq]
    exact edist_eq_zero.2 h
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨SeparationQuotient.mk x, rfl⟩
  · rintro ⟨x⟩ ⟨y⟩
    exact hf x y

/-- **Example 1.1.6** (p. 2): `d((x, y), (x', y')) = |(x - x') + (y - y')|` is a semi-metric on
`ℝ²`, and the quotient `ℝ²/d` is isometric to the real line. -/
theorem example_1_1_6 : ∃ m : PseudoMetricSpace (ℝ × ℝ),
    (∀ p q, m.dist p q = |(p.1 - q.1) + (p.2 - q.2)|) ∧
      Nonempty (@SeparationQuotient _ m.toUniformSpace.toTopologicalSpace ≃ᵢ ℝ) := by
  refine ⟨.induced (fun p : ℝ × ℝ => p.1 + p.2) inferInstance, fun p q => ?_,
    @nonempty_isometryEquiv_separationQuotient _ _
      (PseudoMetricSpace.induced (fun p : ℝ × ℝ => p.1 + p.2) inferInstance).toPseudoEMetricSpace _
      (fun p : ℝ × ℝ => p.1 + p.2) (fun p q => rfl) fun x => ⟨(x, 0), add_zero x⟩⟩
  change |p.1 + p.2 - (q.1 + q.2)| = _
  congr 1
  ring

end MetricGeometry
