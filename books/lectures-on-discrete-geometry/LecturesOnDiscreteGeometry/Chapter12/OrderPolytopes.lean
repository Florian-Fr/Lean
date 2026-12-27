module

public import TopComb.PosetSorting.OrderPolytopeVolume

/-!
# Chapter 12: Order polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3, pp. 303–305.

An ordering of a finite set `X` is a relation `r : X → X → Prop`. `linearExtensions r` is the finite
set of its linear extensions, `addPair r a b` is the ordering `r + (a, b)`, `orderPolytope r` is the
order polytope, regarded as a subset of `X → ℝ`, and `height r a` is the mean of the positions of
`a` in the linear extensions of `r`. -/

public section

open Finset MeasureTheory TopComb.PosetSorting

open scoped Nat

namespace LecturesOnDiscreteGeometry

variable {X : Type*} [Fintype X]

/-- **Definition 12.3.2** (p. 303), the order polytope: it consists of the points `x` of the cube
`[0, 1]^X` with `x a ≤ x b` for all `a`, `b` with `a ≤ b` in the ordering. It is a polytope: it is
compact and convex, and it is the convex hull of a finite set. -/
theorem definition_12_3_2 (r : X → X → Prop) :
    (∀ x : X → ℝ, x ∈ orderPolytope r ↔
      (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ ∀ a b, r a b → x a ≤ x b) ∧
    IsCompact (orderPolytope r) ∧ Convex ℝ (orderPolytope r) ∧
    ∃ V : Set (X → ℝ), V.Finite ∧ orderPolytope r = convexHull ℝ V :=
  ⟨fun _ => Iff.rfl, isCompact_orderPolytope r, convex_orderPolytope r,
    _, Set.toFinite _, orderPolytope_eq_convexHull r⟩

/-- **Observation 12.3.3** (p. 304). The vertices of the order polytope are the characteristic
vectors of the up-sets, that is of the sets `U` that contain with `a` all `b` with `a ≤ b`. The
order polytope is their convex hull. -/
theorem observation_12_3_3 (r : X → X → Prop) :
    (orderPolytope r).extremePoints ℝ =
      {x | ∃ U : Set X, (∀ a b, a ∈ U → r a b → b ∈ U) ∧ x = U.indicator 1} ∧
    orderPolytope r =
      convexHull ℝ {x | ∃ U : Set X, (∀ a b, a ∈ U → r a b → b ∈ U) ∧ x = U.indicator 1} := by
  have h : {x : X → ℝ | ∃ U : Set X, (∀ a b, a ∈ U → r a b → b ∈ U) ∧ x = U.indicator 1} =
      (fun U : Set X => U.indicator (1 : X → ℝ)) '' {U | IsUpSet r U} := by
    ext x
    exact exists_congr fun U => and_congr Iff.rfl eq_comm
  rw [h]
  exact ⟨extremePoints_orderPolytope r, orderPolytope_eq_convexHull r⟩

/-- **Observation 12.3.4 (i)** (p. 304). For a linear ordering of a set of `n` elements the order
polytope is a simplex, that is the convex hull of `n + 1` affinely independent points, and its
volume is `1 / n!`. -/
theorem observation_12_3_4_i (r : X → X → Prop) [IsLinearOrder X r] :
    (∃ v : Fin (Fintype.card X + 1) → X → ℝ,
      AffineIndependent ℝ v ∧ orderPolytope r = convexHull ℝ (Set.range v)) ∧
    volume.real (orderPolytope r) = 1 / (Fintype.card X)! := by
  refine ⟨?_, volume_orderPolytope_of_isLinearOrder⟩
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl r
  exact ⟨chainVertex e, affineIndependent_chainVertex e, (convexHull_range_chainVertex e).symm⟩

/-- **Observation 12.3.4 (ii)** (p. 304). For a partial ordering of a set of `n` elements the
simplices of the linear extensions cover the order polytope and have disjoint interiors. The volume
of the order polytope is `e / n!`, where `e` is the number of linear extensions. -/
theorem observation_12_3_4_ii (r : X → X → Prop) [IsPartialOrder X r] :
    orderPolytope r = ⋃ s ∈ linearExtensions r, orderPolytope s ∧
    (∀ s ∈ linearExtensions r, ∀ t ∈ linearExtensions r, s ≠ t →
      Disjoint (interior (orderPolytope s)) (interior (orderPolytope t))) ∧
    volume.real (orderPolytope r) = #(linearExtensions r) / (Fintype.card X)! := by
  refine ⟨orderPolytope_eq_biUnion r, fun s hs t ht hst => ?_, volume_orderPolytope r⟩
  have := (mem_linearExtensions.1 hs).1
  have := (mem_linearExtensions.1 ht).1
  exact disjoint_interior_orderPolytope hst

/-- **Lemma 12.3.5** (p. 305). The centre of gravity of the order polytope of a set of `n` elements
has the coordinates `h(a) / (n + 1)`, where `h(a)` is the height of `a`. -/
theorem lemma_12_3_5 (r : X → X → Prop) [IsPartialOrder X r] :
    ⨍ x in orderPolytope r, x = fun a => height r a / (Fintype.card X + 1) :=
  average_orderPolytope r

omit [Fintype X] in
/-- **The two parts of an order polytope** (p. 305). The hyperplane `x a = x b` divides the order
polytope of `r` into the order polytopes of `r + (a, b)` and `r + (b, a)`. -/
theorem page_305_slices (r : X → X → Prop) [IsPartialOrder X r] (a b : X) :
    orderPolytope (addPair r a b) = orderPolytope r ∩ {x | x a ≤ x b} ∧
    orderPolytope (addPair r b a) = orderPolytope r ∩ {x | x b ≤ x a} :=
  ⟨orderPolytope_addPair a b, orderPolytope_addPair b a⟩

end LecturesOnDiscreteGeometry
