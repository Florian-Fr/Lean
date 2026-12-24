module

public import TopComb.Homotopy.Cofibration

/-!
# Chapter 7, Section 1: cofibrations and the homotopy extension property

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 7.1, pp. 101–103.

Cofibrations are given by `TopComb.IsCofibration`, for a continuous map between arbitrary spaces.
Homotopies have the time as first coordinate.
-/

@[expose] public section

open Set Topology TauCeti TopComb
open scoped unitInterval

universe u v

namespace CombinatorialAlgebraicTopology

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- **Definition 7.1** (p. 101). A continuous map `i : A ⟶ X` is a cofibration if for every space
`Y`, every map `f : X ⟶ Y` and every homotopy `H` on `A` that starts at `f ∘ i` there is a homotopy
on `X` that starts at `f` and extends `H`. -/
theorem definition_7_1 {i : C(A, X)} : IsCofibration i ↔
    ∀ (Y : Type max u v) [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
      (∀ a, H (0, a) = f (i a)) →
        ∃ G : C(I × X, Y), (∀ t a, G (t, i a) = H (t, a)) ∧ ∀ x, G (0, x) = f x :=
  forall₅_congr fun _ _ _ _ _ => exists_congr fun _ => and_comm

/-- **Proposition 7.2** (p. 102). A cofibration `i : A ⟶ X` is a homeomorphism onto its image. -/
theorem proposition_7_2 {i : C(A, X)} (hi : IsCofibration i) : IsEmbedding i :=
  hi.isEmbedding

/-- The remark after **Proposition 7.2** (pp. 102–103): if `X` is a Hausdorff space and the
inclusion of a subspace `A` is a cofibration, then `A` is closed in `X`. -/
theorem proposition_7_2_isClosed {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hi : IsCofibration (ContinuousMap.subtypeVal A)) : IsClosed A :=
  (isCofibration_subtypeVal_iff.1 hi).isClosed

end CombinatorialAlgebraicTopology
