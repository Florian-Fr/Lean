module

public import TopComb.Morse.PartitionQuotientSimplices

/-!
# Chapter 9, Section 3: the quotient of the partition lattice

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 9.3, pp. 146–147: the trisp
`Δ(Π̄_n) / S_n`.

The poset `Π̄_n` is `TopComb.ProperPartition (Fin n)`; its order complex is regarded as the nerve, a
trisp with the action of `S_n = Equiv.Perm (Fin n)`. The quotient trisp is
`TopComb.partitionQuotient (Fin n)`. Its collapsibility is Theorem 11.19, see
`CombinatorialAlgebraicTopology.Chapter11.Section2PartitionQuotient`.
-/

@[expose] public section

open TopComb TauCeti.SetLike TauCeti.AbstractSimplicialComplex CategoryTheory SSet
open scoped Simplicial

namespace CombinatorialAlgebraicTopology

/-- **The quotient `Δ(Π̄_n) / S_n` is a regular trisp** (p. 146): the vertices of a nondegenerate
simplex are pairwise different. It has finitely many nondegenerate simplices. -/
theorem section9_3_regular (n : ℕ) : (partitionQuotient (Fin n)).Nonsingular ∧
    Finite (partitionQuotient (Fin n)).N :=
  ⟨inferInstance, inferInstance⟩

/-- The realization of the trisp `Δ(Π̄_n) / S_n` is the quotient of the realization of `Δ(Π̄_n)` by
the action of `S_n`, p. 146. -/
theorem section9_3_realization (n : ℕ) :
    Nonempty (RealizationOrbits (posetNerveAction (permPartitionAction (Fin n))) ≃ₜ
      |partitionQuotient (Fin n)|) :=
  ⟨orbitsRealizationHomeomorph _⟩

/-- **The vertices** (p. 147): the vertices of `Δ(Π̄_n) / S_n` correspond to the number partitions
of `n` different from the types `(1ⁿ)` and `(n)` of the partitions `0̂` and `1̂`; the vertex given
by a set partition corresponds to its type. -/
theorem section9_3_vertices (n : ℕ) :
    ∃ e : (partitionQuotient (Fin n)) _⦋0⦌ ≃ {p : Nat.Partition (Nat.card (Fin n)) //
        p ≠ partitionType (⊥ : Setoid (Fin n)) ∧ p ≠ partitionType (⊤ : Setoid (Fin n))},
      ∀ s : (nerve (ProperPartition (Fin n))) _⦋0⦌,
        (e ((orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app _ s)).1 =
          partitionType (s.obj 0).1 :=
  ⟨partitionQuotientVertexEquiv (Fin n), fun _ => rfl⟩

/-- **The trisp `Δ(Π̄_5) / S_5`** (Figure 9.10, p. 147) has five vertices. It has two different
edges between the vertices `(2, 1, 1, 1)` and `(3, 2)`, so it is not an abstract simplicial complex.
-/
theorem section9_3_five :
    Nat.card ((partitionQuotient (Fin 5)) _⦋0⦌) = 5 ∧
    ∃ e e' : (partitionQuotient (Fin 5)) _⦋1⦌, e ≠ e' ∧
      e ∈ (partitionQuotient (Fin 5)).nonDegenerate 1 ∧
      e' ∈ (partitionQuotient (Fin 5)).nonDegenerate 1 ∧
      (∀ i, (partitionQuotient (Fin 5)).δ i e = (partitionQuotient (Fin 5)).δ i e') ∧
      (vertexPartitionType ((partitionQuotient (Fin 5)).δ 1 e)).parts = {2, 1, 1, 1} ∧
      (vertexPartitionType ((partitionQuotient (Fin 5)).δ 0 e)).parts = {3, 2} :=
  ⟨natCard_partitionQuotient_five_vertices, exists_ne_edges_partitionQuotient_five⟩

/-- The trisp `Δ(Π̄_n) / S_n` is contractible for `n ≥ 3`, and it is collapsible, p. 146. -/
theorem section9_3_contractible {n : ℕ} (hn : 3 ≤ n) :
    ContractibleSpace |partitionQuotient (Fin n)| ∧
      IsCollapsibleTrisp (partitionQuotient (Fin n)) :=
  ⟨contractibleSpace_partitionQuotient (by rwa [Nat.card_fin]),
    isCollapsibleTrisp_partitionQuotient (by rwa [Nat.card_fin])⟩

end CombinatorialAlgebraicTopology
