module

public import TopComb.HomPlus.EulerChar

/-!
# Chapter 20, Section 5: Euler characteristics of `Hom(T, G)` and `Hom₊(T, G)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 20.5, pp. 367–368.

The graphs `T` and `G` are finite and may have loops (`LoopGraph`); `T[S]` is the subgraph induced
on the set `S` of vertices. The reduced Euler characteristic `χ̃` is the Euler characteristic minus
`1`, so `χ̃ = -1` for the empty complex. For the space `Hom(T, G)`, that is, `HomSp T.Adj G.Adj`,
the Euler characteristic is that of the space, `TauCeti.eulerChar`; for the simplicial complexes
`Hom₊(T, G)` and `Ind(T)` it is the alternating sum of the numbers of simplices.
-/

@[expose] public section

open Finset
open TopComb TopComb.HomComplex

namespace CombinatorialAlgebraicTopology

variable {V W : Type} [Fintype V] [Fintype W]

/-- **Display (20.10)** (p. 367): `χ̃(Hom₊(T, G)) = ∑ (-1)^{|S| + 1} χ̃(Hom(T[S], G))`, the sum over
the nonempty subsets `S` of `V(T)`, for graphs `T` with at least one vertex. -/
theorem display_20_10 [Nonempty V] (T : LoopGraph V) (G : LoopGraph W) :
    (homPlus T.Adj G.Adj).reducedEulerChar = ∑ S : Finset V with S.Nonempty,
      (-1) ^ (#S + 1) * (TauCeti.eulerChar (HomSp (fun a b : S => T.Adj a b) G.Adj) - 1) := by
  rw [reducedEulerChar_homPlus]
  exact sum_congr rfl fun S _ => by rw [ProductComplex.reducedEuler_homCells]

/-- **Theorem 20.22**, display (20.11) (p. 367):
`χ̃(Hom(T, G)) = ∑ (-1)^{|S| + 1} χ̃(Hom₊(T[S], G))`, the sum over the nonempty subsets `S` of
`V(T)`. -/
theorem theorem_20_22 (T : LoopGraph V) (G : LoopGraph W) :
    TauCeti.eulerChar (HomSp T.Adj G.Adj) - 1 = ∑ S : Finset V with S.Nonempty,
      (-1) ^ (#S + 1) * (homPlus (fun a b : S => T.Adj a b) G.Adj).reducedEulerChar := by
  rw [← ProductComplex.reducedEuler_homCells, reducedEuler_hom]

/-- The formula for joins in the proof of **Theorem 20.23** (p. 368), for the join of a finite
family of finite simplicial complexes: `-χ̃` is multiplicative. For two complexes this is
`χ̃(X * Y) = -χ̃(X) χ̃(Y)`. -/
theorem theorem_20_23_join {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    (K : ∀ i, PreAbstractSimplicialComplex (A i)) :
    -(iJoinPre K).reducedEulerChar = ∏ i, -(K i).reducedEulerChar :=
  neg_reducedEulerChar_iJoinPre K

/-- The formula in the proof of **Theorem 20.23** (p. 368):
`χ̃(Hom₊(T, K_n)) = (-1)^{n + 1} χ̃(Ind(T))^n`. -/
theorem theorem_20_23_homPlus (T : LoopGraph V) (n : ℕ) :
    (homPlus T.Adj (⊤ : SimpleGraph (Fin n)).Adj).reducedEulerChar =
      (-1) ^ (n + 1) * (indepComplex T.Adj).reducedEulerChar ^ n := by
  have h := reducedEulerChar_homPlus_ne (W := Fin n) T.Adj
  rwa [Fintype.card_fin] at h

/-- **Theorem 20.23**, display (20.12) (p. 368):
`χ̃(Hom(T, K_n)) = ∑ (-1)^{n + |S|} χ̃(Ind(T[S]))^n`, the sum over the nonempty subsets `S` of
`V(T)`. -/
theorem theorem_20_23 (T : LoopGraph V) (n : ℕ) :
    TauCeti.eulerChar (HomSp T.Adj (⊤ : SimpleGraph (Fin n)).Adj) - 1 =
      ∑ S : Finset V with S.Nonempty,
        (-1) ^ (n + #S) * (indepComplex fun a b : S => T.Adj a b).reducedEulerChar ^ n := by
  have h := reducedEuler_hom_ne (W := Fin n) T.Adj
  rw [Fintype.card_fin] at h
  exact (ProductComplex.reducedEuler_homCells _ _).symm.trans h

/-- **Corollary 20.24**, display (20.13) (p. 368):
`χ̃(Hom(K_m, K_n)) = ∑_{k = 1}^{m - 1} (-1)^{n + k + 1} (m choose k + 1) k^n` for all `m` and all
`n ≥ 1`. -/
theorem corollary_20_24 (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.eulerChar (HomSp (⊤ : SimpleGraph (Fin m)).Adj (⊤ : SimpleGraph (Fin n)).Adj) - 1 =
      ∑ k ∈ Ico 1 m, (-1) ^ (n + k + 1) * (m.choose (k + 1) : ℤ) * (k : ℤ) ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := reducedEuler_hom_complete (V := Fin m) (W := Fin n)
  simp only [Fintype.card_fin] at h
  exact (ProductComplex.reducedEuler_homCells _ _).symm.trans h

end CombinatorialAlgebraicTopology
