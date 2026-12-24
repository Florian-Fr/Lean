module

public import TopComb.Index.HomOddCycle

/-!
# Chapter 19, Section 2: complete graphs and cycles as test graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 19.1 and 19.2, pp. 329–337.

The notation is that of `Section1.lean`. The cycle `C_{2r+1}` is Mathlib's graph
`SimpleGraph.cycleGraph (2 * r + 1)` on `ℤ/(2r+1)`, with the involution `v ↦ -v`; the assumption
`r ≥ 1` is the instance `NeZero r` where the statement needs the freeness of the action. The proof
of Theorem 19.13 is by a homotopy and the transfer sequence (`TopComb.Index.HomOddCycle`).
-/

@[expose] public section

open TopComb TopComb.HomComplex

namespace CombinatorialAlgebraicTopology

variable {W : Type} [Fintype W]

/-- The last statement after **Corollary 19.7** (p. 329): an even cycle, with any involution that
flips an edge, is a Stiefel–Whitney test graph. -/
theorem corollary_19_7_evenCycle {n : ℕ} (hn : Even n)
    (γ : RelInvolution (SimpleGraph.cycleGraph n).Adj) [γ.FlipsEdge] :
    IsStiefelWhitneyTestGraph γ :=
  isStiefelWhitneyTestGraph_evenCycle hn γ

/-- **Theorem 19.12** (p. 334). Let `n ≥ 2` and `k ≥ 0`, and let an involution of `K_n` flip an
edge. If `ϖ₁^k(Hom(K_n, G)) ≠ 0`, then `χ(G) ≥ k + n`. -/
theorem theorem_19_12 {n k : ℕ} (hn : 2 ≤ n)
    (γ : RelInvolution (SimpleGraph.completeGraph (Fin n)).Adj) [γ.FlipsEdge] {G : SimpleGraph W}
    (h : Z2.w₁Power (HomInv γ G.Adj) k ≠ 0) : ((k + n : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := (isStiefelWhitneyTestGraph_top m γ).add_le_chromaticNumber
    (Z2.w₁Power_ne_zero_iff.mp h)
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin] at h1
  exact_mod_cast h1

/-- **Theorem 19.13**, display (19.8) (p. 334), the Babson–Kozlov conjecture. For `r ≥ 1` and
`n ≥ 3` one has `ϖ₁^{n-2}(Hom(C_{2r+1}, K_n)) = 0`. -/
theorem theorem_19_13 {r n : ℕ} [NeZero r] (hn : 3 ≤ n) :
    Z2.w₁Power (HomInv (oddCycleInvolution r) (SimpleGraph.completeGraph (Fin n)).Adj) (n - 2) =
      0 :=
  w₁Power_oddCycle_completeGraph r (by omega)

/-- **The height in Theorem 19.13**: `h(Hom(C_{2r+1}, K_n)) = n - 3` for `r ≥ 1` and `n ≥ 3`. -/
theorem theorem_19_13_height {r n : ℕ} [NeZero r] (hn : 3 ≤ n) :
    Z2.ht (HomInv (oddCycleInvolution r) (SimpleGraph.completeGraph (Fin n)).Adj) =
      ((n - 3 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ht_oddCycle_completeGraph r d

/-- The title of **Section 19.2.2** (p. 334): odd cycles are Stiefel–Whitney test graphs, with
chromatic number `3`. -/
theorem theorem_19_13_testGraph (r : ℕ) [NeZero r] :
    (SimpleGraph.cycleGraph (2 * r + 1)).chromaticNumber = 3 ∧
      IsStiefelWhitneyTestGraph (oddCycleInvolution r) :=
  isStiefelWhitneyTestGraph_oddCycle r

/-- **Theorem 19.15** (p. 337), the Lovász conjecture. Let `r ≥ 1` and `k ≥ -1`. If
`Hom(C_{2r+1}, G)` is `k`-connected, then `χ(G) ≥ k + 4`. -/
theorem theorem_19_15 {r : ℕ} (hr : 1 ≤ r) {k : ℤ} (hk : -1 ≤ k) {G : SimpleGraph W}
    (h : ConnGE (HomSp (SimpleGraph.cycleGraph (2 * r + 1)).Adj G.Adj) k) :
    (((k + 4).toNat : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  have : NeZero r := ⟨by omega⟩
  oddCycle_add_four_le_chromaticNumber r hk h

end CombinatorialAlgebraicTopology
