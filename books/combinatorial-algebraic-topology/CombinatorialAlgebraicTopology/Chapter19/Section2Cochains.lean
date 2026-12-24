module

public import TopComb.Hom.CoboundarySets

/-!
# Chapter 19, Section 2: cochains of the complexes of colorings of odd cycles

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.2.2, pp. 335–336.

Let `X_{r,n} = Hom(C_{2r+1}, K_n)`. Cochains modulo `2` are identified with sets of cells, and the
sum is the symmetric difference `∆`. The cells of dimension `d` of `X_{r,n}` form the type
`(homCells G.Adj H.Adj).Cell d` for `G = SimpleGraph.cycleGraph (2 * r + 1)` and
`H = SimpleGraph.completeGraph (Fin n)`.
The number `n ≥ 3` is written as `n = d + 3`, so that `n - 3 = d` and `n - 2 = d + 1`; the set
`[n - 1]` is the set of all elements of `Fin n` except the last one.
-/

@[expose] public section

open TopComb TopComb.ProductComplex TopComb.HomComplex
open scoped symmDiff

namespace CombinatorialAlgebraicTopology

/-- The coboundary `∂S = ⨁_{σ ∈ S} {τ | τ ⊃ σ}` of a set `S` of cells of dimension `n` (p. 335): the
set of the cells of dimension `n + 1` that have an odd number of facets in `S`. -/
abbrev coboundary_19_2 {V W : Type} [Fintype V] {K : ProductComplex V W} {n : ℕ}
    (S : Set (K.Cell n)) : Set (K.Cell (n + 1)) := coboundarySet S

/-- The formula for the coboundary on p. 335: `∂{σ} = {τ | τ ⊃ σ}`, and `∂` is additive for the
symmetric difference of sets. -/
theorem coboundary_19_2_eq {V W : Type} [Fintype V] {K : ProductComplex V W} {n : ℕ} :
    (∀ σ : K.Cell n, coboundary_19_2 {σ} = {τ | σ.1 < τ.1}) ∧
      ∀ S T : Set (K.Cell n),
        coboundary_19_2 (S ∆ T) = coboundary_19_2 S ∆ coboundary_19_2 T := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder W := linearOrderOfSTO WellOrderingRel
  exact ⟨coboundarySet_singleton, coboundarySet_symmDiff⟩

open Classical in
/-- The coboundary of sets of cells is the coboundary of the cellular cochains modulo `2` of the
complex `Hom(r, s)`, for the characteristic functions of the sets (p. 335). -/
theorem coboundary_19_2_cochains {V W : Type} [Fintype V] [Fintype W] [LinearOrder V]
    [LinearOrder W] {r : V → V → Prop} {s : W → W → Prop} {n : ℕ}
    (S : Set ((homCells r s).Cell n)) :
    ((HomSp.cochains r s (ModuleCat.of (ZMod 2) (ZMod 2))).d n (n + 1)
      (fun σ : (homCells r s).Cell n => if σ ∈ S then (1 : ZMod 2) else 0) :
        (homCells r s).Cell (n + 1) → ZMod 2) =
      fun τ => if τ ∈ coboundary_19_2 S then 1 else 0 :=
  HomSp.cochains_d_indicator S

/-- The set `A_v = {σ ∈ X_{r,n}^{n-2} | σ(v) = [n - 1]}` (p. 335), for `n = d + 3`. -/
abbrev cochain_A (r d : ℕ) (v : Fin (2 * r + 1)) :
    Set ((homCells (SimpleGraph.cycleGraph (2 * r + 1)).Adj
      (SimpleGraph.completeGraph (Fin (d + 3))).Adj).Cell (d + 1)) :=
  {σ | (σ.1 v).1 = Finset.univ.erase (Fin.last (d + 2))}

/-- The set `B_v = {σ ∈ X_{r,n}^{n-3} | σ(v - 1) ∪ σ(v + 1) = [n - 1]}` (p. 335), for
`n = d + 3`. -/
abbrev cochain_B (r d : ℕ) (v : Fin (2 * r + 1)) :
    Set ((homCells (SimpleGraph.cycleGraph (2 * r + 1)).Adj
      (SimpleGraph.completeGraph (Fin (d + 3))).Adj).Cell d) :=
  {σ | (σ.1 (v - 1)).1 ∪ (σ.1 (v + 1)).1 = Finset.univ.erase (Fin.last (d + 2))}

/-- **Lemma 19.14** (p. 336). `∂B_v = A_{v-1} ⊕ A_{v+1}` for every vertex `v` of the cycle
`C_{2r+1}`, for `r ≥ 1` and `n = d + 3 ≥ 3`. -/
theorem lemma_19_14 {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (v : Fin (2 * r + 1)) :
    coboundary_19_2 (cochain_B r d v) = cochain_A r d (v - 1) ∆ cochain_A r d (v + 1) :=
  coboundarySet_oddCycle hr d v

end CombinatorialAlgebraicTopology
